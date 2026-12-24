#!/usr/bin/env python3
"""
Clipper - a simple video clipper.

Open a video, pick a part with the yellow handles, and export it, or add clips
from one or more videos to the "Your video" strip and export them as one file.
Batch mode puts random songs under many clips, cut to their drops.
Supports joined, separate or collage exports, target file sizes, hardware encoders,
smart lossless cuts, crop/speed/fade/mute edits.

Requires: Python 3.9+, Pillow, ffmpeg (imageio-ffmpeg, PATH, or ffmpeg.exe
next to this file). Optional: numpy (waveform), sounddevice (preview audio),
tkinterdnd2 (drag & drop).

Keys:  Space play/pause   Shift+Space play all clips   I / O set start/end
       A add clip   U update clip   Del remove clip   Ctrl+Z undo clip change
       M mute selection   Left/Right step a frame (Shift = 1 s)
       Home/End jump to start/end   Wheel or +/- zoom   Shift+wheel scroll
       Z zoom to selection   Ctrl+0 fit   Ctrl+O open   Ctrl+E export
"""
import os
import re
import sys
import json
import queue
import random
import shutil
import tempfile
import zipfile
import io
import urllib.request
import webbrowser
import threading
import subprocess
import time
import math
import functools
import itertools
from collections import namedtuple

import tkinter as tk
from tkinter import ttk, filedialog, messagebox

from PIL import Image, ImageTk, ImageEnhance, ImageDraw

try:
    import numpy as np
    HAS_NP = True
except Exception:
    HAS_NP = False

try:
    import sounddevice as sd
    HAS_SD = True
except Exception:
    HAS_SD = False

try:  # optional drag & drop
    from tkinterdnd2 import TkinterDnD, DND_FILES
    HAS_DND = True
except Exception:
    HAS_DND = False

APP_NAME = "Clipper"
APP_VERSION = "2.1.0"  # change it with tools/release.py, which keeps version.json in step
REPO_URL = "https://github.com/kefirman9000/clipper"
UPDATE_INFO_URL = "https://raw.githubusercontent.com/kefirman9000/clipper/main/version.json"
UPDATE_ZIP_URL = "https://github.com/kefirman9000/clipper/archive/refs/heads/main.zip"
NOWIN = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0

BG = "#1b1c1f"
PANEL = "#26282c"
PANEL2 = "#303238"
FG = "#e8e8e8"
MUTED = "#9a9ca3"
ACCENT = "#f5b301"
CLIPCOL = "#4fd1a5"
PLAYHEAD = "#ffffff"

VIDEO_EXTS = ("*.mp4 *.mov *.mkv *.avi *.webm *.m4v *.wmv *.flv *.mpg *.mpeg *.ts *.mts "
              "*.m2ts *.3gp *.mp3 *.wav *.m4a *.flac *.ogg")

FORMATS = ["MP4 (H.264)", "WebM (VP9)", "GIF", "MP3 (audio only)", "Original (fast copy)",
           "Frames (image sequence)"]
FRAME_FMTS = ["PNG (lossless)", "JPG (smaller)"]
FRAME_PREFIX = "frame_"
MANIFEST = "clipper_frames.json"
IMG_EXTS = (".png", ".jpg", ".jpeg", ".bmp", ".tif", ".tiff", ".webp")
AUDIO_EXTS = (".flac", ".wav", ".mp3", ".m4a", ".aac", ".ogg", ".opus")
PIPE_DEMUX = {".png": "png_pipe", ".jpg": "jpeg_pipe", ".jpeg": "jpeg_pipe", ".bmp": "bmp_pipe",
              ".tif": "tiff_pipe", ".tiff": "tiff_pipe", ".webp": "webp_pipe"}
FPS_CHOICES = ["23.976", "24", "25", "29.97", "30", "50", "59.94", "60"]
REBUILD_QUALITIES = {"High": "18", "Medium": "23", "Small file": "28"}
QUALITIES = ["High", "Medium", "Small file", "Target file size"]
TARGETS = ["10 MB (Discord)", "25 MB (email)", "50 MB", "100 MB", "500 MB"]
RESOLUTIONS = ["Original", "1080p", "720p", "480p", "360p"]
GIF_FPS = ["10", "15", "20", "25"]
SCOPES = ["Current selection", "All clips, separate files", "All clips, joined into one",
          "All clips, side by side (collage)"]
ASPECTS = {"Original": None, "9:16 (vertical)": 9 / 16, "1:1 (square)": 1.0,
           "4:5 (portrait)": 4 / 5, "16:9 (wide)": 16 / 9}
SPEEDS = ["0.25x", "0.5x", "0.75x", "1x", "1.25x", "1.5x", "2x", "4x"]
FADES = ["Off", "0.5 s", "1 s", "2 s"]
FITS = ["Black bars", "Crop to fill"]
COLLAGE_SHAPES = {"Auto": None, "16:9 (wide)": 16 / 9, "9:16 (vertical)": 9 / 16,
                  "1:1 (square)": 1.0, "4:5 (portrait)": 4 / 5}
COLLAGE_SOUNDS = ["All clips mixed", "Longest clip"]  # followed by "Clip 1", "Clip 2", ...
HW_CANDIDATES = [("NVIDIA (NVENC)", "h264_nvenc"), ("AMD (AMF)", "h264_amf"),
                 ("Intel (Quick Sync)", "h264_qsv")]


# ================================================================= helpers
class _Cancelled(Exception):
    pass


def find_ffmpeg():
    here = os.path.dirname(os.path.abspath(sys.argv[0] or __file__))
    for name in ("ffmpeg.exe", "ffmpeg"):
        p = os.path.join(here, name)
        if os.path.isfile(p):
            return p
    p = shutil.which("ffmpeg")
    if p:
        return p
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return None


def fmt_time(t, ms=True):
    t = max(0.0, t)
    h = int(t // 3600)
    m = int((t % 3600) // 60)
    s = t % 60
    s_txt = f"{s:06.3f}" if ms else f"{int(s):02d}"
    return f"{h}:{m:02d}:{s_txt}" if h else f"{m:02d}:{s_txt}"


def parse_time(text):
    text = text.strip().replace(",", ".")
    if not text:
        raise ValueError("empty")
    parts = text.split(":")
    if len(parts) > 3:
        raise ValueError("bad time")
    total = 0.0
    for p in parts:
        total = total * 60 + float(p)
    return total


def fmt_size(b):
    if b is None:
        return "?"
    if b < 1e6:
        return f"{b / 1e3:.0f} KB"
    if b < 1e9:
        return f"{b / 1e6:.1f} MB"
    return f"{b / 1e9:.2f} GB"


def read_exact(stream, n):
    buf = bytearray()
    while len(buf) < n:
        chunk = stream.read(n - len(buf))
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)


def even(n):
    n = int(round(n))
    return max(2, n - (n % 2))


def first_number(text, default=None):
    m = re.search(r"\d+(?:\.\d+)?", text or "")
    return float(m.group(0)) if m else default


def settings_path():
    base = os.environ.get("APPDATA") or os.path.join(os.path.expanduser("~"), ".config")
    return os.path.join(base, "Clipper", "settings.json")


def load_settings():
    try:
        with open(settings_path(), "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_settings(d):
    try:
        os.makedirs(os.path.dirname(settings_path()), exist_ok=True)
        with open(settings_path(), "w", encoding="utf-8") as f:
            json.dump(d, f, indent=1)
    except Exception:
        pass


# ================================================================= updates
def version_key(text):
    """'2.10.1' -> (2, 10, 1). Raises ValueError for anything else."""
    if not re.fullmatch(r"\d+(\.\d+){0,3}", str(text)):
        raise ValueError("bad version")
    key = tuple(int(p) for p in str(text).split("."))
    return key + (0,) * (4 - len(key))


def download(url, limit):
    req = urllib.request.Request(url, headers={"User-Agent": f"{APP_NAME}/{APP_VERSION}",
                                               "Cache-Control": "no-cache"})
    with urllib.request.urlopen(req, timeout=20) as r:
        data = r.read(limit + 1)
    if len(data) > limit:
        raise RuntimeError("The download is larger than expected.")
    return data


def find_update():
    """version.json from GitHub if it is newer than this copy, else None."""
    info = json.loads(download(UPDATE_INFO_URL, 100_000).decode("utf-8"))
    return info if version_key(info["version"]) > version_key(APP_VERSION) else None


def install_update(folder, data):
    """Replace the program files in folder with the ones in a GitHub zip.

    Everything is checked before anything is touched, the old files are kept in
    "previous version", and a failure halfway puts them back. Returns the new
    version."""
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        tops = [n for n in z.namelist() if re.fullmatch(r"[^/]+/version\.json", n)]
        if len(tops) != 1:
            raise RuntimeError("The download doesn't look like Clipper.")
        root = tops[0].split("/")[0] + "/"
        meta = json.loads(z.read(tops[0]).decode("utf-8"))
        names = list(dict.fromkeys(list(meta["files"]) + ["version.json"]))
        if any(not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_. -]*", n) for n in names):
            raise RuntimeError("The download has unexpected file names.")
        new = {n: z.read(root + n) for n in names}
    if version_key(meta["version"]) <= version_key(APP_VERSION):
        raise RuntimeError("GitHub is still sending the old version. Try again in a few minutes.")
    code = new["clipper.pyw"].decode("utf-8")
    compile(code, "clipper.pyw", "exec")  # never install a broken program file
    if f'APP_VERSION = "{meta["version"]}"' not in code:
        raise RuntimeError("The download's files don't belong together.")

    def old(n):
        try:
            with open(os.path.join(folder, n), "rb") as f:
                return f.read()
        except FileNotFoundError:
            return None
    before = {n: old(n) for n in new}
    changed = [n for n in new if new[n] != before[n]]
    if "requirements.txt" in changed:
        with tempfile.TemporaryDirectory(prefix="clipper_") as tmp:
            req = os.path.join(tmp, "requirements.txt")
            with open(req, "wb") as f:
                f.write(new["requirements.txt"])
            r = subprocess.run([sys.executable, "-m", "pip", "install", "--disable-pip-version-check",
                                "-r", req], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               stdin=subprocess.DEVNULL, creationflags=NOWIN)
            if r.returncode:
                raise RuntimeError("Couldn't install what the new version needs:\n" +
                                   r.stdout.decode("utf-8", "replace")[-600:])
    keep = os.path.join(folder, "previous version")
    os.makedirs(keep, exist_ok=True)
    for n in new:
        if before[n] is not None:
            with open(os.path.join(keep, n), "wb") as f:
                f.write(before[n])
    done = []
    try:
        for n in changed:
            with open(os.path.join(folder, n + ".new"), "wb") as f:
                f.write(new[n])
        for n in changed:
            done.append(n)
            os.replace(os.path.join(folder, n + ".new"), os.path.join(folder, n))
    except OSError:
        for n in done:
            if before[n] is not None:
                with open(os.path.join(folder, n), "wb") as f:
                    f.write(before[n])
        raise
    finally:
        for n in changed:
            try:
                os.remove(os.path.join(folder, n + ".new"))
            except OSError:
                pass
    return meta["version"]


# ================================================================= probing
class VideoInfo:
    def __init__(self, **kw):
        self.__dict__.update(kw)

    @property
    def aspect(self):
        return (self.width / self.height) if self.height else 16 / 9


# One entry in the "Your video" strip: a range [start, end) of one source file.
Clip = namedtuple("Clip", "info start end")


def probe(ffmpeg, path):
    r = subprocess.run([ffmpeg, "-hide_banner", "-i", path],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=NOWIN)
    txt = r.stderr.decode("utf-8", "replace")
    m = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", txt)
    if not m:
        raise RuntimeError("Could not read this file as a video.\n\n" + txt[-600:])
    dur = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3))
    w = h = 0
    fps = 30.0
    codec = pix = ""
    has_video = False
    for line in txt.splitlines():
        if "Video:" in line and not has_video:
            if "attached pic" in line:
                continue
            has_video = True
            mc = re.search(r"Video:\s*(\w+)", line)
            codec = mc.group(1) if mc else ""
            mp = re.search(r"Video:\s*\w+[^,]*,\s*(\w+)", line)
            pix = mp.group(1) if mp else ""
            mm = re.search(r"\b(\d{2,5})x(\d{2,5})\b", line)
            if mm:
                w, h = int(mm.group(1)), int(mm.group(2))
            mf = re.search(r"([\d.]+)\s*fps", line) or re.search(r"([\d.]+)\s*tbr", line)
            if mf:
                try:
                    fps = float(mf.group(1)) or 30.0
                except ValueError:
                    pass
    mr = re.search(r"rotation of (-?[\d.]+)", txt) or re.search(r"rotate\s*:\s*(-?\d+)", txt)
    if mr and has_video:
        try:
            if round(abs(float(mr.group(1)))) % 180 == 90:
                w, h = h, w
        except ValueError:
            pass
    if dur <= 0:
        raise RuntimeError("This file has no usable duration.")
    try:
        size = os.path.getsize(path)
    except OSError:
        size = 0
    return VideoInfo(path=path, duration=dur, width=w or 1280, height=h or 720,
                     fps=fps if 1 <= fps <= 240 else 30.0, has_audio="Audio:" in txt,
                     has_video=has_video, codec=codec, pix_fmt=pix, size=size)


def grab_frame(ffmpeg, path, t, w, h):
    """PIL image of the frame at time t, scaled to w x h."""
    for tt in (t, max(0.0, t - 0.25), max(0.0, t - 1.0)):
        cmd = [ffmpeg, "-v", "error", "-ss", f"{tt:.3f}", "-i", path,
               "-frames:v", "1", "-an", "-vf", f"scale={w}:{h}",
               "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
        try:
            r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                               creationflags=NOWIN, timeout=20)
        except subprocess.TimeoutExpired:
            continue
        if len(r.stdout) >= w * h * 3:
            return Image.frombytes("RGB", (w, h), r.stdout[: w * h * 3])
    return None


def compute_peaks(ffmpeg, path, per_sec=100):
    sr = per_sec * 40
    cmd = [ffmpeg, "-v", "error", "-i", path, "-vn", "-ac", "1", "-ar", str(sr),
           "-f", "s16le", "-"]
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, creationflags=NOWIN)
    a = np.frombuffer(r.stdout, dtype="<i2")
    n = len(a) // 40
    if n == 0:
        return None
    pk = np.abs(a[: n * 40].reshape(n, 40).astype(np.int32)).max(axis=1).astype(np.float32)
    ref = float(np.percentile(pk, 99.5)) or float(pk.max()) or 1.0
    return np.clip(pk / ref, 0, 1) ** 0.8


def keyframe_after(ffmpeg, path, t, limit):
    """Time of the first video keyframe at or after t (within limit seconds), else None."""
    cmd = [ffmpeg, "-hide_banner", "-skip_frame", "nokey", "-ss", f"{t:.3f}", "-i", path,
           "-t", f"{max(0.05, limit):.3f}", "-an", "-map", "0:v:0", "-vf", "showinfo",
           "-f", "null", "-"]
    r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, creationflags=NOWIN)
    m = re.search(r"pts_time:\s*(-?[\d.]+)", r.stderr.decode("utf-8", "replace"))
    if not m:
        return None
    return t + max(0.0, float(m.group(1)))


def keyframes_between(ffmpeg, path, a, b):
    """Times of video keyframes in [a, b)."""
    a = max(0.0, a)
    cmd = [ffmpeg, "-hide_banner", "-skip_frame", "nokey", "-ss", f"{a:.6f}", "-i", path,
           "-t", f"{max(0.05, b - a):.6f}", "-an", "-map", "0:v:0", "-vf", "showinfo",
           "-f", "null", "-"]
    r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, creationflags=NOWIN)
    return [a + max(0.0, float(x)) for x in
            re.findall(r"pts_time:\s*(-?[\d.]+)", r.stderr.decode("utf-8", "replace"))]


def detect_hw_encoders(ffmpeg):
    found = []
    for label, codec in HW_CANDIDATES:
        cmd = [ffmpeg, "-v", "error", "-f", "lavfi", "-i", "color=black:s=320x240:r=30:d=0.2",
               "-frames:v", "3", "-pix_fmt", "nv12" if codec != "h264_nvenc" else "yuv420p",
               "-c:v", codec, "-f", "null", "-"]
        try:
            r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               creationflags=NOWIN, timeout=20)
            if r.returncode == 0:
                found.append((label, codec))
        except Exception:
            pass
    return found


# ================================================================= export planning
def crop_box(info, S):
    """(w, h, x, y) crop for the chosen aspect, or None."""
    r = ASPECTS.get(S["aspect"])
    if not r or not info.has_video:
        return None
    W, H = info.width, info.height
    pos = S["crop_pos"] / 100.0
    if W / H > r + 1e-3:
        cw, ch = even(H * r), even(H)
        return cw, ch, int((W - cw) * pos), 0
    if W / H < r - 1e-3:
        cw, ch = even(W), even(W / r)
        return cw, ch, 0, int((H - ch) * pos)
    return None


def res_short(S):
    v = S["res"]
    return None if v == "Original" else int(v[:-1])


def out_dims(info, S, short=None):
    w, h = info.width, info.height
    c = crop_box(info, S)
    if c:
        w, h = c[0], c[1]
    target = short or res_short(S)
    s = min(w, h)
    if target and target < s:
        f = target / s
        w, h = even(w * f), even(h * f)
    return w, h


def atempo_chain(speed):
    parts = []
    s = speed
    while s > 2.0:
        parts.append(2.0)
        s /= 2.0
    while s < 0.5:
        parts.append(0.5)
        s /= 0.5
    parts.append(s)
    return ",".join(f"atempo={p:g}" for p in parts)


def compose(clips, S):
    """(info, segs, S) ready for the planners.

    Clips from one file use that file's info unchanged. Clips from different
    files get a "canvas" info: the shape of the first video clip, with every
    clip converted to it (see _canvas_part). A collage also gets a canvas, with
    one tile per clip (see compose_collage)."""
    if S.get("collage"):
        return compose_collage(clips, S)
    segs = [(c.start, c.end) for c in clips]
    infos = [c.info for c in clips]
    if all(i is infos[0] for i in infos):
        return infos[0], segs, S
    vids = [i for i in infos if i.has_video]
    w, h, fps = 1280, 720, 30.0
    if vids:
        c = crop_box(vids[0], S)
        w, h = (c[0], c[1]) if c else (even(vids[0].width), even(vids[0].height))
        # keep the smoothest clip smooth, but don't let one slow-motion file force 240 fps
        fps = max(vids[0].fps, min(60.0, max(i.fps for i in vids)))
    canvas = VideoInfo(
        path=infos[0].path, duration=sum(e - s for s, e in segs), width=w, height=h, fps=fps,
        has_audio=any(i.has_audio for i in infos), has_video=bool(vids), codec="", pix_fmt="",
        size=sum(i.size * (e - s) / i.duration for i, (s, e) in zip(infos, segs)),
        parts=infos, crops=[crop_box(i, S) for i in infos])
    # the shape crop is applied to each clip separately, so it's already done here
    fill = bool(ASPECTS.get(S["aspect"])) or S.get("fit") == FITS[1]
    return canvas, segs, dict(S, aspect="Original", fit=FITS[1] if fill else FITS[0])


# ----------------------------------------------------------------- collage
@functools.lru_cache(maxsize=64)
def collage_layout(aspects, shape=None):
    """Arrange tiles with these aspect ratios into rows or columns.

    Every row fills the full width (or every column the full height), so there
    are no gaps. Picks the arrangement that is closest to the wanted shape and
    keeps the tiles similar in size. Returns (aspect, [(x0, y0, x1, y1)]) with
    coordinates from 0 to 1."""
    n = len(aspects)
    if n <= 9:  # every way to split the clips into consecutive rows
        splits = [[b - a for a, b in zip((0,) + cut, cut + (n,))]
                  for k in range(n) for cut in itertools.combinations(range(1, n), k)]
    else:       # evenly filled rows only
        splits = [[n // k + (i < n % k) for i in range(k)] for k in range(1, n + 1)]
    # clip order is kept unless grouping similar shapes fits clearly better
    given = list(range(n))
    orders = [given] + [o for o in (sorted(given, key=lambda i: aspects[i]),
                                    sorted(given, key=lambda i: -aspects[i])) if o != given]
    best = None
    for order, columns in itertools.product(orders, (False, True)):
        asp = [1 / aspects[i] if columns else aspects[i] for i in order]
        for split in splits:
            rows, i = [], 0
            for k in split:
                rows.append(asp[i:i + k])
                i += k
            total = sum(1 / sum(r) for r in rows)  # height when the width is 1
            cells, y = [], 0.0
            for r in rows:
                h, x = 1 / sum(r) / total, 0.0
                for a in r:
                    w = a / sum(r)
                    cells.append((y, x, y + h, x + w) if columns else (x, y, x + w, y + h))
                    x += w
                y += h
            aspect = total if columns else 1 / total
            logs = [math.log((c[2] - c[0]) * (c[3] - c[1])) for c in cells]
            mean = sum(logs) / n
            uneven = math.sqrt(sum((v - mean) ** 2 for v in logs) / n)
            score = (abs(math.log(aspect / (shape or 16 / 9))) + 0.5 * uneven
                     + (0.1 if order is not given else 0))
            if best is None or score < best[0] - 1e-9:
                best = (score, aspect, [cells[order.index(i)] for i in given])
    return best[1], best[2]


def compose_collage(clips, S):
    """Canvas info whose .tiles say where each clip goes. The collage lasts as
    long as the longest video; shorter clips repeat."""
    vids = [c for c in clips if c.info.has_video]
    fps = min(60.0, max(c.info.fps for c in vids)) if vids else 30.0
    crops = {id(c): crop_box(c.info, S) for c in vids}
    dims = [crops[id(c)][:2] if crops[id(c)] else (c.info.width, c.info.height) for c in vids]
    w, h, cells = 1280, 720, []
    if vids:
        shape = COLLAGE_SHAPES.get(S.get("collage_shape"))
        aspect, rel = collage_layout(tuple(round(a / b, 4) for a, b in dims), shape)
        aspect = shape or aspect
        w, h = (1080 * aspect, 1080) if aspect >= 1 else (1080, 1080 / aspect)
        # don't enlarge everything if the clips are small
        k = min(1.0, max(max(cw / ((x1 - x0) * w), ch / ((y1 - y0) * h))
                         for (cw, ch), (x0, y0, x1, y1) in zip(dims, rel)))
        w, h = even(w * k), even(h * k)
        # shared edges round the same way, so the tiles always meet exactly
        ex, ey = (lambda v: 2 * round(v * w / 2)), (lambda v: 2 * round(v * h / 2))
        cells = [(ex(a), ey(b), max(2, ex(c) - ex(a)), max(2, ey(d) - ey(b))) for a, b, c, d in rel]
    starts = [math.ceil(c.start * c.info.fps - 1e-6) / c.info.fps if c.info.has_video else c.start
              for c in clips]
    counts = [max(1, round((c.end - s) * fps)) for c, s in zip(clips, starts)]
    total = max([n for n, c in zip(counts, clips) if c.info.has_video] or counts)
    sound, heard = S.get("collage_sound", COLLAGE_SOUNDS[0]), range(len(clips))
    if sound == COLLAGE_SOUNDS[1]:
        heard = [max(heard, key=lambda i: (counts[i] if clips[i].info.has_video or not vids else 0))]
    elif sound != COLLAGE_SOUNDS[0]:
        heard = [int(first_number(sound, 1)) - 1]
    it = iter(cells)
    tiles = [dict(src=c.info, start=s, n=n, crop=crops.get(id(c)),
                  cell=next(it) if c.info.has_video else None,
                  sound=c.info.has_audio and i in heard)
             for i, (c, s, n) in enumerate(zip(clips, starts, counts))]
    dur = total / fps
    info = VideoInfo(path=clips[0].info.path, duration=dur, width=w, height=h, fps=fps,
                     has_audio=any(t["sound"] for t in tiles), has_video=bool(vids), codec="",
                     pix_fmt="", size=0, tiles=tiles, frames=total, mutes_by=S["mutes"],
                     # in Auto the tiles already match the clips, bar a pixel of rounding
                     fit=S.get("fit", FITS[0]) if COLLAGE_SHAPES.get(S.get("collage_shape")) else FITS[1])
    # crop and mutes are applied inside each tile
    return info, [(0.0, dur)], dict(S, aspect="Original", mutes={})


def _tile_graph(info, t, i, width, height, fps, want_v, want_a):
    """Filters for one pass of tile t read from input i -> [v<i>] and [a<i>]."""
    dur = t["n"] / info.fps
    box = VideoInfo(parts={i: t["src"]}, crops={i: t["crop"]}, width=width, height=height, fps=fps)
    g = _canvas_part(i, box, dur, dict(fit=info.fit), want_v, want_a)
    if want_a:
        mutes = map_mutes(t["src"], [(t["start"], t["start"] + dur)], info.mutes_by)
        if mutes:
            g[-1] = g[-1][:-len(f"[a{i}]")] + "".join(
                f",volume=enable='between(t,{a:.3f},{b:.3f})':volume=0" for a, b in mutes) + f"[a{i}]"
    return g


def plan_tiles(ffmpeg, info, S, tmp, tag):
    """Render one pass of every tile at its final size, ready to be looped."""
    steps = []
    want_v = not S["fmt"].startswith("MP3")
    want_a = clip_sound(info, S)
    for i, t in enumerate(info.tiles):
        dur = t["n"] / info.fps
        v, a = want_v and t["cell"] is not None, want_a and t["sound"]
        t["vfile"] = os.path.join(tmp, f"{tag}_t{i}.mkv") if v else None
        t["afile"] = os.path.join(tmp, f"{tag}_t{i}.wav") if a else None
        if not (v or a):
            continue
        cw, ch = t["cell"][2:] if v else (2, 2)
        cmd = [ffmpeg, "-hide_banner", "-y", "-ss", f"{t['start']:.6f}", "-t", f"{dur + 0.5:.6f}",
               "-i", t["src"].path, "-filter_complex",
               ";".join(_tile_graph(info, t, 0, cw, ch, info.fps, v, a))]
        if v:
            cmd += ["-map", "[v0]", "-c:v", "libx264", "-preset", "veryfast", "-crf", "10",
                    "-bf", "0", t["vfile"]]
        if a:
            cmd += ["-map", "[a0]", "-c:a", "pcm_s16le", t["afile"]]
        steps.append(dict(cmd=cmd, dur=dur, weight=dur * (0.3 if v else 0.02)))
    return steps


def collage_inputs(info):
    args = []
    for key in ("vfile", "afile"):
        for t in info.tiles:
            if t.get(key):
                args += ["-stream_loop", "-1", "-i", t[key]]
    return args


def _stack(labels, cells):
    if len(labels) == 1:
        return f"{labels[0]}null"
    pos = "|".join(f"{c[0]}_{c[1]}" for c in cells)
    return f"{''.join(labels)}xstack=inputs={len(labels)}:layout={pos}:fill=black"


def _mix(labels):
    if len(labels) == 1:
        return f"{labels[0]}anull"
    return (f"{''.join(labels)}amix=inputs={len(labels)}:normalize=0,"
            "alimiter=limit=0.95:level=disabled")


def _collage_graph(info, want_v, want_a):
    """Loop the rendered tiles to the full length and stack them -> [v0], [a0]."""
    out, rate = [], fps_fraction(info.fps)
    vt = [t for t in info.tiles if t.get("vfile")]
    at = [t for t in info.tiles if t.get("afile")]
    if want_v:
        for k in range(len(vt)):  # timestamps from the frame count, so loops can't drift
            out.append(f"[{k}:v:0]settb=AVTB,setpts=N/({rate})/TB,trim=end_frame={info.frames + 5}[t{k}]")
        out.append(_stack([f"[t{k}]" for k in range(len(vt))], [t["cell"] for t in vt])
                   + f",fps={rate},trim=end_frame={info.frames},setsar=1[v0]")
    if want_a:
        for k in range(len(at)):
            out.append(f"[{len(vt) + k}:a:0]asetpts=N/SR/TB,atrim=end={info.duration:.6f}[s{k}]")
        out.append(_mix([f"[s{k}]" for k in range(len(at))]) + "[a0]")
    return out


def collage_preview_cmds(ffmpeg, info, w, h, fps, dur, music=None):
    """(video command, audio command) that play the collage live at preview size."""
    def build(tiles, video):
        args, g, labels, cells = [], [], [], []
        for t in tiles:
            d = t["n"] / info.fps
            reps = max(1, math.ceil(dur / d - 1e-6))
            # short clips are looped in memory; long ones are simply read again
            copies = reps if d > 30 else 1
            cw = ch = 2
            if video:
                c = t["cell"]
                x0, y0 = even(c[0] * w / info.width) if c[0] else 0, even(c[1] * h / info.height) if c[1] else 0
                cw = max(2, even((c[0] + c[2]) * w / info.width) - x0)
                ch = max(2, even((c[1] + c[3]) * h / info.height) - y0)
                cells.append((x0, y0))
            names = []
            for _ in range(copies):
                i = args.count("-i")
                args += ["-ss", f"{t['start']:.6f}", "-t", f"{d + 0.5:.6f}", "-i", t["src"].path]
                g += _tile_graph(info, t, i, cw, ch, fps, video, not video)
                names.append(f"[{'v' if video else 'a'}{i}]")
            f = "".join(names) + (f"concat=n={copies}:v={int(video)}:a={int(not video)}" if copies > 1
                                  else "null" if video else "anull")
            if copies == 1 and reps > 1:
                f += (f",loop=loop=-1:size={max(1, round(d * fps))},setpts=N/{fps:g}/TB" if video else
                      f",aloop=loop=-1:size={max(1, round(d * 48000))},asetpts=N/SR/TB")
            label = f"[p{len(labels)}]"
            g.append(f + (f",trim=end={dur:.3f}" if video else f",atrim=end={dur:.3f}") + label)
            labels.append(label)
        if video:
            g.append(_stack(labels, cells) + f",scale={w}:{h}[out]")
        elif music:
            margs, track = music_track(music, info.duration, args.count("-i"), 0.0, dur)
            args += margs
            if labels:
                g.append(_mix(labels) + "[all]")
            g.append(with_music("[all]" if labels else None, music, track) + ";[mix]anull[out]")
        else:
            g.append(_mix(labels) + "[out]")
        return [ffmpeg, "-v", "error"] + args + ["-filter_complex", ";".join(g), "-map", "[out]"]
    vt, at = [t for t in info.tiles if t["cell"]], [t for t in info.tiles if t["sound"]]
    if music and not music["keep"]:
        at = []
    return (build(vt, True) + ["-f", "rawvideo", "-pix_fmt", "rgb24", "-"] if vt else None,
            build(at, False) + ["-ac", "2", "-ar", str(Player.SR), "-f", "s16le", "-"] if at or music else None)


# ----------------------------------------------------------------- music track
# S["music"]: {path, song (analysis or None), duration, where, nth, volume, keep}
SONG_EXTS = AUDIO_EXTS + (".wma", ".aif", ".aiff")
MUSIC_STARTS = ["Best part", "Beginning"]
AUDIO_FMT = "aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo"


def clip_sound(info, S):
    """Is the clips' own sound part of the result?"""
    if not info.has_audio or S["fmt"] == "GIF":
        return False
    if S.get("music") and not S["music"]["keep"]:
        return False
    return S["fmt"].startswith("MP3") or not S["mute"]


def any_sound(info, S):
    return clip_sound(info, S) or bool(S.get("music") and S["fmt"] != "GIF")


def music_part(M, length):
    """(start, drop time or None) in the song for an output of this length."""
    if isinstance(M["where"], float):
        return min(M["where"], max(0.0, M["duration"] - 0.1)), None
    if M["where"] == MUSIC_STARTS[1] or not M["song"] or M["duration"] < length - 0.05:
        return 0.0, None
    parts = []
    for p in song_parts(M["song"], length, 0.25):
        if all(abs(p[0] - q[0]) > min(2.0, length / 3) for q in parts):
            parts.append(p)
    p = parts[M["nth"] % len(parts)]
    return p[0], p[1] if p[2] else None


def music_track(M, total, i, pos=0.0, dur=None):
    """(ffmpeg arguments, filters -> [music]) for the song as input i, covering
    dur seconds from pos of an output that is total seconds long."""
    dur = total - pos if dur is None else dur
    at = music_part(M, total)[0] + pos
    if at + dur <= M["duration"] + 0.05:
        args = ["-ss", f"{at:.4f}", "-t", f"{dur + 0.5:.4f}", "-i", M["path"]]
        g = f"[{i}:a:0]asetpts=PTS-STARTPTS"
    else:  # runs past the end of the song: start it over
        at %= M["duration"]
        args = ["-stream_loop", "-1", "-i", M["path"]]
        g = f"[{i}:a:0]asetpts=N/SR/TB,atrim=start={at:.4f}:end={at + dur + 0.5:.4f},asetpts=PTS-STARTPTS"
    g += f",aresample=48000,{AUDIO_FMT},volume={M['volume']:g},apad,atrim=end={dur:.4f}"
    if pos < 0.01:
        g += ",afade=t=in:d=0.03"
    out_t = min(1.5, total / 6)
    if pos + dur > total - out_t:
        g += f",afade=t=out:st={max(0.0, total - out_t - pos):.4f}:d={out_t:.4f}"
    return args, g + "[music]"


def with_music(own, M, music_graph):
    """Filters that mix the clips' sound [own] (or None) with [music] -> [mix]."""
    if not own:
        return f"{music_graph};[music]anull[mix]"
    return (f"{own}aresample=48000,{AUDIO_FMT},volume={M['keep']:g}[own];{music_graph};"
            "[own][music]amix=inputs=2:normalize=0,alimiter=limit=0.95:level=disabled[mix]")


def clip_inputs(info, segs):
    if getattr(info, "tiles", None):
        return collage_inputs(info)
    args = []
    for src, (s, e) in zip(getattr(info, "parts", None) or [info] * len(segs), segs):
        args += ["-ss", f"{s:.6f}", "-t", f"{e - s + 0.5:.6f}", "-i", src.path]
    return args


def _canvas_part(i, info, dur, S, want_v, want_a):
    """Filters that convert clip i to the canvas size, frame rate and audio format."""
    src, crop, out = info.parts[i], info.crops[i], []
    W, H = info.width, info.height
    if want_v:
        rate = fps_fraction(info.fps)
        n = max(1, int(round(dur * info.fps)))
        if src.has_video:
            f = f"[{i}:v:0]trim=end={dur - 0.001:.6f},setpts=PTS-STARTPTS,"
            if crop:
                f += f"crop={crop[0]}:{crop[1]}:{crop[2]}:{crop[3]},"
            # exactly n frames: repeat the last one if the video track is a little short
            f += f"fps={rate},tpad=stop=-1:stop_mode=clone,trim=end_frame={n},"
            if S["fit"] == FITS[1]:
                f += f"scale={W}:{H}:force_original_aspect_ratio=increase,crop={W}:{H},"
            else:
                f += (f"scale={W}:{H}:force_original_aspect_ratio=decrease,"
                      f"pad={W}:{H}:(ow-iw)/2:(oh-ih)/2,")
        else:  # a sound file between videos: black picture
            f = f"color=c=black:s={W}x{H}:r={rate},trim=end_frame={n},"
        out.append(f + f"setsar=1,format=yuv420p[v{i}]")
    if want_a:
        fmt = "aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo"
        if src.has_audio:
            out.append(f"[{i}:a:0]atrim=end={dur:.6f},asetpts=PTS-STARTPTS,aresample=48000,{fmt},"
                       f"apad,atrim=end={dur:.6f}[a{i}]")
        else:  # silent clip
            out.append(f"anullsrc=r=48000:cl=stereo,{fmt},atrim=end={dur:.6f}[a{i}]")
    return out


def map_mutes(info, segs, mutes):
    """Muted ranges on the output timeline. mutes: {source path: [(a, b), ...]}"""
    out, off = [], 0.0
    for src, (s, e) in zip(getattr(info, "parts", None) or [info] * len(segs), segs):
        for a, b in mutes.get(src.path, ()):
            lo, hi = max(a, s), min(b, e)
            if hi > lo:
                out.append((off + lo - s, off + hi - s))
        off += e - s
    return out


def resolve_encoder(S, hw):
    enc = S["encoder"]
    if enc == "Auto":
        return hw[0][1] if hw else "libx264"
    for label, codec in hw:
        if label == enc:
            return codec
    return "libx264"


def build_graph(info, segs, S, want_v, want_a, short, out_dur, gif=False, pixfmt=None):
    n = len(segs)
    parts = []
    want_out, want_a = want_a, want_a and clip_sound(info, S)
    collage = getattr(info, "tiles", None)
    if collage:
        parts += _collage_graph(info, want_v, want_a)
    # frame-exact trim of each input (input -t is only packet-accurate)
    for i, (s, e) in enumerate([] if collage else segs):
        if getattr(info, "parts", None):
            parts += _canvas_part(i, info, e - s, S, want_v, want_a)
            continue
        if want_v:
            # 1 ms margin so a frame sitting exactly on the end point is excluded
            parts.append(f"[{i}:v:0]trim=end={e - s - 0.001:.6f},setpts=PTS-STARTPTS[v{i}]")
        if want_a:
            parts.append(f"[{i}:a:0]atrim=end={e - s:.6f},asetpts=PTS-STARTPTS[a{i}]")
    if n > 1:
        ins = "".join((f"[v{i}]" if want_v else "") + (f"[a{i}]" if want_a else "") for i in range(n))
        outs = ("[vc]" if want_v else "") + ("[ac]" if want_a else "")
        parts.append(f"{ins}concat=n={n}:v={int(want_v)}:a={int(want_a)}{outs}")
        v, a = "[vc]", "[ac]"
    else:
        v, a = "[v0]", "[a0]"
    speed = S["speed"]
    fi, fo = min(S["fade_in"], out_dur / 2), min(S["fade_out"], out_dur / 2)
    if want_v:
        vf = []
        c = crop_box(info, S)
        if c:
            vf.append(f"crop={c[0]}:{c[1]}:{c[2]}:{c[3]}")
        if abs(speed - 1) > 1e-6:
            vf.append(f"setpts=PTS/{speed:g}")
            if speed > 1 and not gif:
                vf.append(f"fps={info.fps:g}")
        w, h = out_dims(info, S, short)
        cw, ch = (c[0], c[1]) if c else (info.width, info.height)
        if (w, h) != (cw, ch):
            vf.append(f"scale={w}:{h}:flags=lanczos" if gif else f"scale={w}:{h}")
        elif not gif:
            vf.append("scale=trunc(iw/2)*2:trunc(ih/2)*2")
        if fi > 0:
            vf.append(f"fade=t=in:st=0:d={fi:g}")
        if fo > 0:
            vf.append(f"fade=t=out:st={max(0, out_dur - fo):.3f}:d={fo:g}")
        if gif:
            vf.insert(0, f"fps={S['gif_fps']}")
            parts.append(f"{v}{','.join(vf)},split[g1][g2];[g1]palettegen=stats_mode=diff[pal];"
                         f"[g2][pal]paletteuse=dither=bayer:bayer_scale=5[vout]")
        else:
            if pixfmt:
                vf.append(f"format={pixfmt}")
            parts.append(f"{v}{','.join(vf)}[vout]")
    if want_out:
        af, tail = [], []
        for lo, hi in map_mutes(info, segs, S["mutes"]) if want_a else ():
            af.append(f"volume=enable='between(t,{lo:.3f},{hi:.3f})':volume=0")
        if abs(speed - 1) > 1e-6:
            af.append(atempo_chain(speed))
        if fi > 0:
            tail.append(f"afade=t=in:st=0:d={fi:g}")
        if fo > 0:
            tail.append(f"afade=t=out:st={max(0, out_dur - fo):.3f}:d={fo:g}")
        if S.get("music"):  # the song keeps its own speed; fades cover both
            track = music_track(S["music"], out_dur, clip_inputs(info, segs).count("-i"))[1]
            if want_a:
                parts.append(f"{a}{','.join(af) or 'anull'}[src]")
            parts.append(with_music("[src]" if want_a else None, S["music"], track))
            a, af = "[mix]", []
        parts.append(f"{a}{','.join(af + tail) or 'anull'}[aout]")
    return ";".join(parts)


def target_bitrates(S, out_dur, want_a):
    total = S["target_mb"] * 8000 * 0.94 * S.get("target_scale", 1.0) / max(out_dur, 0.1)  # kbit/s
    a_k = int(min(160, max(48, total * 0.12))) if want_a else 0
    v_k = int(total - a_k)
    return v_k, a_k, total


def plan_reencode(ffmpeg, info, segs, S, out, tmp, hw):
    """Steps for MP4 / WebM / GIF / MP3."""
    fmt = S["fmt"]
    is_gif, is_mp3, is_webm = fmt == "GIF", fmt.startswith("MP3"), fmt.startswith("WebM")
    if is_mp3 and not any_sound(info, S):
        raise RuntimeError("This file has no audio track.")
    if not is_mp3 and not info.has_video:
        raise RuntimeError("This file has no video. Use MP3 (audio only) instead.")
    src_dur = sum(e - s for s, e in segs)
    out_dur = src_dur / S["speed"]
    want_a = any_sound(info, S)
    target = S["quality"] == "Target file size" and not is_gif
    q = QUALITIES.index(S["quality"]) if not target else 1
    notes = []

    inputs = clip_inputs(info, segs)
    if S.get("music") and any_sound(info, S):
        inputs += music_track(S["music"], out_dur, 0)[0]
    head = [ffmpeg, "-hide_banner", "-y"] + inputs

    short = None
    v_k = a_k = 0
    if target:
        v_k, a_k, total = target_bitrates(S, out_dur, want_a)
        if is_mp3:
            a_k = int(min(320, max(32, total)))
        elif v_k < 60:
            raise RuntimeError(f"{S['target_mb']:g} MB is too small for {fmt_time(out_dur)} of video. "
                               "Pick a bigger size or a shorter clip.")
        elif S["res"] == "Original":
            fps = info.fps
            w, h = out_dims(info, S)
            thresh = 0.03 if is_webm else 0.045
            if v_k * 1000 / (w * h * fps) < thresh:
                for cand in (1080, 720, 540, 480, 360, 240):
                    if cand >= min(w, h):
                        continue
                    short = cand
                    cw, ch = out_dims(info, S, cand)
                    if v_k * 1000 / (cw * ch * fps) >= thresh:
                        break
                if short:
                    notes.append(f"Scaled down to {short}p to fit {S['target_mb']:g} MB.")

    if is_gif:
        g = build_graph(info, segs, S, True, False, short, out_dur, gif=True)
        cmd = head + ["-filter_complex", g, "-map", "[vout]", "-loop", "0", out]
        return [dict(cmd=cmd, dur=out_dur, weight=out_dur * 1.5)], notes

    if is_mp3:
        g = build_graph(info, segs, S, False, True, None, out_dur)
        aopts = ["-b:a", f"{a_k}k"] if target else ["-q:a", ["0", "2", "5"][q]]
        cmd = head + ["-filter_complex", g, "-map", "[aout]", "-c:a", "libmp3lame"] + aopts + [out]
        return [dict(cmd=cmd, dur=out_dur, weight=out_dur * 0.2)], notes

    # video formats
    if is_webm:
        enc = "libvpx-vp9"
        pixfmt = "yuv420p"
        aenc = ["-c:a", "libopus", "-b:a", f"{a_k}k" if target else ["160k", "128k", "80k"][q]]
    else:
        enc = resolve_encoder(S, hw)
        pixfmt = "nv12" if enc in ("h264_qsv", "h264_amf") else "yuv420p"
        aenc = ["-c:a", "aac", "-b:a", f"{a_k}k" if target else ["192k", "160k", "96k"][q]]

    def vopts():
        if enc == "libx264":
            o = ["-c:v", "libx264", "-preset", "medium"]
            o += (["-b:v", f"{v_k}k", "-maxrate", f"{int(v_k * 1.25)}k", "-bufsize", f"{v_k * 2}k"]
                  if target else ["-crf", ["18", "23", "28"][q]])
        elif enc == "libvpx-vp9":
            o = ["-c:v", "libvpx-vp9", "-row-mt", "1", "-deadline", "good", "-cpu-used", "2"]
            o += (["-b:v", f"{v_k}k", "-maxrate", f"{int(v_k * 1.25)}k"] if target
                  else ["-b:v", "0", "-crf", ["28", "34", "40"][q]])
        elif enc == "h264_nvenc":
            o = ["-c:v", "h264_nvenc", "-preset", "p5"]
            o += (["-rc", "vbr", "-b:v", f"{v_k}k", "-maxrate", f"{int(v_k * 1.3)}k",
                   "-bufsize", f"{v_k * 2}k"] if target else
                  ["-rc", "vbr", "-cq", ["19", "24", "30"][q], "-b:v", "0"])
        elif enc == "h264_amf":
            o = ["-c:v", "h264_amf", "-quality", "quality"]
            qp = ["20", "25", "31"][q]
            o += (["-rc", "vbr_peak", "-b:v", f"{v_k}k", "-maxrate", f"{int(v_k * 1.3)}k"]
                  if target else ["-rc", "cqp", "-qp_i", qp, "-qp_p", qp, "-qp_b", qp])
        else:  # qsv
            o = ["-c:v", "h264_qsv", "-preset", "slower"]
            o += (["-b:v", f"{v_k}k", "-maxrate", f"{int(v_k * 1.3)}k"] if target
                  else ["-global_quality", ["20", "25", "31"][q]])
        return o

    mp4flags = ["-movflags", "+faststart"] if not is_webm else []
    steps = []
    g = build_graph(info, segs, S, True, want_a, short, out_dur, pixfmt=pixfmt)
    cmd = head + ["-filter_complex", g, "-map", "[vout]", "-fps_mode", "passthrough"]
    cmd += vopts()
    cmd += (["-map", "[aout]"] + aenc) if want_a else ["-an"]
    cmd += mp4flags + [out]
    steps.append(dict(cmd=cmd, dur=out_dur, weight=out_dur * (1.0 if enc.startswith("lib") else 0.3),
                      hw=not enc.startswith("lib")))
    return steps, notes


def _copy_cmd(ffmpeg, info, s, e, out, mute):
    cmd = [ffmpeg, "-hide_banner", "-y", "-ss", f"{s:.3f}", "-i", info.path, "-t", f"{e - s:.3f}",
           "-map", "0:v?"]
    if not mute:
        cmd += ["-map", "0:a?"]
    cmd += ["-c", "copy", "-avoid_negative_ts", "make_zero"]
    if out.lower().endswith((".mp4", ".mov", ".m4v")):
        cmd += ["-movflags", "+faststart"]
    return cmd + [out]


def _write_list(path, files):
    with open(path, "w", encoding="utf-8") as f:
        for p in files:
            f.write("file '" + p.replace("\\", "/").replace("'", "'\\''") + "'\n")


def _smart_ok(info, S):
    # verified frame-exact on MP4/MOV; MKV/TS millisecond timestamps can slip a frame
    return (S["smart"] and info.has_video and info.codec == "h264"
            and info.path.lower().endswith((".mp4", ".mov", ".m4v"))
            and info.pix_fmt.startswith("yuv420p") and "10" not in info.pix_fmt)


def _smart_pieces(ffmpeg, info, s, e, tmp, tag):
    """Frame-exact, mostly lossless video for [s, e) as MPEG-TS pieces:
    re-encode s->k1 (first keyframe), stream-copy k1->k2 (last keyframe),
    re-encode k2->e. Returns (steps, files)."""
    d = e - s
    frame = 1.0 / (info.fps or 30)
    x264 = ["-c:v", "libx264", "-preset", "fast", "-crf", "15", "-pix_fmt", "yuv420p"]
    ts = ["-muxdelay", "0", "-muxpreload", "0", "-f", "mpegts"]

    def encode(a, b, name):
        p = os.path.join(tmp, f"{tag}_{name}.ts")
        return dict(cmd=[ffmpeg, "-hide_banner", "-y", "-ss", f"{a:.6f}", "-i", info.path,
                         "-t", f"{b - a - 0.001:.6f}", "-an", "-sn", "-map", "0:v:0"] + x264 + ts + [p],
                    dur=b - a, weight=b - a), p

    k1 = keyframe_after(ffmpeg, info.path, s, min(d, 30))
    if k1 is not None and k1 - s < frame * 0.75:
        k1 = s
    tail_kfs = keyframes_between(ffmpeg, info.path, max(s, e - 30), e + frame * 0.5)
    k2 = None
    for k in tail_kfs:
        if k <= e + frame * 0.25:
            k2 = k
    if k2 is not None and e - k2 < frame * 0.75:
        k2 = e
    if k1 is None or k2 is None or k2 - k1 < frame * 1.5:
        st, p = encode(s, e, "all")  # no copyable span: re-encode the (short) range
        return [st], [p]

    steps, files = [], []
    if k1 > s:
        st, p = encode(s, k1, "head")
        steps.append(st)
        files.append(p)
    # copy k1..k2: seek a little earlier so the split points are never the
    # first packet, then let the segment muxer cut exactly on k1 and k2
    s_in = max(0.0, s - 1.0)
    pattern = os.path.join(tmp, f"{tag}_c%03d.ts")
    if k1 - s_in < frame * 0.5:
        times, mid = f"{k2 - s_in:.6f}", 0
    else:
        times, mid = f"{k1 - s_in:.6f},{k2 - s_in:.6f}", 1
    steps.append(dict(cmd=[ffmpeg, "-hide_banner", "-y", "-ss", f"{s_in:.6f}",
                           "-t", f"{e - s_in + 1.0:.6f}", "-i", info.path, "-map", "0:v:0",
                           "-an", "-sn", "-c:v", "copy", "-bsf:v", "h264_mp4toannexb",
                           "-f", "segment", "-segment_times", times,
                           "-segment_time_delta", f"{frame * 0.4:.6f}", "-segment_format", "mpegts",
                           "-reset_timestamps", "1", pattern],
                      dur=e - s_in, weight=(k2 - k1) * 0.03))
    files.append(pattern % mid)
    if k2 < e:
        st, p = encode(k2, e, "end")
        steps.append(st)
        files.append(p)
    return steps, files


def plan_copy(ffmpeg, info, segs, S, out, tmp, tag, notes):
    """Lossless export of one or more ranges into one file."""
    if getattr(info, "tiles", None):
        raise RuntimeError("Fast copy can't make a collage. Use MP4 (H.264).")
    if getattr(info, "parts", None):
        raise RuntimeError("Fast copy can't join clips from different videos. Use MP4 (H.264).")
    mute = S["mute"] or not info.has_audio
    total = sum(e - s for s, e in segs)
    mp4_like = out.lower().endswith((".mp4", ".mov", ".m4v"))
    faststart = ["-movflags", "+faststart"]
    smart = _smart_ok(info, S)
    if S["smart"] and info.has_video and not smart and "smartcodec" not in notes:
        notes.append("smartcodec")

    if not smart:
        if len(segs) == 1:
            s, e = segs[0]
            return [dict(cmd=_copy_cmd(ffmpeg, info, s, e, out, S["mute"]), dur=total, weight=total * 0.03)]
        steps, parts = [], []
        for i, (s, e) in enumerate(segs):
            p = os.path.join(tmp, f"{tag}_part{i:03d}.mkv")
            steps.append(dict(cmd=_copy_cmd(ffmpeg, info, s, e, p, S["mute"]), dur=e - s, weight=(e - s) * 0.03))
            parts.append(p)
        lst = os.path.join(tmp, f"{tag}_join.txt")
        _write_list(lst, parts)
        cmd = [ffmpeg, "-hide_banner", "-y", "-f", "concat", "-safe", "0", "-i", lst,
               "-map", "0", "-c", "copy", "-avoid_negative_ts", "make_zero"]
        steps.append(dict(cmd=cmd + (faststart if mp4_like else []) + [out], dur=total, weight=total * 0.03))
        return steps

    # smart: video lossless (except the bit before each first keyframe);
    # audio re-encoded once at high quality so it is sample-accurate.
    steps, vfiles = [], []
    for i, (s, e) in enumerate(segs):
        st, fl = _smart_pieces(ffmpeg, info, s, e, tmp, f"{tag}s{i}")
        steps += st
        vfiles += fl
    vl = os.path.join(tmp, f"{tag}_v.txt")
    _write_list(vl, vfiles)
    cmd = [ffmpeg, "-hide_banner", "-y", "-f", "concat", "-safe", "0", "-i", vl]
    if not mute:
        apath = os.path.join(tmp, f"{tag}_audio.m4a")
        ains = []
        for s, e in segs:
            ains += ["-ss", f"{s:.6f}", "-t", f"{e - s + 0.5:.6f}", "-i", info.path]
        n = len(segs)
        graph = ";".join(f"[{i}:a:0]atrim=end={e - s:.6f},asetpts=PTS-STARTPTS[a{i}]"
                         for i, (s, e) in enumerate(segs))
        graph += ";" + "".join(f"[a{i}]" for i in range(n)) + f"concat=n={n}:v=0:a=1[a]"
        steps.append(dict(cmd=[ffmpeg, "-hide_banner", "-y"] + ains +
                          ["-filter_complex", graph, "-map", "[a]", "-c:a", "aac", "-b:a", "256k", apath],
                          dur=total, weight=total * 0.05))
        cmd += ["-i", apath, "-map", "0:v:0", "-map", "1:a:0"]
    else:
        cmd += ["-map", "0:v:0"]
    # assemble in MP4 (MKV mis-times the stitched stream), remux if needed
    joined = out if mp4_like else os.path.join(tmp, f"{tag}_smart.mp4")
    steps.append(dict(cmd=cmd + ["-c", "copy", "-t", f"{total:.6f}"] + faststart + [joined],
                      dur=total, weight=total * 0.03))
    if not mp4_like:
        steps.append(dict(cmd=[ffmpeg, "-hide_banner", "-y", "-i", joined, "-map", "0", "-c", "copy", out],
                          dur=total, weight=total * 0.03))
    return steps


def plan_copy_music(ffmpeg, info, segs, S, out, tmp, tag, notes):
    """Fast copy, then the music goes in without touching the picture."""
    ext = os.path.splitext(out)[1].lower()
    mid, own, M = os.path.join(tmp, f"{tag}_nomusic{ext}"), clip_sound(info, S), S["music"]
    steps = []
    if own or info.has_video:
        steps = plan_copy(ffmpeg, info, segs, dict(S, mute=not own), mid, tmp, tag, notes)
    total = sum(e - s for s, e in segs)
    args, track = music_track(M, total, 1 if steps else 0)
    cmd = [ffmpeg, "-hide_banner", "-y"] + (["-i", mid] if steps else []) + args
    cmd += ["-filter_complex", with_music("[0:a:0]" if own else None, M, track)]
    if info.has_video:
        cmd += ["-map", "0:v:0", "-c:v", "copy"]
    cmd += ["-map", "[mix]"] + (["-c:a", "aac"] if ext in (".mp4", ".mov", ".m4v", ".mkv") else [])
    cmd += ["-b:a", "256k"] if ext not in (".wav", ".flac") else []
    if ext in (".mp4", ".mov", ".m4v"):
        cmd += ["-movflags", "+faststart"]
    return steps + [dict(cmd=cmd + [out], dur=total, weight=total * 0.05)]


def snap_segments(info, segs):
    """Align cut points to the video frame grid so each clip's audio and video
    are exactly the same length (otherwise joins gain a duplicate frame)."""
    if not info.has_video or not info.fps or getattr(info, "tiles", None):
        return segs
    f = info.fps
    out = []
    if getattr(info, "parts", None):  # whole number of output frames per clip
        for src, (s, e) in zip(info.parts, segs):
            s2 = math.ceil(s * src.fps - 1e-6) / src.fps if src.has_video else s
            out.append((s2, s2 + max(1, round((e - s2) * f)) / f))
        return out
    for s, e in segs:
        s2 = math.ceil(s * f - 1e-6) / f
        e2 = min(math.ceil(e * f - 1e-6) / f, info.duration)
        out.append((s2, e2) if e2 - s2 >= 1 / f else (s, e))
    return out


# ================================================================= frames export / rebuild
def fps_fraction(f):
    """Exact ffmpeg rate string for a float fps (29.97 -> 30000/1001)."""
    for num in (24000, 30000, 48000, 60000, 120000):
        if abs(f - num / 1001) < 0.005:
            return f"{num}/1001"
    if abs(f - round(f)) < 0.005:
        return str(int(round(f)))
    return f"{int(round(f * 1000))}/1000"


def parse_fps(text):
    """'29.97', '30', '30000/1001' -> (rate string, float). Raises ValueError."""
    t = (text or "").strip()
    m = re.fullmatch(r"(\d+(?:\.\d+)?)\s*/\s*(\d+(?:\.\d+)?)", t)
    if m:
        f = float(m.group(1)) / float(m.group(2))
    else:
        f = first_number(t)
        if f is None:
            raise ValueError("bad fps")
    if not 0.1 <= f <= 1000:
        raise ValueError("bad fps")
    return (t.replace(" ", "") if m else fps_fraction(f)), f


def natural_key(name):
    return [int(p) if p.isdigit() else p.lower() for p in re.split(r"(\d+)", name)]


def path_size(p):
    if os.path.isfile(p):
        return os.path.getsize(p)
    total = 0
    for root, _, files in os.walk(p):
        for n in files:
            try:
                total += os.path.getsize(os.path.join(root, n))
            except OSError:
                pass
    return total


def unique_dir(path):
    """path, or path_2, path_3... so frames never land on top of an old folder."""
    if not os.path.exists(path):
        return path
    i = 2
    while os.path.exists(f"{path}_{i}"):
        i += 1
    return f"{path}_{i}"


def plan_frames(ffmpeg, info, segs, S, folder):
    """Steps that write frame_000001.png... (+ audio.flac + manifest) into folder."""
    if not info.has_video:
        raise RuntimeError("This file has no video, so there are no frames to export.")
    src_dur = sum(e - s for s, e in segs)
    out_dur = src_dur / S["speed"]
    want_a = any_sound(info, S)
    jpg = S.get("frame_fmt", FRAME_FMTS[0]).startswith("JPG")
    ext = ".jpg" if jpg else ".png"
    rate = fps_fraction(info.fps)
    w, h = out_dims(info, S)

    inputs = clip_inputs(info, segs)
    if S.get("music") and any_sound(info, S):
        inputs += music_track(S["music"], out_dur, 0)[0]
    head = [ffmpeg, "-hide_banner", "-y"] + inputs
    pattern = os.path.join(folder.replace("%", "%%"), FRAME_PREFIX + "%06d" + ext)
    g = build_graph(info, segs, S, True, False, None, out_dur,
                    pixfmt="yuvj444p" if jpg else "rgb24")
    vcodec = ["-c:v", "mjpeg", "-q:v", "2"] if jpg else ["-c:v", "png"]
    steps = [dict(cmd=head + ["-filter_complex", g, "-map", "[vout]", "-fps_mode", "cfr",
                              "-r", rate, "-start_number", "1"] + vcodec + [pattern],
                  dur=out_dur, weight=out_dur * 1.2, mkdir=folder)]
    if want_a:
        ga = build_graph(info, segs, S, False, True, None, out_dur)
        steps.append(dict(cmd=head + ["-filter_complex", ga, "-map", "[aout]", "-c:a", "flac",
                                      os.path.join(folder, "audio.flac")],
                          dur=out_dur, weight=out_dur * 0.1))

    def write_manifest():
        count = len([n for n in os.listdir(folder)
                     if n.startswith(FRAME_PREFIX) and n.lower().endswith(ext)])
        data = {"clipper_frames": 1, "fps": rate, "fps_float": round(info.fps, 6),
                "frame_count": count, "width": w, "height": h,
                "pattern": FRAME_PREFIX + "%06d" + ext, "first_number": 1,
                "audio": "audio.flac" if want_a else None,
                "duration": round(count / parse_fps(rate)[1], 6),
                "source": ", ".join(dict.fromkeys(os.path.basename(i.path) for i in
                                                  getattr(info, "parts", None) or
                                                  [t["src"] for t in getattr(info, "tiles", [])] or [info])),
                "segments": [[round(s, 6), round(e, 6)] for s, e in segs],
                "speed": S["speed"], "exported": time.strftime("%Y-%m-%d %H:%M:%S")}
        with open(os.path.join(folder, MANIFEST), "w", encoding="utf-8") as f:
            json.dump(data, f, indent=1)
    steps.append(dict(fn=write_manifest, dur=0, weight=0.01))
    return steps


def find_frames_root(folder):
    """The folder itself, or its single subfolder (common after unzipping)."""
    def has_frames(d):
        try:
            names = os.listdir(d)
        except OSError:
            return False
        return MANIFEST in names or any(n.lower().endswith(IMG_EXTS) for n in names)
    if has_frames(folder):
        return folder
    subs = [os.path.join(folder, n) for n in os.listdir(folder)
            if os.path.isdir(os.path.join(folder, n)) and not n.startswith(("__MACOSX", "."))]
    for d in subs:
        if has_frames(d):
            return d
    return folder


def scan_frames(folder):
    """What's in a frames folder: frames (sorted), manifest, audio files, notes."""
    folder = find_frames_root(folder)
    names = sorted(os.listdir(folder), key=natural_key)
    manifest = None
    if MANIFEST in names:
        try:
            with open(os.path.join(folder, MANIFEST), "r", encoding="utf-8") as f:
                manifest = json.load(f)
        except Exception:
            manifest = None
    imgs = [n for n in names if n.lower().endswith(IMG_EXTS) and
            os.path.isfile(os.path.join(folder, n))]
    notes = []
    if manifest and isinstance(manifest.get("pattern"), str):
        ext = os.path.splitext(manifest["pattern"])[1].lower()
        own = [n for n in imgs if n.startswith(FRAME_PREFIX) and n.lower().endswith(ext)]
        if own:
            imgs = own
    # one image type only (ffmpeg reads them as one stream)
    by_ext = {}
    for n in imgs:
        e = os.path.splitext(n)[1].lower()
        e = ".jpg" if e == ".jpeg" else ".tif" if e == ".tiff" else e
        by_ext.setdefault(e, []).append(n)
    ext, frames = None, []
    if by_ext:
        ext = max(by_ext, key=lambda k: len(by_ext[k]))
        frames = by_ext[ext]
        skipped = sum(len(v) for k, v in by_ext.items() if k != ext)
        if skipped:
            notes.append(f"{skipped} image(s) of another type were skipped (only {ext} used).")
    audio = [n for n in names if n.lower().endswith(AUDIO_EXTS) and
             os.path.isfile(os.path.join(folder, n))]
    if manifest and manifest.get("frame_count") and manifest["frame_count"] != len(frames):
        notes.append(f"Frame count changed ({manifest['frame_count']} exported, "
                     f"{len(frames)} now), so the sound may drift from the picture.")
    return dict(folder=folder, frames=frames, ext=ext, manifest=manifest, audio=audio, notes=notes)


def plan_rebuild(ffmpeg, scan, rate, audio, crf, out):
    """Steps that encode the frames (fed through a pipe) into an MP4."""
    frames = scan["frames"]
    if not frames:
        raise RuntimeError("No frames found in that folder.")
    folder = scan["folder"]
    with Image.open(os.path.join(folder, frames[0])) as im:
        w, h = im.size
    W, H = even(w), even(h)
    fps = parse_fps(rate)[1]
    dur = len(frames) / fps
    cmd = [ffmpeg, "-hide_banner", "-y", "-f", PIPE_DEMUX[scan["ext"]], "-framerate", rate,
           "-i", "-"]
    if audio:
        cmd += ["-i", os.path.join(folder, audio)]
    cmd += ["-map", "0:v:0"]
    if audio:
        cmd += ["-map", "1:a:0", "-c:a", "aac", "-b:a", "192k"]
    # frames that differ in size (edited ones) are fitted into the first frame's size
    vf = (f"scale={W}:{H}:force_original_aspect_ratio=decrease,"
          f"pad={W}:{H}:(ow-iw)/2:(oh-ih)/2,setsar=1,format=yuv420p")
    cmd += ["-vf", vf, "-c:v", "libx264", "-preset", "medium", "-crf", crf,
            "-fps_mode", "cfr", "-r", rate, "-t", f"{dur:.6f}", "-movflags", "+faststart", out]
    return [dict(cmd=cmd, dur=dur, weight=dur,
                 feed=[os.path.join(folder, n) for n in frames])], (W, H, dur)


def plan_export(ffmpeg, info, segs, S, out, tmp, hw, tag="j"):
    notes = []
    segs = snap_segments(info, segs)
    if S["fmt"].startswith("Frames"):
        return plan_frames(ffmpeg, info, segs, S, out), notes
    if S["fmt"].startswith("Original"):
        if S.get("music"):
            return plan_copy_music(ffmpeg, info, segs, S, out, tmp, tag, notes), notes
        return plan_copy(ffmpeg, info, segs, S, out, tmp, tag, notes), notes
    return plan_reencode(ffmpeg, info, segs, S, out, tmp, hw)


def estimate_bytes(info, S, segs, hw):
    if not info or not segs:
        return None
    src = sum(e - s for s, e in segs)
    fmt = S["fmt"]
    if fmt.startswith("Original"):
        return info.size * src / info.duration if info.duration else None
    out_dur = src / S["speed"]
    if fmt.startswith("Frames"):
        w, h = out_dims(info, S)
        per = w * h * (0.2 if S.get("frame_fmt", "").startswith("JPG") else 1.4)
        a = 0 if not any_sound(info, S) else 700_000 / 8 * out_dur
        return per * info.fps * out_dur + a
    is_mp3, is_gif = fmt.startswith("MP3"), fmt == "GIF"
    target = S["quality"] == "Target file size" and not is_gif
    if target:
        return S["target_mb"] * 1e6 * 0.95
    q = QUALITIES.index(S["quality"])
    if is_mp3:
        return [245, 190, 130][q] * 1000 / 8 * out_dur
    w, h = out_dims(info, S)
    if is_gif:
        return w * h * float(S["gif_fps"]) * out_dur * 0.12
    bpp = [0.10, 0.06, 0.035][q]
    if fmt.startswith("WebM"):
        bpp *= 0.65
    elif resolve_encoder(S, hw) != "libx264":
        bpp *= 1.3
    v = w * h * info.fps * bpp
    a = 0 if not any_sound(info, S) else [192, 160, 96][q] * 1000
    return (v + a) / 8 * out_dur


# ================================================================= songs: finding the drops
SONG_SR = 11025
SONG_HOP = 256


def analyze_song(ffmpeg, path):
    """Listen to a song: {"duration", "beat", "points": [(time, score, is_drop)]}.

    Points are moments worth building a clip around, best first. A drop is a jump
    in loudness and bass that stays up; without one, the fullest parts are used."""
    r = subprocess.run([ffmpeg, "-v", "error", "-i", path, "-vn", "-ac", "1", "-ar", str(SONG_SR),
                        "-f", "s16le", "-"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                       stdin=subprocess.DEVNULL, creationflags=NOWIN)
    x = np.frombuffer(r.stdout[:len(r.stdout) // 2 * 2], dtype="<i2")
    size, hop, fr = 1024, SONG_HOP, SONG_SR / SONG_HOP
    if len(x) < SONG_SR // 2 or int(np.abs(x[::7].astype(np.int32)).max()) < 50:
        raise RuntimeError("no sound found")
    n = max(1, (len(x) - size) // hop + 1)
    win = np.hanning(size).astype(np.float32)
    freqs = np.fft.rfftfreq(size, 1 / SONG_SR)
    edges = np.geomspace(30, SONG_SR / 2, 21)
    band_of = np.clip(np.searchsorted(edges, freqs, side="right") - 1, -1, 19)
    bass_bins = (freqs >= 30) & (freqs <= 150)
    full, bass, bands = np.empty(n), np.empty(n), np.empty((n, 20))
    for a in range(0, n, 2048):  # in blocks, so an hour-long mix doesn't fill the memory
        idx = np.arange(a, min(n, a + 2048))[:, None] * hop + np.arange(size)[None, :]
        p = np.abs(np.fft.rfft(x[np.minimum(idx, len(x) - 1)] * (win / 32768), axis=1)) ** 2
        b = slice(a, a + len(p))
        full[b], bass[b] = np.sqrt(p[:, 1:].sum(1)), np.sqrt(p[:, bass_bins].sum(1))
        for k in range(20):
            bands[b, k] = p[:, band_of == k].sum(1)
    ref = lambda v: float(np.percentile(v, 95)) or 1.0
    power = 0.5 * np.clip(full / ref(full), 0, 1.2) + 0.5 * np.clip(bass / ref(bass), 0, 1.2)
    logb = np.log1p(1000 * bands / (bands.max() or 1.0))
    onset = np.zeros(n)
    onset[1:] = np.maximum(np.diff(logb, axis=0), 0).sum(1)

    csum = np.concatenate([[0.0], np.cumsum(power)])

    def mean(lo, hi):  # average power between two frame offsets, for every frame
        i = np.arange(n)
        a, b = np.clip(i + lo, 0, n), np.clip(i + hi, 0, n)
        return (csum[b] - csum[a]) / np.maximum(1, b - a)
    s = lambda sec: int(round(sec * fr))
    after, near = mean(0, s(7)), mean(0, s(1.5))
    before, just = mean(-s(5), -s(0.1)), mean(-s(1.5), -s(0.1))
    early = np.arange(n) < s(3)          # nothing to drop from yet
    late = np.arange(n) > n - s(4)       # nothing left after it
    jump = np.where(early, 0, np.maximum(0, after - before))
    snap = np.where(early, 0, np.maximum(0, near - just))
    score = after + 1.5 * jump + 0.8 * snap - np.where(late, 0.6, 0)

    points, free = [], np.ones(n, bool)
    top = float(after.max()) or 1.0
    for i in np.argsort(-score):
        if not free[i]:
            continue
        free[max(0, i - s(4)):i + s(4)] = False
        # settle on the actual hit: the strongest onset right around the jump
        a, b = max(0, i - s(0.4)), min(n, i + s(0.4) + 1)
        j = a + int(np.argmax(onset[a:b] * (0.3 + power[np.minimum(np.arange(a, b) + 2, n - 1)])))
        if after[i] >= 0.6 * top or not points:  # leave out quiet intros and breaks
            hit = j * hop / SONG_SR + size / 2 / SONG_SR
            points.append((max(0.0, float(hit)), float(score[i]), bool(jump[i] > 0.15 and snap[i] > 0.15)))
        if len(points) >= 400:
            break

    # beat length, from how strongly the onsets repeat
    beat, o = None, onset[:int(600 * fr)] - onset[:int(600 * fr)].mean()
    if len(o) > s(8):
        f = np.fft.rfft(o, 2 * len(o))
        ac = np.fft.irfft(np.abs(f) ** 2)[:s(1.5)]
        lags = np.arange(s(60 / 185), s(60 / 65))
        w = ac[lags] * np.exp(-0.5 * (np.log2(lags / fr / 0.5) / 0.7) ** 2)
        k = int(lags[int(np.argmax(w))])
        if ac[k] > 0.08 * ac[0]:
            y0, y1, y2 = ac[k - 1], ac[k], ac[k + 1]
            d = y0 - 2 * y1 + y2
            beat = float((k + (0.5 * (y0 - y2) / d if d else 0)) / fr)
    grid = np.arange(0, n + s(0.5), max(1, s(0.5)))
    loud = [0.0] + list(np.cumsum(np.interp(grid, np.arange(n), after)))
    return dict(duration=len(x) / SONG_SR, beat=beat, points=points, loud=loud, top=top)


BATCH_LEADS = {"After a short build-up": 0.25, "Right at the start": 0.0, "Halfway through": 0.5}


def song_parts(song, length, lead):
    """Ways to cover a clip of this length: [(start, drop time, is_drop, score)], best first."""
    room = song["duration"] - length
    t0, s0, d0 = song["points"][0]
    if room <= 0:  # song shorter than the clip: play all of it, repeating
        return [(0.0, t0, d0, s0)]
    want = lead * length
    if 0 < lead < 0.5:
        want = min(want, 5.0)
    beat = song["beat"]
    if beat and want > 0:  # begin on a beat, whole bars before the drop where they fit
        unit = beat * 4 if want >= beat * 3 else beat
        want = max(1, round(want / unit)) * unit
    want = min(want, length * 0.6)
    out = []
    for t, score, is_drop in song["points"]:
        start = min(max(0.0, t - want), room)
        shift = abs((t - start) - want) / length  # song's edge pushed the drop off its spot
        if t - start < length * 0.9:
            out.append((start, t, is_drop, score - shift))
    out.sort(key=lambda p: -p[3])
    return out or [(min(t0, room), t0, d0, s0)]


def plan_parts(song, lengths, lead, taken=()):
    """One part of the song per clip length. Parts are kept from overlapping as
    long as the song has enough good material; after that the best ones repeat."""
    room = song["duration"]

    def loudness(start, length):
        a, b = int(start * 2), max(int(start * 2) + 1, int((start + length) * 2))
        c = song["loud"]
        a, b = min(a, len(c) - 2), min(b, len(c) - 1)
        return (c[b] - c[a]) / max(1, b - a) / song["top"]

    def run(first):
        used, out, cost, total = list(taken), [], 0, 0.0
        for i, length in enumerate(lengths):
            if i == 0 and first:
                options = [first]
            else:
                options = list(parts[length])
                for a, b in used:  # also the spots right next to parts in use
                    for start in (b, a - length):
                        if 0 <= start <= room - length and loudness(start, length) >= 0.6:
                            near = min(song["points"], key=lambda p: abs(p[0] - start))
                            inside = start <= near[0] < start + length
                            options.append((start, near[0] if inside else start, inside and near[2],
                                            loudness(start, length) - 0.5))
            uses = [sum(1 for a, b in used if min(p[0] + length, b) - max(p[0], a) > 0.05)
                    for p in options]
            k = min(range(len(options)), key=lambda k: (uses[k], -options[k][3]))
            cost, total = cost + uses[k], total + options[k][3]
            used.append((options[k][0], options[k][0] + length))
            out.append(options[k])
        return cost, -total, out
    if not lengths:
        return []
    parts = {length: song_parts(song, length, lead) for length in lengths}
    best = run(None)
    if best[0]:  # parts collide: a different first pick may leave room for all of them
        firsts = parts[lengths[0]][:25]
        if room > lengths[0]:
            firsts += [(s, s, False, 0.0) for s in (0.0, room - lengths[0])
                       if loudness(s, lengths[0]) >= 0.6]
        best = min([best] + [run(p) for p in firsts], key=lambda r: r[:2])
    return best[2]


BATCH_SOUNDS = {"Replace": 0.0, "Keep quietly": 0.25, "Keep at full": 1.0}


def batch_audio(info, clip, song_path, song, start, keep, first=0):
    """(ffmpeg inputs for the song and the clip's own sound, filter graph -> [a])."""
    d = clip.end - clip.start
    loops = song["duration"] < d - 0.05
    args = (["-stream_loop", "-1", "-i", song_path] if loops else
            ["-ss", f"{start:.4f}", "-t", f"{d + 0.5:.4f}", "-i", song_path])
    fmt = "aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo"
    out_t = min(1.5, d / 6)
    g = (f"[{first}:a:0]asetpts=N/SR/TB,atrim=end={d:.4f},aresample=48000,{fmt},"
         f"afade=t=in:d=0.03,afade=t=out:st={d - out_t:.4f}:d={out_t:.4f},apad,atrim=end={d:.4f}")
    if keep and info.has_audio:
        args += ["-ss", f"{clip.start:.4f}", "-t", f"{d + 0.5:.4f}", "-i", info.path]
        own = f"[{first + 1}:a:0]asetpts=PTS-STARTPTS,atrim=end={d:.4f},aresample=48000,{fmt},volume={keep:g}"
        for a, b in map_mutes(info, [(clip.start, clip.end)], {info.path: getattr(info, "mutes", [])}):
            own += f",volume=enable='between(t,{a:.3f},{b:.3f})':volume=0"
        g += (f"[s];{own},apad,atrim=end={d:.4f}[o];[s][o]amix=inputs=2:normalize=0,"
              "alimiter=limit=0.95:level=disabled")
    return args, g + "[a]"


def plan_batch(ffmpeg, clip, song_path, song, start, S, keep, out, hw):
    """One step: the clip with this part of the song. The picture is copied
    untouched when the whole clip is used as it is."""
    info, d = clip.info, clip.end - clip.start
    crop = crop_box(info, S)
    whole = clip.start < 0.001 and clip.end > info.duration - 0.001
    aargs, g = batch_audio(info, clip, song_path, song, start, keep, first=1)
    cmd = [ffmpeg, "-hide_banner", "-y"]
    copy = whole and not crop and info.codec in ("h264", "hevc")
    if copy:
        cmd += ["-i", info.path] + aargs + ["-filter_complex", g, "-map", "0:v:0", "-c:v", "copy"]
        cmd += ["-tag:v", "hvc1"] if info.codec == "hevc" else []
        enc = "copy"
    else:
        enc = resolve_encoder(S, hw)
        cmd += ["-ss", f"{clip.start:.4f}", "-t", f"{d:.4f}", "-i", info.path] + aargs
        vf = f"crop={crop[0]}:{crop[1]}:{crop[2]}:{crop[3]}," if crop else ""
        vf += "scale=trunc(iw/2)*2:trunc(ih/2)*2,format=" + (
            "nv12" if enc in ("h264_qsv", "h264_amf") else "yuv420p")
        cmd += ["-filter_complex", f"[0:v:0]{vf}[v];{g}", "-map", "[v]", "-c:v", enc]
        cmd += {"libx264": ["-preset", "medium", "-crf", "18"],
                "h264_nvenc": ["-preset", "p5", "-rc", "vbr", "-cq", "19", "-b:v", "0"],
                "h264_amf": ["-quality", "quality", "-rc", "cqp", "-qp_i", "20", "-qp_p", "20", "-qp_b", "20"],
                "h264_qsv": ["-preset", "slower", "-global_quality", "20"]}[enc]
    cmd += ["-map", "[a]", "-c:a", "aac", "-b:a", "192k", "-t", f"{d:.4f}", "-movflags", "+faststart", out]
    return dict(cmd=cmd, dur=d, weight=1.0, hw=enc.startswith("h264_"))


# ================================================================= workers
class FrameWorker(threading.Thread):
    """Grabs preview frames in the background; only the newest request matters."""

    def __init__(self, app):
        super().__init__(daemon=True)
        self.app = app
        self.cv = threading.Condition()
        self.pending = None

    def request(self, info, t, w, h):
        with self.cv:
            self.pending = (info, t, w, h)
            self.cv.notify()

    def run(self):
        while True:
            with self.cv:
                while self.pending is None:
                    self.cv.wait()
                info, t, w, h = self.pending
                self.pending = None
            img = grab_frame(self.app.ffmpeg, info.path, t, w, h)
            if img is not None:
                self.app.ui(lambda img=img, p=info.path: self.app.show_frame(img, p))


class ThumbCache(threading.Thread):
    """Zoom-aware timeline thumbnails at power-of-two levels, fetched lazily."""
    BASE = 16
    MAX_LEVEL = 12

    def __init__(self, app, info, th):
        super().__init__(daemon=True)
        self.app, self.info = app, info
        self.th = even(th)
        self.tw = even(th * info.aspect)
        self.cache = {}
        self.version = 0
        self.wants = {"source": [], "strip": []}  # who asked: source timeline / clip strip
        self.cv = threading.Condition()
        self.alive = True

    def step(self, level):
        return self.info.duration / (self.BASE * 2 ** level)

    def request(self, keys, who="source"):
        with self.cv:
            self.wants[who] = [k for k in keys if k not in self.cache]
            self.cv.notify()

    def lookup(self, t, level):
        for lv in range(level, -1, -1):
            k = (lv, int(t / self.step(lv)))
            if k in self.cache:
                return self.cache[k]
        return None

    def run(self):
        while self.alive:
            with self.cv:
                while self.alive and not any(self.wants.values()):
                    self.cv.wait()
                if not self.alive:
                    return
                key = (self.wants["source"] or self.wants["strip"]).pop(0)
            if key in self.cache:
                continue
            lv, idx = key
            t = min((idx + 0.5) * self.step(lv), self.info.duration - 0.05)
            img = grab_frame(self.app.ffmpeg, self.info.path, max(0.0, t), self.tw, self.th)
            self.cache[key] = img
            self.version += 1
            self.app.ui(self.app.thumbs_changed)


class Player(threading.Thread):
    """Preview playback: raw frames from ffmpeg paced in real time, plus optional audio."""
    SR = 48000
    COLLAGE_FPS = 20.0

    def __init__(self, ffmpeg, info, t0, t1, w, h, sound, cmds=None, audio_cmd=None):
        super().__init__(daemon=True)
        self.ffmpeg, self.info = ffmpeg, info
        self.t0, self.t1, self.w, self.h = t0, t1, w, h
        self.audio_cmd = audio_cmd  # replaces the plain sound of the file (music mixed in)
        self.cmds = cmds  # (video, audio) commands of a collage preview
        self.fps = max(5.0, min(info.fps, self.COLLAGE_FPS if cmds else 30.0))
        self.sound = bool(sound and HAS_SD and (info.has_audio or audio_cmd or (cmds and cmds[1])))
        self.stop_ev = threading.Event()
        self.go = threading.Event()
        self.lock = threading.Lock()
        self.latest = None
        self.done = False
        self.user_stopped = False
        self.procs = []

    def stop(self):
        self.user_stopped = True
        self.stop_ev.set()
        for p in self.procs:
            try:
                p.kill()
            except Exception:
                pass

    def take(self):
        with self.lock:
            f, self.latest = self.latest, None
            return f

    def _audio(self):
        dur = max(0.05, self.t1 - self.t0)
        cmd = [self.ffmpeg, "-v", "error", "-ss", f"{self.t0:.3f}", "-i", self.info.path,
               "-t", f"{dur:.3f}", "-vn", "-ac", "2", "-ar", str(self.SR), "-f", "s16le", "-"]
        if self.cmds:
            cmd = self.cmds[1]
        elif self.audio_cmd:
            cmd = self.audio_cmd
        stream = None
        try:
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                 creationflags=NOWIN)
            self.procs.append(p)
            chunk = self.SR * 4 // 25  # 40 ms
            first = p.stdout.read(chunk)
            stream = sd.RawOutputStream(samplerate=self.SR, channels=2, dtype="int16",
                                        latency="low")
            while not self.go.wait(0.02):
                if self.stop_ev.is_set():
                    return
            stream.start()
            buf = first
            while buf and not self.stop_ev.is_set():
                stream.write(buf)
                buf = p.stdout.read(chunk)
        except Exception:
            pass
        finally:
            if stream is not None:
                try:
                    stream.abort()
                    stream.close()
                except Exception:
                    pass

    def run(self):
        at = None
        if self.sound:
            at = threading.Thread(target=self._audio, daemon=True)
            at.start()
        try:
            if self.info.has_video:
                self._video()
            else:
                self.go.set()
                start = time.perf_counter()
                while not self.stop_ev.is_set():
                    t = self.t0 + time.perf_counter() - start
                    if t >= self.t1:
                        break
                    with self.lock:
                        self.latest = (t, None)
                    self.stop_ev.wait(0.03)
        finally:
            self.stop_ev.set()
            for p in self.procs:
                try:
                    p.kill()
                except Exception:
                    pass
            self.done = True

    def _video(self):
        dur = max(0.05, self.t1 - self.t0)
        cmd = [self.ffmpeg, "-v", "error", "-ss", f"{self.t0:.3f}", "-i", self.info.path,
               "-t", f"{dur:.3f}", "-an", "-vf", f"fps={self.fps:g},scale={self.w}:{self.h}",
               "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
        if self.cmds:
            cmd = self.cmds[0]
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                             creationflags=NOWIN)
        self.procs.append(p)
        size = self.w * self.h * 3
        i = 0
        start = None
        while not self.stop_ev.is_set():
            buf = read_exact(p.stdout, size)
            if buf is None:
                break
            now = time.perf_counter()
            if start is None:
                start = now
                self.go.set()
            delay = start + i / self.fps - now
            if delay > 0:
                if self.stop_ev.wait(delay):
                    break
            elif delay < -0.15:  # falling behind: drop this frame
                i += 1
                continue
            with self.lock:
                self.latest = (self.t0 + i / self.fps, buf)
            i += 1
        if start is not None and not self.stop_ev.is_set():
            self.stop_ev.wait(1 / self.fps)


# ================================================================= app
class ClipperApp:
    PAD = 18
    TRACK_Y = 12
    TRACK_H = 52
    WAVE_H = 30
    HANDLE_W = 11
    MIN_SPAN = 0.25     # deepest zoom: seconds across the whole timeline
    CLICK_PX = 4        # moving less than this is a click, not a drag
    SEQ_Y = 5
    SEQ_H = 46

    def __init__(self, root, initial=None):
        self.root = root
        self.ffmpeg = find_ffmpeg()
        self.cfg = load_settings()
        self.info = None
        self.start = self.end = self.playhead = 0.0
        self.vs, self.ve = 0.0, 1.0
        self.drag = None
        self.player = None
        self.export_proc = None
        self.export_cancel = False
        self.exporting = False
        self.uiq = queue.Queue()
        self.hw = []
        self.sources = {}       # path -> VideoInfo of every opened file
        self.clips = []         # [Clip], in output order
        self.undo_stack = []
        self.seq_playing = None  # index of the clip being played by "Play all"
        self.qs, self.qspan, self.qfit = 0.0, 1.0, True  # strip view
        self.sdrag = None
        self.batch = None
        self.music = None       # {path, song, duration} of the music track
        self.music_nth = 0      # which of the song's best parts
        self._strip_imgs = {}
        self._flash_job = None
        self.wave_ver = 0
        self._strip_key = self._strip = None
        self._wave_key = self._wave_cols = None
        self._img_refs = []
        self._preview_img = None
        self._preview_src = None
        self._rs_job = None

        self._build_style()
        self._build_ui()
        self._apply_cfg()
        self._bind_keys()
        self.frame_worker = FrameWorker(self)
        self.frame_worker.start()
        self._poll()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        if not self.ffmpeg:
            messagebox.showerror(APP_NAME, "ffmpeg was not found.\n\nRun Clipper.bat (it installs "
                                 "imageio-ffmpeg), or put ffmpeg.exe next to clipper.pyw.")
        else:
            threading.Thread(target=self._detect_hw, daemon=True).start()
        if self.autoupd_var.get() and self.cfg.get("update_checked") != time.strftime("%Y-%m-%d"):
            self.root.after(3000, lambda: self.check_updates(quiet=True))
        initial = [p for p in initial or [] if os.path.exists(p)]
        if len(initial) == 1:
            self.root.after(100, lambda: self.load(initial[0]))
        elif initial:
            self.root.after(100, lambda: self.add_files(initial))

    # Sound peaks, thumbnails and mutes belong to the open source file.
    @property
    def mutes(self):
        return self.info.mutes if self.info else []

    @mutes.setter
    def mutes(self, v):
        if self.info:
            self.info.mutes = v

    @property
    def peaks(self):
        return self.info.peaks if self.info else None

    @property
    def thumbs(self):
        return self.info.thumbs if self.info else None

    # ------------------------------------------------------------ style / UI
    def _build_style(self):
        s = ttk.Style(self.root)
        s.theme_use("clam")
        self.root.configure(bg=BG)
        s.configure(".", background=BG, foreground=FG, fieldbackground=PANEL2,
                    bordercolor=PANEL2, lightcolor=PANEL2, darkcolor=PANEL2,
                    troughcolor=PANEL, font=("Segoe UI", 10))
        s.configure("TFrame", background=BG)
        s.configure("Panel.TFrame", background=PANEL)
        s.configure("TLabel", background=BG, foreground=FG)
        s.configure("Panel.TLabel", background=PANEL, foreground=FG)
        s.configure("Muted.TLabel", background=PANEL, foreground=MUTED, font=("Segoe UI", 9))
        s.configure("Est.TLabel", background=PANEL, foreground=ACCENT, font=("Segoe UI", 9))
        s.configure("Time.TLabel", background=BG, foreground=FG, font=("Consolas", 12))
        s.configure("TButton", background=PANEL2, foreground=FG, padding=(9, 5), borderwidth=0, width=0)
        s.map("TButton", background=[("active", "#3b3e45"), ("disabled", PANEL)],
              foreground=[("disabled", "#666")])
        s.configure("Small.TButton", padding=(6, 3))
        s.configure("Accent.TButton", background=ACCENT, foreground="#111",
                    font=("Segoe UI Semibold", 10), padding=(12, 8))
        s.map("Accent.TButton", background=[("active", "#ffc933"), ("disabled", "#5a4a1a")])
        for st, bg in (("TCheckbutton", PANEL), ("Bar.TCheckbutton", BG)):
            s.configure(st, background=bg, foreground=FG)
            s.map(st, background=[("active", bg)], foreground=[("disabled", "#666")])
        s.configure("TCombobox", fieldbackground=PANEL2, background=PANEL2, foreground=FG,
                    arrowcolor=FG, selectbackground=PANEL2, selectforeground=FG)
        s.map("TCombobox", fieldbackground=[("readonly", PANEL2), ("disabled", PANEL)],
              foreground=[("disabled", "#666")])
        s.configure("TEntry", fieldbackground=PANEL2, foreground=FG, insertcolor=FG)
        s.configure("Horizontal.TProgressbar", background=ACCENT, troughcolor=PANEL2,
                    bordercolor=PANEL2, lightcolor=ACCENT, darkcolor=ACCENT)
        s.configure("TNotebook", background=PANEL, borderwidth=0, tabmargins=(8, 8, 8, 0))
        s.configure("TNotebook.Tab", background=PANEL2, foreground=MUTED, padding=(14, 6),
                    borderwidth=0)
        s.map("TNotebook.Tab", background=[("selected", PANEL)], foreground=[("selected", ACCENT)])
        s.configure("Treeview", background=PANEL2, fieldbackground=PANEL2, foreground=FG,
                    rowheight=24, borderwidth=0)
        s.configure("Treeview.Heading", background=PANEL, foreground=MUTED, borderwidth=0)
        s.map("Treeview", background=[("selected", ACCENT)], foreground=[("selected", "#111")])
        s.configure("Horizontal.TScale", background=PANEL, troughcolor=PANEL2)
        for sb in ("Horizontal.TScrollbar", "Vertical.TScrollbar"):
            s.configure(sb, background="#4a4d55", troughcolor=PANEL, arrowcolor=MUTED,
                        bordercolor=PANEL, lightcolor="#4a4d55", darkcolor="#4a4d55", gripcount=0)
            s.map(sb, background=[("active", "#5d6068"), ("disabled", PANEL2)])
        self.root.option_add("*TCombobox*Listbox.background", PANEL2)
        self.root.option_add("*TCombobox*Listbox.foreground", FG)
        self.root.option_add("*TCombobox*Listbox.selectBackground", ACCENT)
        self.root.option_add("*TCombobox*Listbox.selectForeground", "#111")

    def _combo(self, parent, var, values, label, editable=False):
        ttk.Label(parent, text=label, style="Muted.TLabel").pack(anchor="w", pady=(8, 2), padx=14)
        cb = ttk.Combobox(parent, textvariable=var, values=values, width=8,
                          state="normal" if editable else "readonly")
        cb.pack(fill="x", padx=14)
        return cb

    def _build_ui(self):
        r = self.root
        r.title(APP_NAME)
        h = min(900, max(660, r.winfo_screenheight() - 110))
        r.geometry(f"1280x{h}")
        r.minsize(1000, 660)

        low = ttk.Frame(r)  # packed first, so the timelines never get squeezed out
        low.pack(side="bottom", fill="x")
        body = ttk.Frame(r)
        body.pack(fill="both", expand=True, padx=10, pady=(10, 0))

        self.preview = tk.Frame(body, bg="#000", highlightthickness=0)
        self.preview.pack(side="left", fill="both", expand=True)
        self.preview_lbl = tk.Label(self.preview, bg="#000", fg=MUTED, font=("Segoe UI", 13),
                                    text="Open a video  (Ctrl+O)" +
                                         ("\nor drop a file here" if HAS_DND else ""))
        self.preview_lbl.place(relx=0.5, rely=0.5, anchor="center")
        self.preview.bind("<Configure>", lambda e: self._on_preview_resize())

        side = ttk.Frame(body, style="Panel.TFrame", width=330)
        side.pack(side="right", fill="y", padx=(10, 0))
        side.pack_propagate(False)
        ur = ttk.Frame(side, style="Panel.TFrame")
        ur.pack(side="bottom", fill="x", padx=14, pady=(2, 6))
        ttk.Label(ur, text=f"v{APP_VERSION}", style="Muted.TLabel").pack(side="left")
        self.upd_check = ttk.Button(ur, text="Check for updates", style="Small.TButton",
                                    command=self.check_updates)
        self.upd_check.pack(side="right")
        self.autoupd_var = tk.BooleanVar(value=bool(self.cfg.get("auto_update", True)))
        ttk.Checkbutton(ur, text="Daily", variable=self.autoupd_var).pack(side="right", padx=(0, 8))
        self.update_info = None
        self.nb = ttk.Notebook(side)
        self.nb.pack(fill="both", expand=True)

        # ---- Export tab (rows are shown/hidden to fit the chosen format)
        ex = ttk.Frame(self.nb, style="Panel.TFrame")
        self.nb.add(ex, text="Export")
        foot = ttk.Frame(ex, style="Panel.TFrame")  # the Export button always stays visible
        foot.pack(side="bottom", fill="x")
        # the options scroll when the window is too short to show them all
        self.opts_cv = cv = tk.Canvas(ex, bg=PANEL, highlightthickness=0, height=60)
        self.opts_sb = ttk.Scrollbar(ex, orient="vertical", command=cv.yview)
        cv.configure(yscrollcommand=self.opts_sb.set)
        cv.pack(side="left", fill="both", expand=True)
        self.opts = ttk.Frame(cv, style="Panel.TFrame")
        self.opts.columnconfigure((0, 1), weight=1, uniform="o")
        win = cv.create_window(0, 0, anchor="nw", window=self.opts)
        cv.bind("<Configure>", lambda e: (cv.itemconfigure(win, width=e.width), self._fit_opts()))
        self.opts.bind("<Configure>", lambda e: self._fit_opts())
        self.rows = {}

        def row(name):
            f = ttk.Frame(self.opts, style="Panel.TFrame")
            self.rows[name] = f
            return f
        self.scope_var = tk.StringVar(value=SCOPES[0])
        self.scope_cb = self._combo(row("scope"), self.scope_var, SCOPES, "What to export")
        self.fmt_var = tk.StringVar(value=FORMATS[0])
        self.fmt_cb = self._combo(row("fmt"), self.fmt_var, FORMATS, "Format")
        self.enc_var = tk.StringVar(value="Auto")
        self.enc_cb = self._combo(row("enc"), self.enc_var, ["Auto", "CPU (x264)"], "Encoder")
        self.q_var = tk.StringVar(value=QUALITIES[0])
        self.q_cb = self._combo(row("q"), self.q_var, QUALITIES, "Quality")
        self.target_var = tk.StringVar(value=TARGETS[0])
        self.target_cb = self._combo(row("target"), self.target_var, TARGETS,
                                     "Target size (MB)", editable=True)
        self.res_var = tk.StringVar(value=RESOLUTIONS[0])
        self.res_cb = self._combo(row("res"), self.res_var, RESOLUTIONS, "Resolution")
        self.fit_var = tk.StringVar(value=FITS[0])
        self._combo(row("fit"), self.fit_var, FITS, "Different shapes")
        self.cshape_var = tk.StringVar(value=list(COLLAGE_SHAPES)[0])
        self._combo(row("cshape"), self.cshape_var, list(COLLAGE_SHAPES), "Collage shape")
        self.csound_var = tk.StringVar(value=COLLAGE_SOUNDS[0])
        self.csound_cb = self._combo(row("csound"), self.csound_var, COLLAGE_SOUNDS, "Collage sound")
        self.gfps_var = tk.StringVar(value="15")
        self.gfps_cb = self._combo(row("gfps"), self.gfps_var, GIF_FPS, "GIF frame rate")
        self.ffmt_var = tk.StringVar(value=FRAME_FMTS[0])
        self.ffmt_cb = self._combo(row("ffmt"), self.ffmt_var, FRAME_FMTS, "Frame image type")
        self.mute_var = tk.BooleanVar(value=False)
        self.mute_cb = ttk.Checkbutton(row("mute"), text="Remove audio", variable=self.mute_var)
        self.mute_cb.pack(anchor="w", pady=(10, 0), padx=14)
        self.smart_var = tk.BooleanVar(value=True)
        self.smart_cb = ttk.Checkbutton(row("smart"), text="Exact cut (smart)", variable=self.smart_var)
        self.smart_cb.pack(anchor="w", pady=(10, 0), padx=14)
        self.note_lbl = ttk.Label(row("note"), text="", style="Muted.TLabel", wraplength=265, justify="left")
        self.note_lbl.pack(anchor="w", pady=(10, 0), padx=14)
        self.est_lbl = ttk.Label(foot, text="", style="Est.TLabel")
        self.est_lbl.pack(anchor="w", padx=14, pady=(0, 6))
        self.export_btn = ttk.Button(foot, text="Export…", style="Accent.TButton", command=self.export)
        self.export_btn.pack(fill="x", pady=(0, 8), padx=14)
        self.progress = ttk.Progressbar(foot, mode="determinate", maximum=1000)
        self.progress.pack(fill="x", padx=14)
        self.status_lbl = ttk.Label(foot, text="", style="Muted.TLabel", wraplength=265, justify="left")
        self.status_lbl.pack(anchor="w", pady=(6, 12), padx=14)

        # ---- Edit tab
        ed = ttk.Frame(self.nb, style="Panel.TFrame")
        self.nb.add(ed, text="Edit")
        self.aspect_var = tk.StringVar(value="Original")
        self._combo(ed, self.aspect_var, list(ASPECTS), "Crop to shape")
        ttk.Label(ed, text="Crop position", style="Muted.TLabel").pack(anchor="w", pady=(8, 2), padx=14)
        self.croppos_var = tk.DoubleVar(value=50.0)
        self.crop_scale = ttk.Scale(ed, from_=0, to=100, variable=self.croppos_var,
                                    command=lambda v: self._refresh_preview_overlay())
        self.crop_scale.pack(fill="x", padx=14)
        self.speed_var = tk.StringVar(value="1x")
        self._combo(ed, self.speed_var, SPEEDS, "Speed")
        self.fin_var = tk.StringVar(value="Off")
        self._combo(ed, self.fin_var, FADES, "Fade in")
        self.fout_var = tk.StringVar(value="Off")
        self._combo(ed, self.fout_var, FADES, "Fade out")
        ttk.Label(ed, text="Mute part of the audio", style="Muted.TLabel").pack(anchor="w", pady=(14, 2), padx=14)
        mrow = ttk.Frame(ed, style="Panel.TFrame")
        mrow.pack(fill="x", padx=14)
        ttk.Button(mrow, text="Mute selection  [M]", command=self.mute_selection).pack(side="left")
        ttk.Button(mrow, text="Clear", command=self.clear_mutes).pack(side="left", padx=(6, 0))
        self.mutes_lbl = ttk.Label(ed, text="Nothing muted. Set the handles over a part, then "
                                            "click Mute selection. It shows red on the waveform.",
                                   style="Muted.TLabel", wraplength=265, justify="left")
        self.mutes_lbl.pack(anchor="w", padx=14, pady=(6, 0))
        ttk.Label(ed, text="Edits apply to MP4, WebM, GIF, MP3 and Frames exports (not fast copy).",
                  style="Muted.TLabel", wraplength=265, justify="left").pack(anchor="w", padx=14, pady=(16, 0))

        # ---- Music tab
        mu = ttk.Frame(self.nb, style="Panel.TFrame")
        self.nb.add(mu, text="Music")
        self.music_lbl = ttk.Label(mu, text="", style="Panel.TLabel", wraplength=290, justify="left")
        self.music_lbl.pack(anchor="w", padx=14, pady=(12, 6))
        mr = ttk.Frame(mu, style="Panel.TFrame")
        mr.pack(fill="x", padx=14)
        ttk.Button(mr, text="Choose song…", command=self.choose_music).pack(side="left")
        ttk.Button(mr, text="Next part", command=self.next_music_part).pack(side="left", padx=6)
        ttk.Button(mr, text="Remove", command=self.remove_music).pack(side="left")
        two = ttk.Frame(mu, style="Panel.TFrame")
        two.pack(fill="x")
        two.columnconfigure((0, 1), weight=1, uniform="m")
        boxes = [ttk.Frame(two, style="Panel.TFrame") for _ in range(2)]
        for i, f in enumerate(boxes):
            f.grid(row=0, column=i, sticky="new")
        self.mstart_var = tk.StringVar(value=MUSIC_STARTS[0])
        self._combo(boxes[0], self.mstart_var, MUSIC_STARTS, "Start (or type 1:05)", editable=True)
        self.mkeep_var = tk.StringVar(value=self.cfg.get("music_keep") if self.cfg.get("music_keep")
                                      in BATCH_SOUNDS else list(BATCH_SOUNDS)[1])
        self._combo(boxes[1], self.mkeep_var, list(BATCH_SOUNDS), "The clips' own sound")
        self.mvol_lbl = ttk.Label(mu, text="", style="Muted.TLabel")
        self.mvol_lbl.pack(anchor="w", padx=14, pady=(8, 2))
        self.mvol_var = tk.DoubleVar(value=100.0)
        ttk.Scale(mu, from_=0, to=150, variable=self.mvol_var,
                  command=lambda v: self._music_changed()).pack(fill="x", padx=14)
        ttk.Label(mu, text="Plays over whatever you export: the selection, the joined clips or the "
                           "collage. A song that is too short repeats. No sound in GIFs.",
                  style="Muted.TLabel", wraplength=290, justify="left").pack(anchor="w", padx=14, pady=(8, 0))

        # ---- Clips tab
        cl = ttk.Frame(self.nb, style="Panel.TFrame")
        self.nb.add(cl, text="Clips (0)")
        self.clips_tab = cl
        crow = ttk.Frame(cl, style="Panel.TFrame")
        crow.pack(fill="x", padx=10, pady=(12, 6))
        ttk.Button(crow, text="+ Add selection [A]", command=self.add_clip).pack(side="left")
        ttk.Button(crow, text="+ Add videos…", command=self.add_files_dialog).pack(side="left", padx=(6, 0))
        self.tree = ttk.Treeview(cl, columns=("n", "v", "s", "e", "l"), show="headings", selectmode="browse")
        for col, txt, w in (("n", "#", 26), ("v", "Video", 76), ("s", "Start", 68), ("e", "End", 68),
                            ("l", "Length", 68)):
            self.tree.heading(col, text=txt)
            self.tree.column(col, width=w, minwidth=w if col == "n" else 50,
                             anchor="w" if col == "v" else "center", stretch=col == "v")
        self.tree.pack(fill="both", expand=True, padx=10)
        self.tree.bind("<<TreeviewSelect>>", lambda e: self._clip_selected())
        self.tree.bind("<ButtonRelease-1>", lambda e: self._on_clip_click(e))
        for key in ("Up", "Down"):
            self.tree.bind(f"<KeyRelease-{key}>", lambda e: self._on_clip_click(None))
        self.tree.bind("<Return>", lambda e: self._on_clip_click(None))
        crow2 = ttk.Frame(cl, style="Panel.TFrame")
        crow2.pack(fill="x", padx=10, pady=8)
        for txt, fn, w in (("▲", lambda: self.move_clip(-1), 3), ("▼", lambda: self.move_clip(1), 3),
                           ("Remove", self.remove_clip, 8), ("Clear all", self.clear_clips, 8),
                           ("Undo", self.undo, 6)):
            ttk.Button(crow2, text=txt, width=w, style="Small.TButton", command=fn).pack(side="left", padx=(0, 4))
        ttk.Label(cl, text="These are the clips in the \"Your video\" strip, in order. The Export tab "
                           "joins them, saves each one separately, or shows them all at once in a collage.", style="Muted.TLabel",
                  wraplength=270, justify="left").pack(anchor="w", padx=10, pady=(0, 12))

        # ---- transport
        bar = ttk.Frame(low)
        bar.pack(fill="x", padx=10, pady=(10, 4))
        ttk.Button(bar, text="Open…", command=self.open_dialog).pack(side="left")
        ttk.Button(bar, text="+ Add videos…", command=self.add_files_dialog).pack(side="left", padx=(6, 0))
        ttk.Button(bar, text="Frames → Video…", command=self.import_frames_dialog).pack(side="left", padx=(6, 0))
        ttk.Button(bar, text="Batch…", command=self.open_batch).pack(side="left", padx=(6, 0))
        self.play_btn = ttk.Button(bar, text="▶  Play", width=9, command=self.toggle_play)
        self.play_btn.pack(side="left", padx=(8, 0))
        self.loop_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(bar, text="Loop", variable=self.loop_var, style="Bar.TCheckbutton").pack(side="left", padx=(8, 0))
        self.sound_var = tk.BooleanVar(value=True)
        self.sound_chk = ttk.Checkbutton(bar, text="Sound", variable=self.sound_var, style="Bar.TCheckbutton")
        self.sound_chk.pack(side="left", padx=(4, 0))
        if not HAS_SD:
            self.sound_var.set(False)
            self.sound_chk.configure(state="disabled")
        ttk.Button(bar, text="Set start [I]", command=self.set_start_here).pack(side="left", padx=(12, 0))
        ttk.Button(bar, text="Set end [O]", command=self.set_end_here).pack(side="left", padx=(6, 0))
        ttk.Button(bar, text="Reset", command=self.reset_selection).pack(side="left", padx=(6, 0))
        self.time_lbl = ttk.Label(bar, text="00:00.000 / 00:00.000", style="Time.TLabel")
        self.time_lbl.pack(side="right")

        # ---- source row: which file is on the timeline, and zoom
        sr = ttk.Frame(low)
        sr.pack(fill="x", padx=10, pady=(4, 0))
        ttk.Label(sr, text="Source").pack(side="left")
        self.src_cb = ttk.Combobox(sr, state="readonly", width=30, values=[])
        self.src_cb.pack(side="left", padx=(6, 10))
        self.src_cb.bind("<<ComboboxSelected>>", self._pick_source)
        self.file_lbl = ttk.Label(sr, text="", foreground=MUTED)
        self.file_lbl.pack(side="left")
        for txt, w, fn in (("Zoom to selection [Z]", None, self.zoom_selection), ("Fit", 4, self.zoom_fit),
                           ("+", 3, lambda: self.zoom(1 / 1.6))):
            b = ttk.Button(sr, text=txt, style="Small.TButton", command=fn)
            if w:
                b.configure(width=w)
            b.pack(side="right", padx=(4, 0))
        self._zoom_sync = False
        self.zoom_scale = ttk.Scale(sr, from_=0, to=1, length=130, command=self._zoom_slider)
        self.zoom_scale.pack(side="right", padx=(4, 0))
        ttk.Button(sr, text="−", width=3, style="Small.TButton",
                   command=lambda: self.zoom(1.6)).pack(side="right")
        ttk.Label(sr, text="Zoom", foreground=MUTED).pack(side="right", padx=(0, 6))

        # ---- timeline
        self.tl_h = self.TRACK_Y + self.TRACK_H + 4 + self.WAVE_H + 8 + 22
        self.tl = tk.Canvas(low, height=self.tl_h, bg=PANEL, highlightthickness=0, cursor="hand2")
        self.tl.pack(fill="x", padx=10, pady=(4, 0))
        self.tl.bind("<Configure>", lambda e: self.redraw())
        self.tl.bind("<ButtonPress-1>", self._tl_press)
        self.tl.bind("<B1-Motion>", self._tl_drag)
        self.tl.bind("<ButtonRelease-1>", self._tl_release)
        for b in (2, 3):  # middle or right button always moves the timeline
            self.tl.bind(f"<ButtonPress-{b}>", lambda e: self._tl_press(e, "pan"))
            self.tl.bind(f"<B{b}-Motion>", self._tl_drag)
            self.tl.bind(f"<ButtonRelease-{b}>", self._tl_release)
        self.tl.bind("<Motion>", self._tl_hover)
        self.tl.bind("<MouseWheel>", self._tl_wheel)
        self.tl.bind("<Button-4>", lambda e: self._tl_wheel(e, 120))
        self.tl.bind("<Button-5>", lambda e: self._tl_wheel(e, -120))
        self.hbar = ttk.Scrollbar(low, orient="horizontal", command=self._hscroll)
        self.hbar.pack(fill="x", padx=10)

        io = ttk.Frame(low)
        io.pack(fill="x", padx=10, pady=(6, 0))
        ttk.Label(io, text="Start").pack(side="left")
        self.start_var = tk.StringVar(value="00:00.000")
        e1 = ttk.Entry(io, textvariable=self.start_var, width=12, font=("Consolas", 11))
        e1.pack(side="left", padx=(6, 16))
        ttk.Label(io, text="End").pack(side="left")
        self.end_var = tk.StringVar(value="00:00.000")
        e2 = ttk.Entry(io, textvariable=self.end_var, width=12, font=("Consolas", 11))
        e2.pack(side="left", padx=(6, 16))
        for e in (e1, e2):
            e.bind("<Return>", lambda ev: (self._apply_entries(), self.root.focus_set()))
            e.bind("<FocusOut>", lambda ev: self._apply_entries())
        self.len_lbl = ttk.Label(io, text="Selection: 00:00.000", foreground=ACCENT)
        self.len_lbl.pack(side="left")
        ttk.Button(io, text="Add selection as clip [A]", command=self.add_clip).pack(side="right")
        self.upd_btn = ttk.Button(io, text="Update clip [U]", command=self.update_clip, state="disabled")
        self.upd_btn.pack(side="right", padx=(0, 6))

        # ---- "Your video": the clips in output order
        qr = ttk.Frame(low)
        qr.pack(fill="x", padx=10, pady=(8, 3))
        ttk.Label(qr, text="Your video", font=("Segoe UI Semibold", 10)).pack(side="left")
        self.playall_btn = ttk.Button(qr, text="▶  Play all", width=14, style="Small.TButton",
                                      command=self.toggle_play_all)
        self.playall_btn.pack(side="left", padx=(10, 10))
        self.seq_lbl = ttk.Label(qr, text="", foreground=MUTED)
        self.seq_lbl.pack(side="left")
        for txt, w, fn in (("Fit", 4, self.seq_fit), ("+", 3, lambda: self.seq_zoom(1 / 1.6)),
                           ("−", 3, lambda: self.seq_zoom(1.6)), ("Undo", 6, self.undo),
                           ("Remove", 8, self.remove_clip)):
            ttk.Button(qr, text=txt, width=w, style="Small.TButton", command=fn).pack(side="right", padx=(4, 0))
        self.sq = tk.Canvas(low, height=self.SEQ_Y * 2 + self.SEQ_H, bg=PANEL, highlightthickness=0)
        self.sq.pack(fill="x", padx=10, pady=(0, 10))
        self.sq.bind("<Configure>", lambda e: self.redraw_seq())
        self.sq.bind("<ButtonPress-1>", self._sq_press)
        self.sq.bind("<B1-Motion>", self._sq_drag)
        self.sq.bind("<ButtonRelease-1>", self._sq_release)
        for b in (2, 3):
            self.sq.bind(f"<ButtonPress-{b}>", lambda e: self._sq_press(e, pan=True))
            self.sq.bind(f"<B{b}-Motion>", self._sq_drag)
            self.sq.bind(f"<ButtonRelease-{b}>", self._sq_release)
        self.sq.bind("<Motion>", self._sq_hover)
        self.sq.bind("<MouseWheel>", self._sq_wheel)
        self.sq.bind("<Button-4>", lambda e: self._sq_wheel(e, 120))
        self.sq.bind("<Button-5>", lambda e: self._sq_wheel(e, -120))

        if HAS_DND:
            r.drop_target_register(DND_FILES)
            r.dnd_bind("<<Drop>>", self._on_drop)

        for v in (self.scope_var, self.fmt_var, self.enc_var, self.q_var, self.target_var,
                  self.res_var, self.fit_var, self.cshape_var, self.csound_var, self.gfps_var, self.ffmt_var, self.mute_var, self.smart_var, self.speed_var,
                  self.fin_var, self.fout_var, self.mstart_var, self.mkeep_var):
            v.trace_add("write", lambda *a: self._options_changed())
        self.aspect_var.trace_add("write", lambda *a: (self._options_changed(),
                                                       self._refresh_preview_overlay()))

    def _fit_opts(self):
        need, have = self.opts.winfo_reqheight(), self.opts_cv.winfo_height()
        self.opts_cv.configure(scrollregion=(0, 0, 1, max(need, have)))
        if need > have + 1 and not self.opts_sb.winfo_manager():
            self.opts_sb.pack(side="right", fill="y", before=self.opts_cv)
        elif need <= have and self.opts_sb.winfo_manager():
            self.opts_sb.pack_forget()

    def _opts_wheel(self, e, delta):
        w = str(e.widget)
        if w.startswith(str(self.opts_cv)) and "combobox" not in w and self.opts_sb.winfo_manager():
            self.opts_cv.yview_scroll(-1 if delta > 0 else 1, "units")

    def _apply_cfg(self):
        c = self.cfg
        pairs = ((self.fmt_var, "fmt", FORMATS), (self.q_var, "quality", QUALITIES),
                 (self.res_var, "res", RESOLUTIONS), (self.gfps_var, "gif_fps", GIF_FPS),
                 (self.ffmt_var, "frame_fmt", FRAME_FMTS), (self.fit_var, "fit", FITS),
                 (self.cshape_var, "collage_shape", COLLAGE_SHAPES))
        for var, key, allowed in pairs:
            if c.get(key) in allowed:
                var.set(c[key])
        if c.get("target"):
            self.target_var.set(c["target"])
        if c.get("encoder"):
            self.enc_var.set(c["encoder"])
        for var, key in ((self.mute_var, "mute"), (self.smart_var, "smart"),
                         (self.loop_var, "loop"), (self.sound_var, "sound")):
            if key in c:
                var.set(bool(c[key]) and (key != "sound" or HAS_SD))
        if c.get("geometry"):
            try:
                self.root.geometry(c["geometry"])
            except tk.TclError:
                pass
        self._options_changed()

    def _save_cfg(self):
        self.cfg.update(fmt=self.fmt_var.get(), quality=self.q_var.get(), res=self.res_var.get(),
                        gif_fps=self.gfps_var.get(), frame_fmt=self.ffmt_var.get(),
                        target=self.target_var.get(), fit=self.fit_var.get(),
                        collage_shape=self.cshape_var.get(), music_keep=self.mkeep_var.get(),
                        encoder=self.enc_var.get(), mute=self.mute_var.get(),
                        smart=self.smart_var.get(), loop=self.loop_var.get(),
                        sound=self.sound_var.get(), auto_update=self.autoupd_var.get())
        try:
            if self.root.state() == "normal":
                self.cfg["geometry"] = self.root.geometry()
        except tk.TclError:
            pass
        save_settings(self.cfg)

    def open_batch(self):
        if not self.ffmpeg or not HAS_NP:
            messagebox.showerror(APP_NAME, "Batch mode needs ffmpeg and numpy. Run Clipper.bat to install them.")
            return
        self.stop_play()
        if self.batch is None:
            self.batch = BatchWindow(self)
        self.batch.show()

    # ------------------------------------------------------------ updates
    def check_updates(self, quiet=False):
        """Ask GitHub for a newer version. Quiet: only change the button if there is one."""
        if self.update_info and not quiet:
            self._offer_update()
            return
        if not quiet:
            self.upd_check.configure(text="Checking…", state="disabled")

        def work():
            try:
                info, err = find_update(), None
            except Exception as ex:
                info, err = None, ex
            self.ui(lambda: self._update_checked(info, err, quiet))
        threading.Thread(target=work, daemon=True).start()

    def _update_checked(self, info, err, quiet):
        self.upd_check.configure(text="Check for updates", state="normal")
        if not err:
            self.cfg["update_checked"] = time.strftime("%Y-%m-%d")
        if info:
            self.update_info = info
            self.upd_check.configure(text=f"Update to {info['version']}", style="Accent.TButton")
        if quiet:
            return
        if info:
            self._offer_update()
        elif err:
            messagebox.showerror(APP_NAME, f"Couldn't check for updates:\n\n{err}")
        else:
            messagebox.showinfo(APP_NAME, f"You have the newest version ({APP_VERSION}).")

    def _offer_update(self):
        info, here = self.update_info, os.path.dirname(os.path.abspath(sys.argv[0] or __file__))
        head = f"Clipper {info['version']} is available. You have {APP_VERSION}.\n\n{str(info.get('notes', ''))[:1500]}"
        if getattr(sys, "frozen", False):  # the .exe can't replace itself
            if messagebox.askyesno(APP_NAME, head + "\n\nOpen the download page?"):
                webbrowser.open(REPO_URL)
            return
        if os.path.exists(os.path.join(here, ".git")):
            messagebox.showinfo(APP_NAME, head + "\n\nThis copy is a git checkout. Update it with: git pull")
            return
        if self.exporting:
            messagebox.showinfo(APP_NAME, "Wait for the current export to finish first.")
            return
        busy = self.clips or (self.batch and self.batch.rows)
        if not messagebox.askyesno(APP_NAME, head + "\n\nInstall it and restart Clipper?" +
                                   ("\n\nThe clips you have in the app now will be cleared." if busy else "")):
            return
        self.upd_check.configure(text="Updating…", state="disabled")

        def work():
            try:
                install_update(here, download(UPDATE_ZIP_URL, 50_000_000))
                err = None
            except Exception as ex:
                err = ex
            self.ui(lambda: self._update_installed(here, err))
        threading.Thread(target=work, daemon=True).start()

    def _update_installed(self, here, err):
        self.upd_check.configure(text=f"Update to {self.update_info['version']}", state="normal")
        if err:
            messagebox.showerror(APP_NAME, "The update wasn't installed. This version still works.\n\n" + str(err))
            return
        if self.exporting:  # started while the download was running
            messagebox.showinfo(APP_NAME, "The update is installed. It starts the next time you open Clipper.")
            return
        subprocess.Popen([sys.executable, os.path.join(here, "clipper.pyw")], cwd=here, creationflags=NOWIN)
        self._on_close()

    def _on_close(self):
        self.stop_play()
        if self.export_proc:
            self.export_cancel = True
            try:
                self.export_proc.kill()
            except Exception:
                pass
        if self.batch:
            self.batch.stop_preview()
        self._save_cfg()
        self.root.destroy()

    def _bind_keys(self):
        r = self.root

        def k(fn):
            def h(e):
                if isinstance(e.widget, (tk.Entry, ttk.Entry, ttk.Combobox)):
                    return
                fn(e)
                return "break"
            return h

        r.bind("<space>", k(lambda e: self.toggle_play()))
        r.bind("<KeyPress-i>", k(lambda e: self.set_start_here()))
        r.bind("<KeyPress-o>", k(lambda e: self.set_end_here()))
        r.bind("<KeyPress-a>", k(lambda e: self.add_clip()))
        r.bind("<Shift-space>", k(lambda e: self.toggle_play_all()))
        r.bind("<KeyPress-u>", k(lambda e: self.update_clip()))
        r.bind("<KeyPress-z>", k(lambda e: self.zoom_selection()))
        r.bind("<Delete>", k(lambda e: self.remove_clip()))
        r.bind("<Control-z>", k(lambda e: self.undo()))
        r.bind("<KeyPress-m>", k(lambda e: self.mute_selection()))
        r.bind("<Left>", k(lambda e: self.step(-1, e)))
        r.bind("<Right>", k(lambda e: self.step(1, e)))
        r.bind("<Home>", k(lambda e: self.seek(self.start)))
        r.bind("<End>", k(lambda e: self.seek(self.end)))
        r.bind("<KeyPress-plus>", k(lambda e: self.zoom(1 / 1.6)))
        r.bind("<KeyPress-equal>", k(lambda e: self.zoom(1 / 1.6)))
        r.bind("<KeyPress-minus>", k(lambda e: self.zoom(1.6)))
        r.bind("<Control-Key-0>", lambda e: self.zoom_fit())
        for seq, d in (("<MouseWheel>", 0), ("<Button-4>", 120), ("<Button-5>", -120)):
            r.bind(seq, lambda e, d=d: self._opts_wheel(e, d or e.delta))
        r.bind("<Control-o>", lambda e: self.open_dialog())
        r.bind("<Control-e>", lambda e: self.export())

    # ------------------------------------------------------------ threading glue
    def ui(self, fn):
        self.uiq.put(fn)

    def _poll(self):
        try:
            while True:
                self.uiq.get_nowait()()
        except queue.Empty:
            pass
        p = self.player
        if p is not None:
            f = p.take()
            if f is not None and p.cmds:
                t, buf = f
                if buf is not None:
                    self._show_collage_frame(Image.frombytes("RGB", (p.w, p.h), buf))
                self.time_lbl.configure(text=f"{fmt_time(min(t, p.info.duration))} / {fmt_time(p.info.duration)}")
            elif f is not None:
                t, buf = f
                if buf is not None:
                    self._set_preview(Image.frombytes("RGB", (p.w, p.h), buf))
                self.playhead = min(t, self.end)
                if self.playhead > self.ve or self.playhead < self.vs:
                    span = self.ve - self.vs
                    self._set_view(self.playhead - span * 0.1, span)
                self.redraw()
                self._draw_seq_playhead()
                self._update_labels(entries=False)
            if p.done:
                self.player = None
                if p.cmds:
                    self.playall_btn.configure(text=self._play_all_text())
                    if self.loop_var.get() and self._is_collage():
                        self._play_collage()
                    self.root.after(12, self._poll)
                    return
                if self.seq_playing is not None:
                    self._play_next_clip()
                    self.root.after(12, self._poll)
                    return
                self.play_btn.configure(text="▶  Play")
                if self.loop_var.get() and not p.user_stopped:
                    self.playhead = self.start
                    self.toggle_play()
        self.root.after(12, self._poll)

    def _detect_hw(self):
        found = detect_hw_encoders(self.ffmpeg)

        def done():
            self.hw = found
            self.enc_cb.configure(values=["Auto", "CPU (x264)"] + [l for l, _ in found])
            if self.enc_var.get() not in self.enc_cb.cget("values"):
                self.enc_var.set("Auto")
            self._options_changed()
        self.ui(done)

    # ------------------------------------------------------------ loading
    def open_dialog(self):
        path = filedialog.askopenfilename(
            title="Open video", initialdir=self.cfg.get("open_dir") or None,
            filetypes=[("Video and audio files", VIDEO_EXTS), ("Zipped frames", "*.zip"),
                       ("All files", "*.*")])
        if path:
            self.load(path)

    def add_files_dialog(self):
        paths = filedialog.askopenfilenames(
            title="Add videos to your video", initialdir=self.cfg.get("open_dir") or None,
            filetypes=[("Video and audio files", VIDEO_EXTS), ("All files", "*.*")])
        if paths:
            self.add_files(list(paths))

    def _on_drop(self, event):
        """Dropped videos always join the current project, wherever they land."""
        files = list(self.root.tk.splitlist(event.data))
        songs = [f for f in files if f.lower().endswith(SONG_EXTS)]
        if songs and (len(songs) < len(files) or (self.info and self.info.has_video) or
                      any(c.info.has_video for c in self.clips)):
            # a song dropped onto videos is their music
            files = [f for f in files if f not in songs]
            if files:
                self._drop_videos(files)
            self.set_music(songs[0])
            if len(songs) > 1:
                self.flash("Used the first song as music. For many songs, try Batch…")
            return
        self._drop_videos(files)

    def _drop_videos(self, files):
        if len(files) == 1 and not self.info:
            # first video: open it for trimming; it becomes clip 1 when more are added
            self.load(files[0])
        elif files:
            self.add_files(files)

    def add_files(self, paths):
        """Add whole files to the end of the strip, one clip each."""
        if not self.ffmpeg:
            messagebox.showerror(APP_NAME, "ffmpeg is not available.")
            return
        if len(paths) == 1 and (os.path.isdir(paths[0]) or paths[0].lower().endswith(".zip")):
            self.import_frames(paths[0])
            return
        infos, bad = [], []
        for p in paths:
            try:
                infos.append(self._source(p))
            except Exception:
                bad.append(os.path.basename(p))
        if infos:
            self.stop_play()
            self._push_undo()
            note = ""
            if not self.clips and self.info and not self.info.used:
                # a video is already open: it's the thing being added to
                self.clips.append(Clip(self.info, self.start, self.end))
                note = "The selection you had open is clip 1."
            first = len(self.clips)
            self.clips += [Clip(i, 0.0, i.duration) for i in infos]
            for c in self.clips:
                c.info.used = True  # so a clip that was removed isn't brought back later
            self._refresh_clips(select=first)
            self._load_clip(first)
            self.flash(f"Added {len(infos)} video{'s' if len(infos) > 1 else ''}. {note}")
            self.cfg["open_dir"] = os.path.dirname(paths[0])
        if bad:
            messagebox.showerror(APP_NAME, "Could not read:\n\n" + "\n".join(bad))

    def _source(self, path):
        """VideoInfo for a file, reusing the one already open if the file hasn't changed."""
        path = os.path.normpath(path)
        old = self.sources.get(path)
        stamp = os.path.getmtime(path)
        if old and (old.stamp == stamp or any(c.info is old for c in self.clips)):
            return old
        info = probe(self.ffmpeg, path)
        info.stamp, info.used = stamp, False
        info.mutes, info.peaks, info.wave_asked = [], None, False
        info.view = (0.0, info.duration, 0.0, 0.0, info.duration)  # start, end, playhead, vs, ve
        info.thumbs = None
        if info.has_video:
            info.thumbs = ThumbCache(self, info, self.TRACK_H)
            info.thumbs.start()
        self.sources[path] = info
        return info

    def _activate(self, info):
        """Show a source on the timeline, with its own selection and zoom."""
        if info is self.info:
            return
        if self.info:
            self.info.view = (self.start, self.end, self.playhead, self.vs, self.ve)
            if self.info.thumbs:
                self.info.thumbs.request([])
        self.info = info
        self.start, self.end, self.playhead, self.vs, self.ve = info.view
        self.wave_ver += 1
        self._strip_key = self._wave_key = None
        self._preview_src = None
        name = os.path.basename(info.path)
        self.root.title(f"{name} — {APP_NAME}")
        self.file_lbl.configure(text=f"{info.width}×{info.height}  ·  {info.fps:g} fps  ·  {info.codec}"
                                if info.has_video else "audio only")
        files = list(self.sources.values())
        self.src_cb.configure(values=[os.path.basename(i.path) for i in files])
        self.src_cb.current(files.index(info))
        if not info.has_video:
            self.preview_lbl.configure(image="", text=f"♪  {name}")
        self._refresh_mutes()
        if info.has_audio and HAS_NP and not info.wave_asked:
            info.wave_asked = True
            threading.Thread(target=self._load_wave, args=(info,), daemon=True).start()

    def _pick_source(self, _e):
        info = list(self.sources.values())[self.src_cb.current()]
        self.src_cb.selection_clear()
        self.root.focus_set()
        if info is self.info:
            return
        self.stop_play()
        self.tree.selection_set(())
        self._activate(info)
        self.seek(self.playhead)
        self._options_changed()

    def load(self, path):
        if not self.ffmpeg:
            messagebox.showerror(APP_NAME, "ffmpeg is not available.")
            return
        if os.path.isdir(path) or path.lower().endswith(".zip"):
            self.import_frames(path)
            return
        self.stop_play()
        try:
            info = self._source(path)
        except Exception as ex:
            messagebox.showerror(APP_NAME, str(ex))
            return
        self.cfg["open_dir"] = os.path.dirname(path)
        self.tree.selection_set(())
        self._activate(info)
        self.start, self.end = 0.0, info.duration
        self.vs, self.ve = 0.0, info.duration
        self.status_lbl.configure(text="")
        self.progress["value"] = 0
        self._options_changed()
        self.seek(0.0)

    def _load_wave(self, info):
        try:
            pk = compute_peaks(self.ffmpeg, info.path)
        except Exception:
            pk = None

        def done():
            info.peaks = pk
            self.wave_ver += 1
            self.redraw()
        self.ui(done)

    def flash(self, text):
        """Short message next to "Your video"."""
        self.seq_lbl.configure(text=text, foreground=ACCENT)
        if self._flash_job:
            self.root.after_cancel(self._flash_job)
        self._flash_job = self.root.after(5000, self._seq_summary)

    # ------------------------------------------------------------ preview
    def _preview_size(self):
        pw = max(160, self.preview.winfo_width())
        ph = max(90, self.preview.winfo_height())
        if not self.info:
            return pw, ph
        a = self.info.aspect
        if pw / ph > a:
            w, h = ph * a, ph
        else:
            w, h = pw, pw / a
        return even(w), even(h)

    def _on_preview_resize(self):
        if self._preview_src is not None:
            self._set_preview(self._preview_src)
        if self.info and not self.player:
            if self._rs_job:
                self.root.after_cancel(self._rs_job)
            self._rs_job = self.root.after(150, self.request_frame)

    def request_frame(self):
        if self.info and self.info.has_video:
            w, h = self._preview_size()
            self.frame_worker.request(self.info, self.playhead, w, h)

    def show_frame(self, img, path):
        if self.info and self.info.path == path and not self.player:
            self._set_preview(img)

    def _refresh_preview_overlay(self):
        if self._preview_src is not None:
            self._set_preview(self._preview_src)
        self._options_changed()

    def _show_collage_frame(self, img):
        self._preview_src = None
        k = min(self.preview.winfo_width() / img.width, self.preview.winfo_height() / img.height)
        if k > 1.02 or k < 1:
            img = img.resize((even(img.width * k), even(img.height * k)), Image.BILINEAR)
        self._preview_img = ImageTk.PhotoImage(img)
        self.preview_lbl.configure(image=self._preview_img, text="")

    def _set_preview(self, img):
        self._preview_src = img
        w, h = self._preview_size()
        if img.size != (w, h):
            img = img.resize((w, h), Image.BILINEAR)
        c = crop_box(self.info, self._settings()) if self.info else None
        if c:
            sx, sy = w / self.info.width, h / self.info.height
            box = (int(c[2] * sx), int(c[3] * sy), int((c[2] + c[0]) * sx), int((c[3] + c[1]) * sy))
            dark = ImageEnhance.Brightness(img).enhance(0.3)
            dark.paste(img.crop(box), box[:2])
            ImageDraw.Draw(dark).rectangle(box, outline=ACCENT, width=2)
            img = dark
        self._preview_img = ImageTk.PhotoImage(img)
        self.preview_lbl.configure(image=self._preview_img, text="")

    # ------------------------------------------------------------ playback / navigation
    def toggle_play(self, seq=None):
        if self.player:
            self.stop_play()
            return
        if not self.info:
            return
        self.seq_playing = None
        t0 = self.playhead
        if t0 < self.start or t0 >= self.end - 0.05:
            t0 = self.start
        w, h = self._preview_size()
        scale = min(1.0, 960 / w)
        w, h = even(w * scale), even(h * scale)
        self.player = Player(self.ffmpeg, self.info, t0, self.end, w, h, self.sound_var.get(),
                             audio_cmd=self._music_preview(self.info, t0, self.end, seq))
        self.player.start()
        self.play_btn.configure(text="❚❚  Pause")

    def stop_play(self):
        if self.player:
            self.player.stop()
            self.player = None
        self.seq_playing = None
        self.play_btn.configure(text="▶  Play")
        self.playall_btn.configure(text=self._play_all_text())

    def _play_all_text(self):
        return "▶  Play collage" if self._is_collage() else "▶  Play all"

    def _play_collage(self):
        """Live preview of the first few minutes of the collage."""
        info = compose(self.clips, self._settings())[0]
        pw, ph = max(160, self.preview.winfo_width()), max(90, self.preview.winfo_height())
        k = min(pw / info.width, ph / info.height, 960 / max(info.width, info.height))
        w, h = even(info.width * k), even(info.height * k)
        dur = min(info.duration, 300.0)
        fps = max(5.0, min(info.fps, Player.COLLAGE_FPS))
        cmds = collage_preview_cmds(self.ffmpeg, info, w, h, fps, dur,
                                    self._music_settings())
        self.player = Player(self.ffmpeg, info, 0.0, dur, w, h, self.sound_var.get(), cmds)
        self.player.start()
        self.playall_btn.configure(text="❚❚  Stop")

    def toggle_play_all(self):
        """Play the strip from its playhead, clip after clip (or the whole collage)."""
        if self.seq_playing is not None or (self.player and self.player.cmds):
            self.stop_play()
            return
        self.stop_play()
        if not self.clips:
            return
        if self._is_collage():
            self._play_collage()
            return
        i, t = self._sel_clip(), self.playhead
        if i is None or self.info is not self.clips[i].info:
            i, t = 0, self.clips[0].start
        elif not self.clips[i].start <= t < self.clips[i].end - 0.05:
            i, t = ((i + 1) % len(self.clips) if t >= self.clips[i].end - 0.05 else i), None
        self._play_clip(i, t)

    def _play_clip(self, i, t=None):
        self._load_clip(i, t, frame=False)
        self.toggle_play(seq=i)
        self.seq_playing = i
        self.play_btn.configure(text="▶  Play")
        self.playall_btn.configure(text="❚❚  Pause")

    def _play_next_clip(self):
        i = self.seq_playing + 1
        if i >= len(self.clips):
            if not self.loop_var.get():
                self.stop_play()
                return
            i = 0
        self._play_clip(i)

    def seek(self, t, update_frame=True):
        if not self.info:
            return
        self.stop_play()
        self.playhead = min(max(0.0, t), self.info.duration)
        if not (self.vs <= self.playhead <= self.ve):
            span = self.ve - self.vs
            self._set_view(self.playhead - span / 2, span)
        self.redraw()
        self._draw_seq_playhead()
        self._update_labels()
        if update_frame:
            self.request_frame()

    def step(self, direction, event):
        if not self.info:
            return
        d = 1.0 if (event.state & 0x0001) else 1.0 / (self.info.fps or 30)
        self.seek(self.playhead + direction * d)

    def min_gap(self):
        return min(0.1, self.info.duration / 2) if self.info else 0.1

    def set_start_here(self):
        if not self.info:
            return
        self.start = max(0.0, min(self.playhead, self.end - self.min_gap()))
        self.redraw()
        self._update_labels()

    def set_end_here(self):
        if not self.info:
            return
        self.end = min(self.info.duration, max(self.playhead, self.start + self.min_gap()))
        self.redraw()
        self._update_labels()

    def reset_selection(self):
        if not self.info:
            return
        self.start, self.end = 0.0, self.info.duration
        self.redraw()
        self._update_labels()

    def _apply_entries(self):
        if not self.info:
            return
        try:
            s = parse_time(self.start_var.get())
            e = parse_time(self.end_var.get())
        except ValueError:
            self._update_labels()
            return
        d = self.info.duration
        s, e = min(max(0.0, s), d), min(max(0.0, e), d)
        if e - s < self.min_gap():
            self._update_labels()
            return
        if abs(s - self.start) < 1e-6 and abs(e - self.end) < 1e-6:
            return
        changed_start = abs(s - self.start) > 1e-6
        self.start, self.end = s, e
        self.seek(s if changed_start else e)

    def _update_labels(self, entries=True):
        d = self.info.duration if self.info else 0
        self.time_lbl.configure(text=f"{fmt_time(self.playhead)} / {fmt_time(d)}")
        if entries:
            self.start_var.set(fmt_time(self.start))
            self.end_var.set(fmt_time(self.end))
            self.len_lbl.configure(text=f"Selection: {fmt_time(self.end - self.start)}")
            self._refresh_estimate()
            self._sync_update_btn()

    # ------------------------------------------------------------ clips & mutes
    def _push_undo(self):
        self.undo_stack = self.undo_stack[-49:] + [list(self.clips)]

    def undo(self):
        """Undo the last change to the clip strip."""
        if not self.undo_stack or self.sdrag:
            return
        self.stop_play()
        self.clips = self.undo_stack.pop()
        self._refresh_clips()
        self.flash("Undone.")

    def add_clip(self):
        if not self.info:
            return
        self._push_undo()
        self.clips.append(Clip(self.info, self.start, self.end))
        self.info.used = True
        self._refresh_clips(select=len(self.clips) - 1)
        self.flash(f"Added clip {len(self.clips)}.")

    def update_clip(self):
        i = self._sel_clip()
        if i is not None and self.info:
            self._push_undo()
            self.clips[i] = Clip(self.info, self.start, self.end)
            self._refresh_clips(select=i)
            self.flash(f"Updated clip {i + 1}.")

    def _sync_update_btn(self):
        """"Update clip" lights up when the handles differ from the selected clip."""
        i = self._sel_clip()
        on = i is not None and i < len(self.clips) and self.clips[i] != Clip(self.info, self.start, self.end)
        self.upd_btn.configure(text=f"Update clip {i + 1} [U]" if on else "Update clip [U]",
                               style="Accent.TButton" if on else "TButton",
                               state="normal" if on else "disabled")

    def remove_clip(self):
        i = self._sel_clip()
        if i is not None:
            self.stop_play()
            self._push_undo()
            del self.clips[i]
            self._refresh_clips(select=min(i, len(self.clips) - 1) if self.clips else None)
            self._load_clip(self._sel_clip())
            self.flash(f"Removed clip {i + 1}. Ctrl+Z brings it back.")

    def clear_clips(self):
        if self.clips and messagebox.askyesno(APP_NAME, "Remove all clips from your video?"):
            self.stop_play()
            self._push_undo()
            self.clips = []
            self._refresh_clips()

    def move_clip(self, d):
        i = self._sel_clip()
        if i is None or not (0 <= i + d < len(self.clips)):
            return
        self.stop_play()
        self._push_undo()
        self.clips[i], self.clips[i + d] = self.clips[i + d], self.clips[i]
        self._refresh_clips(select=i + d)

    def _sel_clip(self):
        sel = self.tree.selection()
        return int(sel[0]) if sel else None

    def _refresh_clips(self, select=None):
        self.tree.delete(*self.tree.get_children())
        for i, c in enumerate(self.clips):
            self.tree.insert("", "end", iid=str(i), values=self._clip_row(i, c))
        if select is not None and 0 <= select < len(self.clips):
            self.tree.selection_set(str(select))
            self.tree.see(str(select))
        self.nb.tab(self.clips_tab, text=f"Clips ({len(self.clips)})")
        # with clips in the strip, "Export" should mean the strip
        if self.clips and self.scope_var.get() == SCOPES[0] and not getattr(self, "_had_clips", False):
            self.scope_var.set(SCOPES[2])
        elif not self.clips and self.scope_var.get() != SCOPES[0]:
            self.scope_var.set(SCOPES[0])
        self._had_clips = bool(self.clips)
        self._options_changed()
        self._seq_summary()
        self._sync_update_btn()
        self.redraw()
        self.redraw_seq()

    @staticmethod
    def _clip_row(i, c):
        return (i + 1, os.path.basename(c.info.path), fmt_time(c.start)[:-1], fmt_time(c.end)[:-1],
                fmt_time(c.end - c.start)[:-1])

    def _clip_selected(self):
        self._sync_update_btn()
        self.redraw()
        self.redraw_seq()

    def _on_clip_click(self, e):
        """Clicking a clip row loads it into the start/end handles."""
        if e is not None and self.tree.identify_region(e.x, e.y) != "cell":
            return
        self._load_clip(self._sel_clip())

    def _load_clip(self, i, t=None, frame=True):
        """Select clip i, open its source and put the handles on it."""
        if i is None or not 0 <= i < len(self.clips):
            return
        self.stop_play()
        c = self.clips[i]
        if self._sel_clip() != i:
            self.tree.selection_set(str(i))
            self.tree.see(str(i))
        self._activate(c.info)
        self.start, self.end = c.start, c.end
        if c.start < self.vs - 1e-6 or c.end > self.ve + 1e-6:
            span = max(self.ve - self.vs, (c.end - c.start) * 1.1)
            self._set_view((c.start + c.end - span) / 2, span)
        self.seek(c.start if t is None else t, update_frame=frame)

    def mute_selection(self):
        if not self.info or not self.info.has_audio:
            return
        rng = [(self.start, self.end)] + self.mutes
        rng.sort()
        merged = []
        for a, b in rng:
            if merged and a <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], b))
            else:
                merged.append((a, b))
        self.mutes = merged
        self._refresh_mutes()

    def clear_mutes(self):
        self.mutes = []
        self._refresh_mutes()

    def _refresh_mutes(self):
        if self.mutes:
            txt = "Muted: " + ", ".join(f"{fmt_time(a)}–{fmt_time(b)}" for a, b in self.mutes[:4])
            if len(self.mutes) > 4:
                txt += f" (+{len(self.mutes) - 4} more)"
        else:
            txt = ("Nothing muted. Set the handles over a part, then click Mute selection. "
                   "It shows red on the waveform.")
        self.mutes_lbl.configure(text=txt)
        self._refresh_estimate()
        self.wave_ver += 1
        self.redraw()

    # ------------------------------------------------------------ music track
    def choose_music(self):
        p = filedialog.askopenfilename(
            title="Choose a song", initialdir=self.cfg.get("song_dir") or None,
            filetypes=[("Songs", " ".join("*" + e for e in SONG_EXTS)),
                       ("Videos (use their sound)", VIDEO_EXTS), ("All files", "*.*")])
        if p:
            self.cfg["song_dir"] = os.path.dirname(p)
            self.set_music(p)

    def set_music(self, path):
        try:
            info = probe(self.ffmpeg, path)
            if not info.has_audio:
                raise RuntimeError("There is no sound in that file.")
        except Exception as ex:
            messagebox.showerror(APP_NAME, str(ex))
            return
        self.stop_play()
        music = self.music = dict(path=os.path.normpath(path), song=None, duration=info.duration,
                                  busy=HAS_NP)
        self.music_nth = 0
        self.nb.select(2)

        def work():
            try:
                song = analyze_song(self.ffmpeg, path)
            except Exception:
                song = None

            def done():
                music.update(song=song, busy=False)
                if song:
                    music["duration"] = song["duration"]
                self._music_changed()
            self.ui(done)
        if HAS_NP:
            threading.Thread(target=work, daemon=True).start()
        self._music_changed()
        self.flash(f"Music: {os.path.basename(path)}")

    def remove_music(self):
        self.stop_play()
        self.music = None
        self._music_changed()

    def next_music_part(self):
        if self.music and self.music["song"]:
            self.stop_play()
            self.mstart_var.set(MUSIC_STARTS[0])
            self.music_nth += 1
            self._music_changed()

    def _music_changed(self):
        self._options_changed()
        if not self._flash_job:
            self._seq_summary()

    def _music_settings(self):
        """The music track as the planners want it, or None."""
        if not self.music:
            return None
        where = self.mstart_var.get()
        if where not in MUSIC_STARTS:
            try:
                where = float(parse_time(where))
            except ValueError:
                where = MUSIC_STARTS[1]
        return dict(path=self.music["path"], song=self.music["song"], duration=self.music["duration"],
                    where=where, nth=self.music_nth, volume=self.mvol_var.get() / 100,
                    keep=BATCH_SOUNDS.get(self.mkeep_var.get(), 0.0))

    def _refresh_music(self, length):
        """Describe which part of the song plays over an export of this length."""
        self.mvol_lbl.configure(text=f"Song volume: {self.mvol_var.get():.0f}%")
        M = self._music_settings()
        if not M:
            self.music_lbl.configure(text="No music. Choose a song, or drop one on the window.")
            return
        text = "♪  " + os.path.basename(M["path"])
        if self.music["busy"]:
            text += "\nlistening for the best part…"
        elif length:
            start, drop = music_part(M, length)
            end = start + length
            text += f"\nfrom {fmt_time(start)[:-2]}" + (
                ", repeating" if end > M["duration"] + 0.05 else f" to {fmt_time(end)[:-2]}")
            if drop is not None:
                text += f", drop hits at {fmt_time(drop - start)[:-2]}"
        self.music_lbl.configure(text=text)

    def _music_preview(self, info, t0, t1, seq):
        """Sound command for playing [t0, t1] of info with the music, or None."""
        M = self._music_settings()
        if not M:
            return None
        if seq is not None:
            pos, total = self._seq_offsets()[seq] + t0 - self.clips[seq].start, self._seq_total()
        elif self.scope_var.get() == SCOPES[0] or not self.clips:
            pos, total = t0 - self.start, self.end - self.start
        else:
            return None  # just looking at a source; the music belongs to the strip
        dur, own = t1 - t0, info.has_audio and M["keep"] > 0 and not self.mute_var.get()
        args = ["-ss", f"{t0:.4f}", "-t", f"{dur:.4f}", "-i", info.path] if own else []
        margs, track = music_track(M, total, 1 if own else 0, pos, dur)
        return ([self.ffmpeg, "-v", "error"] + args + margs +
                ["-filter_complex", with_music("[0:a:0]" if own else None, M, track), "-map", "[mix]",
                 "-ac", "2", "-ar", str(Player.SR), "-f", "s16le", "-"])

    # ------------------------------------------------------------ settings / estimate
    def _settings(self):
        return dict(
            fmt=self.fmt_var.get(), quality=self.q_var.get(),
            target_mb=first_number(self.target_var.get(), 10.0) or 10.0,
            collage=self._is_collage(), collage_shape=self.cshape_var.get(),
            collage_sound=self.csound_var.get(),
            res=self.res_var.get(), fit=self.fit_var.get(), gif_fps=self.gfps_var.get(), frame_fmt=self.ffmt_var.get(),
            mute=self.mute_var.get(), music=self._music_settings(),
            smart=self.smart_var.get(), encoder=self.enc_var.get(),
            aspect=self.aspect_var.get(), crop_pos=float(self.croppos_var.get()),
            speed=first_number(self.speed_var.get(), 1.0) or 1.0,
            fade_in=first_number(self.fin_var.get(), 0.0) or 0.0,
            fade_out=first_number(self.fout_var.get(), 0.0) or 0.0,
            mutes={p: list(i.mutes) for p, i in self.sources.items()})

    def _export_groups(self):
        """The clips that go into each output file."""
        scope = self.scope_var.get()
        if scope == SCOPES[0] or not self.clips:
            return [[Clip(self.info, self.start, self.end)]] if self.info else []
        return [[c] for c in self.clips] if scope == SCOPES[1] else [list(self.clips)]

    def _is_collage(self):
        return self.scope_var.get() == SCOPES[3] and bool(self.clips)

    def _mixed(self):
        """True if one output file will join clips from different videos."""
        return not self._is_collage() and any(len({id(c.info) for c in g}) > 1 for g in self._export_groups())

    def _options_changed(self):
        f = self.fmt_var.get()
        is_copy, is_mp3, is_gif = f.startswith("Original"), f.startswith("MP3"), f == "GIF"
        is_frames = f.startswith("Frames")
        target = self.q_var.get() == "Target file size" and not is_frames

        if is_gif and getattr(self, "_last_fmt", None) not in (None, "GIF") and \
                self.res_var.get() in ("Original", "1080p", "720p"):
            self.res_var.set("480p")
        self._last_fmt = f
        mixed, collage = self._mixed(), self._is_collage()
        sounds = COLLAGE_SOUNDS + [f"Clip {i + 1}" for i in range(len(self.clips))]
        self.csound_cb.configure(values=sounds)
        if self.csound_var.get() not in sounds:
            self.csound_var.set(sounds[0])
        if self.seq_playing is None and not self.player:
            self.playall_btn.configure(text=self._play_all_text())
        if not self._flash_job:
            self._seq_summary()
        shapes = {round(c.info.aspect, 2) for g in self._export_groups() for c in g if c.info.has_video}
        show = {"scope": True, "fmt": True, "enc": f.startswith("MP4"),
                "q": not (is_copy or is_gif or is_frames),
                "target": target and not (is_copy or is_gif),
                "res": not (is_copy or is_mp3),
                "cshape": collage and not (is_copy or is_mp3), "csound": collage and not (is_copy or is_gif),
                "fit": (collage and not (is_copy or is_mp3)
                        and COLLAGE_SHAPES.get(self.cshape_var.get()) is not None) or (mixed and len(shapes) > 1 and not (is_copy or is_mp3)
                        and not ASPECTS.get(self.aspect_var.get())), "gfps": is_gif, "ffmt": is_frames,
                "mute": not (is_mp3 or is_gif), "smart": is_copy, "note": True}
        # two per line, except the long ones
        line = col = 0
        for name in ("scope", "cshape", "csound", "fmt", "enc", "q", "target", "res", "fit", "gfps", "ffmt", "mute", "smart",
                     "note"):
            fr = self.rows[name]
            fr.grid_forget()
            if not show[name]:
                continue
            wide = name in ("scope", "note") or (name == "fmt" and not show["enc"])
            if col and wide:
                line, col = line + 1, 0
            fr.grid(row=line, column=col, columnspan=2 if wide else 1, sticky="new")
            line, col = (line + 1, 0) if wide or col else (line, 1)
        notes = {
            "MP4 (H.264)": "Plays everywhere. Frame-accurate cut.",
            "WebM (VP9)": "Smaller files for the web. Slower to encode.",
            "GIF": "Silent looping animation. Keep it short and small.",
            "MP3 (audio only)": "Extracts just the audio.",
            "Original (fast copy)": ("Lossless and fast. " + (
                "Exact cut re-encodes only the few frames before the first and after the "
                "last keyframe, plus the audio (H.264 MP4/MOV files)."
                if self.smart_var.get() else "Cuts snap to the nearest keyframe, so the start may be "
                                             "off by a few seconds.")),
            "Frames (image sequence)": (
                "Every frame as a numbered picture in a new folder, plus audio.flac and a "
                "clipper_frames.json with the frame rate. Edit the pictures, then use "
                "Frames → Video to rebuild it."),
        }
        n = notes.get(f, "")
        if target and not (is_copy or is_gif):
            n += (" Aims just under the size; if it lands over, it re-encodes once "
                  "a little smaller automatically.")
        if collage and is_copy:
            n = "Fast copy can't make a collage. Pick MP4 (H.264) instead."
        elif collage and not is_mp3:
            info = compose(self.clips, self._settings())[0]
            if info.has_video:
                n = (f"{info.width}×{info.height}, {info.fps:g} fps. Lasts as long as the longest "
                     "video; shorter clips repeat.")
        elif mixed and is_copy:
            n = "Fast copy can't join clips from different videos. Pick MP4 (H.264) instead."
        elif mixed and not is_mp3:
            info = compose(self.clips, self._settings())[0]
            if info.has_video:
                n += f"\n\nClips from different videos are matched to clip 1's shape, {info.fps:g} fps."
        self.note_lbl.configure(text=n)
        self._refresh_estimate()

    def _refresh_estimate(self):
        if not self.info:
            self.est_lbl.configure(text="")
            self._refresh_music(0)
            return
        S = self._settings()
        clips = [c for g in self._export_groups() for c in g]
        sized = (S["quality"] == "Target file size" and S["fmt"] != "GIF"
                 and not S["fmt"].startswith(("Frames", "Original")))
        b, frames, secs = 0, 0, 0
        try:
            for g in self._export_groups():
                info, segs, S2 = compose(g, S)
                size = estimate_bytes(info, S2, segs, self.hw) or 0
                b = size if sized else b + size
                secs += sum(e - s for s, e in segs)
                frames += sum(e - s for s, e in segs) / S["speed"] * info.fps
        except Exception:
            b = None
        total = secs / (1 if S["fmt"].startswith("Original") else S["speed"])
        self._refresh_music(total / max(1, len(self._export_groups())))
        n = len(clips)
        what = f"{n} clips, " if n > 1 else ""
        if self._is_collage():
            what = f"Collage of {n}, "
        approx = "" if (S["fmt"].startswith("Original") or sized) else "≈ "
        each = " each (max)" if (self.scope_var.get() == SCOPES[1] and n > 1 and sized) else ""
        if S["fmt"].startswith("Frames") and any(c.info.has_video for c in clips):
            approx = f"{int(round(frames)):,} frames  ·  ≈ "
        self.est_lbl.configure(text=f"{what}{fmt_time(total)} long  ·  {approx}{fmt_size(b)}{each}")

    # ------------------------------------------------------------ timeline view
    def _set_view(self, vs, span):
        d = self.info.duration if self.info else 1
        span = min(max(span, min(d, self.MIN_SPAN)), d)
        vs = min(max(0.0, vs), d - span)
        self.vs, self.ve = vs, vs + span

    def zoom(self, factor, at=None):
        if not self.info:
            return
        span = self.ve - self.vs
        at = self.playhead if at is None else at
        rel = (at - self.vs) / span if span else 0.5
        rel = min(max(rel, 0.0), 1.0)
        new = span * factor
        self._set_view(at - rel * new, new)
        self.redraw()

    def zoom_fit(self):
        if self.info:
            self._set_view(0, self.info.duration)
            self.redraw()

    def zoom_selection(self):
        if self.info:
            span = (self.end - self.start) * 1.15
            self._set_view((self.start + self.end - span) / 2, span)
            self.redraw()

    def _zoom_slider(self, v):
        if self._zoom_sync or not self.info:
            return
        d = self.info.duration
        if d > self.MIN_SPAN:
            new = d * (self.MIN_SPAN / d) ** float(v)
            self.zoom(new / (self.ve - self.vs))

    def _tl_wheel(self, e, delta=None):
        if not self.info:
            return
        delta = delta if delta is not None else e.delta
        if e.state & 0x0001:  # Shift: scroll
            span = self.ve - self.vs
            self._set_view(self.vs - (span * 0.1 if delta > 0 else -span * 0.1), span)
            self.redraw()
        else:  # zoom around the mouse
            self.zoom(1 / 1.25 if delta > 0 else 1.25, at=self.x2t(e.x))

    def _hscroll(self, *args):
        if not self.info:
            return
        d, span = self.info.duration, self.ve - self.vs
        if args[0] == "moveto":
            self._set_view(float(args[1]) * d, span)
        elif args[0] == "scroll":
            n = int(args[1])
            self._set_view(self.vs + n * span * (0.1 if args[2] == "units" else 0.9), span)
        self.redraw()

    def _track(self):
        w = max(50, self.tl.winfo_width())
        return self.PAD, w - self.PAD

    def t2x(self, t):
        x0, x1 = self._track()
        return x0 + (t - self.vs) / max(1e-9, self.ve - self.vs) * (x1 - x0)

    def x2t(self, x):
        x0, x1 = self._track()
        t = self.vs + (x - x0) / max(1, x1 - x0) * (self.ve - self.vs)
        return min(max(0.0, t), self.info.duration if self.info else 1)

    # ------------------------------------------------------------ timeline drawing
    def thumbs_changed(self):
        self.redraw()
        self.redraw_seq()

    def _render_strip(self, tc, t0, t1, width, h):
        """(thumbnails side by side for [t0, t1], the cache keys they need)."""
        n = max(1, -(-width // tc.tw))
        span = t1 - t0
        level = 0
        while level < tc.MAX_LEVEL and tc.step(level) > span / n:
            level += 1
        want = []
        strip = Image.new("RGB", (width, h), (40, 42, 47))
        slot = width / n
        for i in range(n):
            t = t0 + (i + 0.5) * span / n
            want.append((level, int(t / tc.step(level))))
            th = tc.lookup(t, level)
            if th is None:
                continue
            x0 = int(round(i * slot))
            sw = int(round((i + 1) * slot)) - x0
            if sw <= 0:
                continue
            tw, thh = th.size
            sc = max(sw / tw, h / thh)
            img = th.resize((max(1, int(tw * sc + 0.5)), max(1, int(thh * sc + 0.5))), Image.BILINEAR)
            cx, cy = (img.width - sw) // 2, (img.height - h) // 2
            strip.paste(img.crop((cx, cy, cx + sw, cy + h)), (x0, 0))
        return strip, list(dict.fromkeys(want))

    def _strip_image(self, width):
        tc = self.thumbs
        key = (width, self.vs, self.ve, tc.version)
        if key != self._strip_key:
            strip, want = self._render_strip(tc, self.vs, self.ve, width, self.TRACK_H)
            tc.request(want)
            dark = ImageEnhance.Brightness(strip).enhance(0.32)
            self._strip = (strip, ImageTk.PhotoImage(dark))
            self._strip_key = key
        return self._strip

    def _wave_image(self, width):
        H = self.WAVE_H
        key = (width, self.vs, self.ve, self.wave_ver)
        if key != self._wave_key:
            pk = self.peaks
            idx = np.linspace(self.vs * 100, self.ve * 100, width + 1).astype(np.int64)
            idx = np.clip(idx[:-1], 0, len(pk) - 1)
            self._wave_cols = np.maximum.reduceat(pk, idx)
            tcols = self.vs + (np.arange(width) + 0.5) / width * (self.ve - self.vs)
            muted = np.zeros(width, dtype=bool)
            for a, b in self.mutes:
                muted |= (tcols >= a) & (tcols <= b)
            self._wave_t, self._wave_muted = tcols, muted
            self._wave_key = key
        cols, tcols, muted = self._wave_cols, self._wave_t, self._wave_muted
        insel = (tcols >= self.start) & (tcols <= self.end)
        colors = np.empty((width, 3), dtype=np.uint8)
        colors[:] = (62, 84, 100)
        colors[insel] = (105, 195, 255)
        colors[muted] = (120, 50, 45)
        colors[muted & insel] = (235, 80, 65)
        hh = np.maximum(cols * (H / 2 - 1), 0.6)
        yy = np.arange(H)[:, None] + 0.5 - H / 2
        mask = np.abs(yy) <= hh[None, :]
        arr = np.where(mask[..., None], colors[None, :, :], np.array((31, 32, 36), np.uint8))
        return ImageTk.PhotoImage(Image.fromarray(arr.astype(np.uint8), "RGB"))

    def redraw(self):
        c = self.tl
        c.delete("all")
        self._img_refs = []
        x0, x1 = self._track()
        y0, y1 = self.TRACK_Y, self.TRACK_Y + self.TRACK_H
        wy0 = y1 + 4
        wy1 = wy0 + self.WAVE_H
        if not self.info:
            c.create_rectangle(x0, y0, x1, wy1, fill=PANEL2, outline="")
            c.create_text((x0 + x1) / 2, (y0 + wy1) / 2, text="Timeline", fill=MUTED,
                          font=("Segoe UI", 10))
            self.hbar.set(0, 1)
            return
        d = self.info.duration
        self.hbar.set(self.vs / d, self.ve / d)
        self._zoom_sync = True
        self.zoom_scale.set(math.log((self.ve - self.vs) / d) / math.log(self.MIN_SPAN / d)
                            if d > self.MIN_SPAN else 0)
        self._zoom_sync = False
        tw = int(x1 - x0)
        xs, xe = self.t2x(self.start), self.t2x(self.end)
        cxs, cxe = max(x0, min(x1, xs)), max(x0, min(x1, xe))

        if tw > 2 and self.info.has_video and self.thumbs:
            bright, dark = self._strip_image(tw)
            c.create_image(x0, y0, anchor="nw", image=dark)
            a, b = int(cxs - x0), int(round(cxe - x0))
            if b > a:
                sel = ImageTk.PhotoImage(bright.crop((a, 0, b, self.TRACK_H)))
                self._img_refs.append(sel)
                c.create_image(x0 + a, y0, anchor="nw", image=sel)
        else:
            c.create_rectangle(x0, y0, x1, y1, fill="#1f2024", outline="")
            if cxe > cxs:
                c.create_rectangle(cxs, y0, cxe, y1, fill="#3a3d44", outline="")
            if not self.info.has_video:
                c.create_text((x0 + x1) / 2, (y0 + y1) / 2, text="♪ audio", fill=MUTED)

        # waveform band
        if self.peaks is not None and tw > 2:
            wi = self._wave_image(tw)
            self._img_refs.append(wi)
            c.create_image(x0, wy0, anchor="nw", image=wi)
        else:
            c.create_rectangle(x0, wy0, x1, wy1, fill="#1f2024", outline="")
            msg = ("no audio" if not self.info.has_audio else
                   "install numpy for a waveform" if not HAS_NP else "loading waveform…")
            c.create_text((x0 + x1) / 2, (wy0 + wy1) / 2, text=msg, fill="#5d6068",
                          font=("Segoe UI", 8))

        # clip markers
        my = wy1 + 3
        sel_i = self._sel_clip()
        for i, (src, s, e) in enumerate(self.clips):
            if src is not self.info or e < self.vs or s > self.ve:
                continue
            a, b = max(x0, self.t2x(s)), min(x1, self.t2x(e))
            col = "#a8ffe0" if i == sel_i else CLIPCOL
            c.create_rectangle(a, my, max(a + 2, b), my + 4, fill=col, outline="")
            if b - a > 18:
                c.create_text(a + 2, my - 1, text=str(i + 1), anchor="sw", fill=col,
                              font=("Segoe UI", 7, "bold"))

        # selection frame + handles
        if xe >= x0 - self.HANDLE_W and xs <= x1 + self.HANDLE_W:
            c.create_rectangle(xs, y0 - 2, xe, wy1 + 1, outline=ACCENT, width=3)
            hw = self.HANDLE_W
            for hx0, hx1 in ((xs - hw, xs), (xe, xe + hw)):
                c.create_rectangle(hx0, y0 - 2, hx1, wy1 + 1, fill=ACCENT, outline=ACCENT)
                mx, mid = (hx0 + hx1) / 2, (y0 + wy1) / 2
                for dy in (-6, 0, 6):
                    c.create_line(mx - 2, mid + dy, mx + 2, mid + dy, fill="#5a4300", width=2)

        # ruler
        ry = wy1 + 10
        span = self.ve - self.vs
        px_per_s = (x1 - x0) / span
        step = None
        for s in (0.05, 0.1, 0.2, 0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 900, 1800, 3600):
            if s * px_per_s >= 80:
                step = s
                break
        if step is None:
            step = 3600 * (int(80 / (px_per_s * 3600)) + 1)
        k = int(self.vs // step)
        while True:
            t = k * step
            if t > self.ve + 1e-9:
                break
            if t >= self.vs - 1e-9:
                x = self.t2x(t)
                c.create_line(x, ry, x, ry + 6, fill=MUTED)
                if x + 44 < x1 + self.PAD:
                    lbl = fmt_time(t, ms=step < 1)
                    if step < 1:
                        lbl = lbl[:-1] if step < 0.1 else lbl[:-2]
                    c.create_text(x + 3, ry + 7, text=lbl, anchor="nw", fill=MUTED,
                                  font=("Segoe UI", 8))
            for j in range(1, 5):
                tx = t + j * step / 5
                if self.vs <= tx <= self.ve:
                    xx = self.t2x(tx)
                    c.create_line(xx, ry, xx, ry + 3, fill="#55585f")
            k += 1

        # playhead
        if self.vs <= self.playhead <= self.ve:
            px = self.t2x(self.playhead)
            c.create_line(px, y0 - 6, px, wy1 + 4, fill=PLAYHEAD, width=2)
            c.create_polygon(px - 6, 0, px + 6, 0, px, 8, fill=PLAYHEAD, outline="")

        if span < d - 1e-6:
            c.create_text(x1, 1, text=f"zoom {d / span:.1f}×", anchor="ne", fill=MUTED,
                          font=("Segoe UI", 7))

    # ------------------------------------------------------------ timeline mouse
    def _hit(self, x, y):
        if not self.info:
            return None
        xs, xe = self.t2x(self.start), self.t2x(self.end)
        hw = self.HANDLE_W
        y0 = self.TRACK_Y - 4
        y1 = self.TRACK_Y + self.TRACK_H + 4 + self.WAVE_H + 4
        if y0 <= y <= y1:
            in_s = xs - hw - 3 <= x <= xs + 3
            in_e = xe - 3 <= x <= xe + hw + 3
            if in_s and in_e:
                return "start" if abs(x - (xs - hw / 2)) < abs(x - (xe + hw / 2)) else "end"
            if in_s:
                return "start"
            if in_e:
                return "end"
            if abs(x - self.t2x(self.playhead)) <= 5:
                return "playhead"
            whole = self.end - self.start > self.info.duration - 1e-3
            if xs < x < xe and not whole:
                return "move"
            if not xs < x < xe and self.ve - self.vs < self.info.duration - 1e-6:
                return "pan"
        return "playhead"

    CURSORS = {"start": "sb_h_double_arrow", "end": "sb_h_double_arrow", "move": "fleur",
               "pan": "hand2", "new": "crosshair"}

    def _tl_hover(self, e):
        h = "new" if e.state & 0x0001 else self._hit(e.x, e.y)
        self.tl.configure(cursor=self.CURSORS.get(h, "arrow"))

    def _tl_press(self, e, kind=None):
        self.root.focus_set()
        if not self.info:
            return
        self.stop_play()
        self.drag = kind or ("new" if e.state & 0x0001 else self._hit(e.x, e.y))
        self._mx = self._px = e.x
        self._grab = (self.x2t(e.x), self.start, self.end, self.vs)
        self._moved = self.drag not in ("move", "pan", "new")
        if self._moved:
            self._tl_apply()
            self._tl_autoscroll()

    def _tl_drag(self, e):
        if not self.info or not self.drag:
            return
        self._mx = e.x
        if not self._moved:
            if abs(e.x - self._px) < self.CLICK_PX:
                return
            self._moved = True
            self.tl.configure(cursor=self.CURSORS.get(self.drag, "arrow"))
            self._tl_autoscroll()
        self._tl_apply()

    def _tl_release(self, e):
        drag, self.drag = self.drag, None
        if drag and not self._moved and e.num == 1:  # a click: just move the playhead
            self.seek(self.x2t(e.x))
        elif drag in ("start", "end", "move", "new"):
            self._update_labels()
        self._tl_hover(e)

    def _tl_autoscroll(self):
        """While dragging past the edge of a zoomed timeline, keep it moving."""
        if self.drag in (None, "pan"):
            return
        x0, x1 = self._track()
        over = min(0, self._mx - x0) + max(0, self._mx - x1)
        if over:
            span, old = self.ve - self.vs, self.vs
            self._set_view(self.vs + span * max(-0.05, min(0.05, over / 1500)), span)
            if self.vs != old:
                self._tl_apply()
        self.root.after(30, self._tl_autoscroll)

    def _tl_apply(self):
        """Apply the current drag for the mouse at self._mx."""
        x0, x1 = self._track()
        x, g, d = min(max(self._mx, x0), x1), self.min_gap(), self.info.duration
        t_grab, s0, e0, vs0 = self._grab
        if self.drag == "pan":
            span = self.ve - self.vs
            self._set_view(vs0 - (self._mx - self._px) / max(1, x1 - x0) * span, span)
            self.redraw()
            return
        if self.drag == "start":
            self.start = min(self.x2t(x + self.HANDLE_W / 2 if x > x0 else x), self.end - g)
            self.playhead = self.start
        elif self.drag == "end":
            self.end = max(self.x2t(x - self.HANDLE_W / 2 if x < x1 else x), self.start + g)
            self.playhead = self.end
        elif self.drag == "move":
            self.start = min(max(0.0, s0 + self.x2t(x) - t_grab), d - (e0 - s0))
            self.end = self.start + (e0 - s0)
            self.playhead = self.start
        elif self.drag == "new":
            t = self.x2t(x)
            if t >= t_grab:
                self.start = min(t_grab, d - g)
                self.end = max(t, self.start + g)
            else:
                self.end = max(t_grab, g)
                self.start = min(t, self.end - g)
            self.playhead = self.start if t < t_grab else self.end
        else:
            self.playhead = self.x2t(x)
        self.redraw()
        self._draw_seq_playhead()
        self._update_labels()
        self.request_frame()

    # ------------------------------------------------------------ "Your video" strip
    def _seq_total(self):
        return sum(c.end - c.start for c in self.clips)

    def _seq_offsets(self):
        out, t = [], 0.0
        for c in self.clips:
            out.append(t)
            t += c.end - c.start
        return out

    def _seq_summary(self):
        self._flash_job = None
        n = len(self.clips)
        length = fmt_time(self._seq_total())
        if self._is_collage():
            length = "collage " + fmt_time(compose(self.clips, self._settings())[0].duration)
        self.seq_lbl.configure(foreground=MUTED, text=(
            f"{n} clip{'s' if n > 1 else ''}  ·  {length}  ·  "
            + ("♪ music  ·  " if self.music else "") +
            "drag to reorder, drag an edge to trim") if n else "")

    def _seq_px(self):
        """Pixels per second."""
        return max(1, self.sq.winfo_width() - 2 * self.PAD) / max(1e-6, self.qspan)

    def _seq_view(self, qs, span):
        total = max(self._seq_total(), 1e-3)
        self.qspan = min(max(span, min(total, 0.5)), total)
        self.qfit = self.qspan >= total - 1e-6
        self.qs = min(max(0.0, qs), total - self.qspan)

    def seq_zoom(self, factor, x=None):
        if not self.clips or self.sdrag:
            return
        if x is None:
            x = self.sq.winfo_width() / 2
            p = self._seq_playhead()
            if p is not None and 0 <= p - self.qs <= self.qspan:
                x = self.PAD + (p - self.qs) * self._seq_px()
        at = self.qs + (x - self.PAD) / self._seq_px()
        new = self.qspan * factor
        self._seq_view(at - (at - self.qs) * factor, new)
        self.redraw_seq()

    def seq_fit(self):
        self.qfit = True
        self.redraw_seq()

    def _sq_wheel(self, e, delta=None):
        delta = delta if delta is not None else e.delta
        if e.state & 0x0001:
            if not self.sdrag:
                self._seq_view(self.qs - math.copysign(self.qspan * 0.1, delta), self.qspan)
                self.redraw_seq()
        else:
            self.seq_zoom(1 / 1.25 if delta > 0 else 1.25, e.x)

    def _seq_playhead(self):
        """Playhead position on the strip, if it is inside the selected clip."""
        i = self._sel_clip()
        if i is None or i >= len(self.clips):
            return None
        c = self.clips[i]
        if c.info is not self.info or not c.start - 1e-6 <= self.playhead <= c.end + 1e-6:
            return None
        return self._seq_offsets()[i] + self.playhead - c.start

    def _draw_seq_playhead(self):
        self.sq.delete("playhead")
        p = self._seq_playhead()
        if p is None or (self.sdrag and self.sdrag["kind"] == "move"):
            return
        if self.seq_playing is not None and not self.qs <= p <= self.qs + self.qspan:
            self._seq_view(p - self.qspan * 0.1, self.qspan)
            self.redraw_seq()
            return
        x = self.PAD + (p - self.qs) * self._seq_px()
        self.sq.create_line(x, 0, x, self.SEQ_Y * 2 + self.SEQ_H, fill=PLAYHEAD, width=2, tags="playhead")

    def redraw_seq(self):
        c = self.sq
        c.delete("all")
        w, y0, y1 = max(50, c.winfo_width()), self.SEQ_Y, self.SEQ_Y + self.SEQ_H
        if not self.clips:
            c.create_rectangle(self.PAD, y0, w - self.PAD, y1, outline="#4a4d55", dash=(4, 4))
            c.create_text(w / 2, (y0 + y1) / 2, fill=MUTED, font=("Segoe UI", 10),
                          text="Press A to add the selection as a clip, or + Add videos… to join whole files")
            return
        if not self.sdrag:  # keep the scale steady during a drag
            if self.qfit:
                self._seq_view(0, float("inf"))
            else:
                self._seq_view(self.qs, self.qspan)
        px, sel = self._seq_px(), self._sel_clip()
        moving = self.sdrag if self.sdrag and self.sdrag["kind"] == "move" and self.sdrag["moved"] else None
        wants, used = {}, {}
        for i, (cl, off) in enumerate(zip(self.clips, self._seq_offsets())):
            a = self.PAD + (off - self.qs) * px
            b = a + (cl.end - cl.start) * px
            if b < 0 or a > w:
                continue
            va, vb = max(0, int(a)), min(w, int(b))
            tw = vb - va - 1
            tc = cl.info.thumbs
            if tc and tw > 3:
                t0, t1 = cl.start + max(0, va - a) / px, cl.start + (vb - a) / px
                key = (cl.info.path, round(t0, 4), round(t1, 4), tw, tc.version, i == sel, moving is not None and i == moving["i"])
                item = self._strip_imgs.get(key)
                if item is None:
                    img, want = self._render_strip(tc, t0, t1, tw, self.SEQ_H)
                    dim = 0.3 if key[-1] else 0.95 if key[-2] else 0.6
                    item = (ImageTk.PhotoImage(ImageEnhance.Brightness(img).enhance(dim)), want)
                used[key] = item
                wants.setdefault(tc, []).extend(item[1])
                c.create_image(va, y0, anchor="nw", image=item[0])
            else:
                c.create_rectangle(va, y0, max(va + 1, vb - 1), y1, fill="#2f4a45", outline="")
            col = ACCENT if i == sel else CLIPCOL
            c.create_rectangle(a, y0, max(a + 1, b - 2), y1, outline=col, width=2)
            if i == sel and b - a > 24:
                for ex in (a, b - 7):
                    c.create_rectangle(ex, y0, ex + 5, y1, fill=col, outline="")
            room = vb - va
            if room > 22:
                name = os.path.splitext(os.path.basename(cl.info.path))[0]
                txt = str(i + 1)
                if room > 90:
                    keep = max(3, int((room - 80) / 7))
                    txt += "  " + (name if len(name) <= keep else name[:keep - 1] + "…")
                tid = c.create_text(va + 10, y0 + 4, anchor="nw", text=txt, fill="#fff",
                                    font=("Segoe UI", 8, "bold"))
                bx = c.bbox(tid)
                c.create_rectangle(bx[0] - 3, bx[1] - 1, bx[2] + 3, bx[3] + 1, fill="#16171a", outline="")
                c.tag_raise(tid)
                if room > 70:
                    tid = c.create_text(vb - 11, y1 - 3, anchor="se", text=fmt_time(cl.end - cl.start)[:-2],
                                        fill="#fff", font=("Segoe UI", 8))
                    bx = c.bbox(tid)
                    c.create_rectangle(bx[0] - 3, bx[1], bx[2] + 3, bx[3], fill="#16171a", outline="")
                    c.tag_raise(tid)
        self._strip_imgs = used
        for info in self.sources.values():
            if info.thumbs:
                info.thumbs.request(list(dict.fromkeys(wants.get(info.thumbs, []))), "strip")
        if moving:
            # where it will land, and an outline that follows the mouse
            offs = self._seq_offsets() + [self._seq_total()]
            to = moving["to"]
            x = self.PAD + (offs[to if to <= moving["i"] else to + 1] - self.qs) * px - 1
            c.create_rectangle(x - 2, 0, x + 2, y1 + self.SEQ_Y, fill=PLAYHEAD, outline="")
            cl = self.clips[moving["i"]]
            a = self.PAD + (offs[moving["i"]] - self.qs) * px + self._sx - moving["x"]
            c.create_rectangle(a, y0, a + (cl.end - cl.start) * px, y1, outline=ACCENT, width=2, dash=(5, 3))
        self._draw_seq_playhead()

    def _sq_hit(self, x):
        """(kind, clip index, time in the source) under the mouse."""
        px = self._seq_px()
        for i, (cl, off) in enumerate(zip(self.clips, self._seq_offsets())):
            a = self.PAD + (off - self.qs) * px
            b = a + (cl.end - cl.start) * px
            if a <= x < b:
                edge = min(8, (b - a) / 4)
                kind = "trim_l" if x < a + edge else "trim_r" if x >= b - edge else "move"
                return kind, i, cl.start + (x - a) / px
        return "pan", None, None

    def _sq_hover(self, e):
        kind = self._sq_hit(e.x)[0]
        self.sq.configure(cursor={"trim_l": "sb_h_double_arrow", "trim_r": "sb_h_double_arrow",
                                  "move": "fleur"}.get(kind, "arrow"))

    def _sq_press(self, e, pan=False):
        self.root.focus_set()
        if not self.clips:
            return
        self.stop_play()
        kind, i, t = ("pan", None, None) if pan else self._sq_hit(e.x)
        if i is not None:
            c = self.clips[i]
            self._load_clip(i, {"trim_l": c.start, "trim_r": c.end}.get(kind, t))
        self._sx = e.x
        self.sdrag = dict(kind=kind, i=i, to=i, x=e.x, moved=False, qs=self.qs,
                          clip=self.clips[i] if i is not None else None)
        if kind == "move":
            self._sq_autoscroll()

    def _sq_drag(self, e):
        s = self.sdrag
        if not s:
            return
        self._sx = e.x
        if not s["moved"]:
            if abs(e.x - s["x"]) < self.CLICK_PX:
                return
            s["moved"] = True
            if s["kind"] != "pan":
                self._push_undo()
        px, dx = self._seq_px(), e.x - s["x"]
        if s["kind"] == "pan":
            self._seq_view(s["qs"] - dx / px, self.qspan)
            self.redraw_seq()
        elif s["kind"] == "move":
            self._sq_move_target()
            self.redraw_seq()
        else:
            self._sq_trim(s, dx / px)

    def _sq_trim(self, s, dt):
        i, c, g = s["i"], s["clip"], self.min_gap()
        if s["kind"] == "trim_l":
            new = c._replace(start=min(max(0.0, c.start + dt), c.end - g))
            self.qs = s["qs"] - (new.start - c.start)  # the right edge stays put on screen
            self.playhead = new.start
        else:
            new = c._replace(end=max(min(c.info.duration, c.end + dt), c.start + g))
            self.playhead = new.end
        self.clips[i] = new
        self.start, self.end = new.start, new.end
        self.tree.item(str(i), values=self._clip_row(i, new))
        self.redraw()
        self.redraw_seq()
        self._update_labels()
        self.seq_lbl.configure(text=f"Clip {i + 1}: {fmt_time(new.end - new.start)}  ·  "
                                    f"total {fmt_time(self._seq_total())}", foreground=ACCENT)
        self.request_frame()

    def _sq_move_target(self):
        s = self.sdrag
        t = self.qs + (self._sx - self.PAD) / self._seq_px()
        s["to"] = sum(1 for j, (c, off) in enumerate(zip(self.clips, self._seq_offsets()))
                      if j != s["i"] and off + (c.end - c.start) / 2 < t)

    def _sq_autoscroll(self):
        s = self.sdrag
        if not s or s["kind"] != "move":
            return
        over = min(0, self._sx - self.PAD) + max(0, self._sx - (self.sq.winfo_width() - self.PAD))
        if s["moved"] and over and not self.qfit:
            old = self.qs
            self._seq_view(self.qs + self.qspan * max(-0.05, min(0.05, over / 1500)), self.qspan)
            s["x"] -= (self.qs - old) * self._seq_px()  # keep the outline under the mouse
            self._sq_move_target()
            self.redraw_seq()
        self.root.after(30, self._sq_autoscroll)

    def _sq_release(self, e):
        s, self.sdrag = self.sdrag, None
        if not s:
            return
        if s["moved"] and s["kind"] == "move":
            i, to = s["i"], s["to"]
            if to == i:
                self.undo_stack.pop()
            else:
                self.clips.insert(to, self.clips.pop(i))
            self._refresh_clips(select=to)
        elif s["moved"] and s["kind"] != "pan":
            self._refresh_clips(select=s["i"])
        else:
            self.redraw_seq()
        self._sq_hover(e)

    # ------------------------------------------------------------ export
    def _ext(self, info):
        f = self.fmt_var.get()
        for key, ext in (("MP4", ".mp4"), ("WebM", ".webm"), ("GIF", ".gif"), ("MP3", ".mp3")):
            if f.startswith(key):
                return ext
        return os.path.splitext(info.path)[1].lower() or ".mp4"

    def export(self):
        if self.exporting:
            self.export_cancel = True
            if self.export_proc:
                try:
                    self.export_proc.kill()
                except Exception:
                    pass
            return
        if not self.info:
            messagebox.showinfo(APP_NAME, "Open a video first.")
            return
        self._apply_entries()
        self.stop_play()
        scope = self.scope_var.get()
        use_clips = scope != SCOPES[0] and self.clips
        clips = list(self.clips) if use_clips else [Clip(self.info, self.start, self.end)]
        gone = {c.info.path for c in clips if not os.path.exists(c.info.path)}
        if self.music and not os.path.exists(self.music["path"]):
            gone.add(self.music["path"])
        if self.music and self.music["busy"]:
            messagebox.showinfo(APP_NAME, "Clipper is still listening to the song. Try again in a moment.")
            return
        if gone:
            messagebox.showerror(APP_NAME, "These files were moved or deleted:\n\n" + "\n".join(sorted(gone)))
            return
        collage = self._is_collage()
        if (self._mixed() or collage) and self.fmt_var.get().startswith("Original"):
            if not messagebox.askyesno(APP_NAME, "Fast copy can't " + (
                                       "make a collage" if collage else "join clips from different videos") + ".\n\n"
                                       "Export as MP4 (H.264) instead?"):
                return
            self.fmt_var.set(FORMATS[0])
        S = self._settings()

        def stem(c):
            return os.path.splitext(os.path.basename(c.info.path))[0]
        base, ext = stem(clips[0]), self._ext(clips[0].info)
        init_dir = self.cfg.get("export_dir") or os.path.dirname(clips[0].info.path)

        def tag(c):
            return f"{fmt_time(c.start, ms=False)}-{fmt_time(c.end, ms=False)}".replace(":", ".")

        jobs = []
        if S["fmt"].startswith("Frames"):
            parent = filedialog.askdirectory(
                title="Choose where to put the frames folder", initialdir=init_dir)
            if not parent:
                return
            if use_clips and scope == SCOPES[1]:
                jobs = [([c], unique_dir(os.path.join(
                    parent, f"{stem(c)}_clip{i + 1:02d}_{tag(c)}_frames")))
                        for i, c in enumerate(clips)]
            else:
                name = (f"{base}_{'collage' if collage else f'{len(clips)}clips'}_frames" if use_clips else
                        f"{base}_{tag(clips[0])}_frames")
                jobs = [(clips, unique_dir(os.path.join(parent, name)))]
            self.cfg["export_dir"] = parent
        elif use_clips and scope == SCOPES[1]:
            folder = filedialog.askdirectory(title="Choose a folder for the clips", initialdir=init_dir)
            if not folder:
                return
            names = [os.path.join(folder, f"{stem(c)}_clip{i + 1:02d}_{tag(c)}{self._ext(c.info)}")
                     for i, c in enumerate(clips)]
            existing = [n for n in names if os.path.exists(n)]
            if existing and not messagebox.askyesno(
                    APP_NAME, f"{len(existing)} file(s) already exist in that folder. Overwrite?"):
                return
            jobs = [([c], n) for c, n in zip(clips, names)]
            self.cfg["export_dir"] = folder
        else:
            name = (f"{base}_{'collage' if collage else f'{len(clips)}clips'}{ext}" if use_clips else
                    f"{base}_clip_{tag(clips[0])}{ext}")
            out = filedialog.asksaveasfilename(
                title="Export", defaultextension=ext, initialdir=init_dir, initialfile=name,
                filetypes=[(ext[1:].upper(), "*" + ext), ("All files", "*.*")])
            if not out:
                return
            jobs = [(clips, out)]
            self.cfg["export_dir"] = os.path.dirname(out)
        used = {os.path.normcase(os.path.abspath(p)) for p in
                list(self.sources) + ([self.music["path"]] if self.music else [])}
        for _, out in jobs:
            if os.path.normcase(os.path.abspath(out)) in used:
                messagebox.showerror(APP_NAME, "Choose a different file name: that one is open as a source.")
                return
        self._save_cfg()
        self.exporting = True
        self.export_cancel = False
        self.progress["value"] = 0
        self.status_lbl.configure(text="Preparing…")
        self.export_btn.configure(text="Cancel export")
        threading.Thread(target=self._run_export, args=(S, jobs), daemon=True).start()

    def _plan(self, S, jobs, tmp, hw):
        steps, notes = [], []
        for i, (clips, out) in enumerate(jobs):
            info, segs, S2 = compose(clips, S)
            if S.get("collage"):
                steps += plan_tiles(self.ffmpeg, info, S2, tmp, f"j{i}")
            st, nt = plan_export(self.ffmpeg, info, segs, S2, out, tmp, hw, tag=f"j{i}")
            steps += st
            notes += [n for n in nt if n not in notes]
        return steps, notes

    def _run_steps(self, steps, progress=None):
        total_w = sum(s["weight"] for s in steps) or 1
        done_w = 0.0
        for i, st in enumerate(steps):
            if self.export_cancel:
                return False, ""
            if "fn" in st:  # plain Python step (e.g. writing the frames manifest)
                st["fn"]()
                done_w += st["weight"]
                continue
            if st.get("mkdir"):
                os.makedirs(st["mkdir"], exist_ok=True)
            cmd = st["cmd"][:1] + ["-progress", "pipe:1", "-nostats"] + st["cmd"][1:]
            log = tempfile.TemporaryFile()
            feeder = None
            try:
                self.export_proc = subprocess.Popen(
                    cmd, stdout=subprocess.PIPE, stderr=log, creationflags=NOWIN,
                    stdin=subprocess.PIPE if st.get("feed") else subprocess.DEVNULL)
                if st.get("feed"):
                    feeder = threading.Thread(target=self._feed, daemon=True,
                                              args=(self.export_proc, st["feed"]))
                    feeder.start()
                for raw in self.export_proc.stdout:
                    line = raw.decode("utf-8", "replace").strip()
                    if line.startswith(("out_time_us=", "out_time_ms=")):
                        try:
                            us = int(line.split("=", 1)[1])
                        except ValueError:
                            continue
                        frac = min(1.0, max(0.0, us / 1e6 / max(st["dur"], 0.001)))
                        overall = (done_w + frac * st["weight"]) / total_w
                        self.ui(lambda v=overall, i=i: progress(v) if progress else
                                self._export_progress(v, i, len(steps)))
                rc = self.export_proc.wait()
                if feeder:
                    feeder.join(5)
                if rc != 0:
                    log.seek(0)
                    return False, log.read().decode("utf-8", "replace")[-1500:]
            finally:
                log.close()
                self.export_proc = None
            done_w += st["weight"]
        return True, ""

    @staticmethod
    def _feed(proc, files):
        """Write image files one after another into ffmpeg's stdin."""
        try:
            for p in files:
                with open(p, "rb") as f:
                    proc.stdin.write(f.read())
        except (BrokenPipeError, OSError, ValueError):
            pass
        finally:
            try:
                proc.stdin.close()
            except Exception:
                pass

    def _run_export(self, S, jobs):
        t_start = time.time()
        tmp = tempfile.mkdtemp(prefix="clipper_")
        ok, err, notes = False, "", []
        try:
            steps, notes = self._plan(S, jobs, tmp, self.hw)
            ok, err = self._run_steps(steps)
            if (not ok and not self.export_cancel and S["fmt"].startswith("MP4")
                    and resolve_encoder(S, self.hw) != "libx264"):
                S2 = dict(S, encoder="CPU (x264)")
                steps, notes = self._plan(S2, jobs, tmp, self.hw)
                notes.append("The hardware encoder failed, so the CPU encoder was used instead.")
                ok, err = self._run_steps(steps)
            target = (S["quality"] == "Target file size" and S["fmt"] != "GIF"
                      and not S["fmt"].startswith(("Original", "Frames")))
            tries = 0
            while ok and target and tries < 2 and not self.export_cancel:
                limit = S["target_mb"] * 1e6
                worst = max(os.path.getsize(o) / limit for _, o in jobs if os.path.exists(o))
                if worst <= 1.0:
                    break
                tries += 1
                S = dict(S, target_scale=S.get("target_scale", 1.0) / worst * 0.96)
                self.ui(lambda: self.status_lbl.configure(text="A bit over the size; re-encoding smaller…"))
                steps, notes = self._plan(S, jobs, tmp, self.hw)
                ok, err = self._run_steps(steps)
        except Exception as ex:
            err = str(ex)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        if not ok:
            for _, out in jobs:
                try:
                    if S["fmt"].startswith("Frames"):
                        # a frames folder is always newly created by this export
                        shutil.rmtree(out, ignore_errors=True)
                    elif os.path.exists(out) and os.path.getmtime(out) >= t_start - 1:
                        os.remove(out)
                except Exception:
                    pass
        notes = [{"smartcodec": "Exact cut works on H.264 MP4/MOV files, so this cut snapped to "
                                "keyframes. Use MP4 (H.264) format for a frame-exact cut."
                  }.get(n, n) for n in notes]
        self.ui(lambda: self._export_done(ok, [o for _, o in jobs], err, time.time() - t_start, notes))

    def _export_progress(self, frac, i, n):
        self.progress["value"] = frac * 1000
        extra = f"  (step {i + 1}/{n})" if n > 1 else ""
        self.status_lbl.configure(text=f"Exporting…  {frac * 100:.0f}%{extra}")

    def _export_done(self, ok, outs, err, elapsed, notes):
        self.exporting = False
        self.export_btn.configure(text="Export…")
        if ok:
            self.progress["value"] = 1000
            size = sum(path_size(o) for o in outs if os.path.exists(o))
            what = os.path.basename(outs[0]) if len(outs) == 1 else f"{len(outs)} files"
            if len(outs) == 1 and os.path.isdir(outs[0]):
                n = len([x for x in os.listdir(outs[0]) if x.startswith(FRAME_PREFIX)])
                what = f"{n} frames to {os.path.basename(outs[0])}"
            msg = f"Saved {what}\n{fmt_size(size)} in {elapsed:.1f}s"
            if notes:
                msg += "\n" + "\n".join(notes)
            self.status_lbl.configure(text=msg)
            if messagebox.askyesno(APP_NAME, "Export finished.\n\n" +
                                   ("\n".join(notes) + "\n\n" if notes else "") +
                                   "Show it in its folder?"):
                self._reveal(outs[0])
        elif self.export_cancel:
            self.progress["value"] = 0
            self.status_lbl.configure(text="Export cancelled.")
        else:
            self.progress["value"] = 0
            self.status_lbl.configure(text="Export failed.")
            messagebox.showerror(APP_NAME, "Export failed:\n\n" + (err or "unknown error"))

    # ------------------------------------------------------------ frames -> video
    def import_frames_dialog(self):
        folder = filedialog.askdirectory(title="Choose a folder of frames",
                                         initialdir=self.cfg.get("frames_dir") or
                                         self.cfg.get("export_dir") or None)
        if folder:
            self.import_frames(folder)

    def import_frames(self, path):
        if not self.ffmpeg:
            messagebox.showerror(APP_NAME, "ffmpeg is not available.")
            return
        if self.exporting:
            messagebox.showinfo(APP_NAME, "Wait for the current export to finish first.")
            return
        unzipped = None
        try:
            if os.path.isfile(path):  # .zip of a frames folder
                unzipped = tempfile.mkdtemp(prefix="clipper_frames_")
                with zipfile.ZipFile(path) as z:
                    z.extractall(unzipped)
                scan = scan_frames(unzipped)
                name = os.path.splitext(os.path.basename(path))[0]
            else:
                scan = scan_frames(path)
                name = os.path.basename(os.path.normpath(scan["folder"]))
            if not scan["frames"]:
                raise RuntimeError("No pictures (PNG, JPG, BMP, TIFF or WebP) were found there.")
            if scan["ext"] not in PIPE_DEMUX:
                raise RuntimeError(f"Can't read {scan['ext']} frames.")
            choice = self._rebuild_dialog(scan)
            if not choice:
                raise _Cancelled()
            parent = os.path.dirname(os.path.normpath(path))
            self.cfg["frames_dir"] = parent
            base = name[:-7] if name.endswith("_frames") else name
            out = filedialog.asksaveasfilename(
                title="Save rebuilt video", defaultextension=".mp4", initialdir=parent,
                initialfile=f"{base}_rebuilt.mp4", filetypes=[("MP4", "*.mp4")])
            if not out:
                raise _Cancelled()
            steps, (w, h, dur) = plan_rebuild(self.ffmpeg, scan, choice["rate"], choice["audio"],
                                              choice["crf"], out)
        except _Cancelled:
            if unzipped:
                shutil.rmtree(unzipped, ignore_errors=True)
            return
        except Exception as ex:
            if unzipped:
                shutil.rmtree(unzipped, ignore_errors=True)
            messagebox.showerror(APP_NAME, f"Couldn't rebuild from frames:\n\n{ex}")
            return
        self.stop_play()
        self.nb.select(0)
        self.exporting = True
        self.export_cancel = False
        self.progress["value"] = 0
        self.status_lbl.configure(text=f"Rebuilding {len(scan['frames']):,} frames "
                                       f"({w}×{h}, {fmt_time(dur)})…")
        self.export_btn.configure(text="Cancel")
        threading.Thread(target=self._run_rebuild, args=(steps, out, scan["notes"], unzipped),
                         daemon=True).start()

    def _rebuild_dialog(self, scan):
        """Ask frame rate / audio / quality. Returns dict or None."""
        m = scan["manifest"] or {}
        d = tk.Toplevel(self.root)
        d.title("Frames → Video")
        d.configure(bg=PANEL)
        d.transient(self.root)
        d.resizable(False, False)
        res = {}
        with Image.open(os.path.join(scan["folder"], scan["frames"][0])) as im:
            size = f"{im.width}×{im.height}"
        src = f"\nExported by Clipper from {m['source']}" if m.get("source") else ""
        ttk.Label(d, text=f"{len(scan['frames']):,} frames  ·  {size}  ·  {scan['ext'][1:].upper()}"
                          f"{src}", style="Panel.TLabel", justify="left").pack(anchor="w", padx=14,
                                                                               pady=(14, 0))
        rate_default = "30"
        if m.get("fps"):
            try:
                rate_default = f"{parse_fps(str(m['fps']))[1]:.3f}".rstrip("0").rstrip(".")
                if rate_default not in FPS_CHOICES:
                    rate_default = str(m["fps"])
            except ValueError:
                pass
        rate_var = tk.StringVar(value=rate_default)
        self._combo(d, rate_var, FPS_CHOICES, "Frame rate (fps)" +
                    ("  — from the export" if m.get("fps") else ""), editable=True)
        audio_opts = ["No sound"] + scan["audio"]
        a_def = (m.get("audio") if m.get("audio") in scan["audio"] else
                 scan["audio"][0] if len(scan["audio"]) == 1 else "No sound")
        audio_var = tk.StringVar(value=a_def)
        self._combo(d, audio_var, audio_opts, "Sound")
        q_var = tk.StringVar(value="High")
        self._combo(d, q_var, list(REBUILD_QUALITIES), "Quality (MP4, H.264)")
        if scan["notes"]:
            ttk.Label(d, text="\n".join(scan["notes"]), style="Est.TLabel", wraplength=320,
                      justify="left").pack(anchor="w", padx=14, pady=(10, 0))
        err = ttk.Label(d, text="", style="Muted.TLabel")
        err.pack(anchor="w", padx=14)

        def ok(*_):
            try:
                rate, _f = parse_fps(rate_var.get())
            except ValueError:
                err.configure(text="Type a frame rate like 30 or 29.97.")
                return
            res.update(rate=rate, crf=REBUILD_QUALITIES.get(q_var.get(), "18"),
                       audio=None if audio_var.get() == "No sound" else audio_var.get())
            d.destroy()
        btns = ttk.Frame(d, style="Panel.TFrame")
        btns.pack(fill="x", padx=14, pady=14)
        ttk.Button(btns, text="Rebuild video…", style="Accent.TButton", command=ok).pack(side="right")
        ttk.Button(btns, text="Cancel", command=d.destroy).pack(side="right", padx=(0, 8))
        d.bind("<Return>", ok)
        d.bind("<Escape>", lambda e: d.destroy())
        d.update_idletasks()
        x = self.root.winfo_rootx() + (self.root.winfo_width() - d.winfo_width()) // 2
        y = self.root.winfo_rooty() + (self.root.winfo_height() - d.winfo_height()) // 3
        d.geometry(f"+{max(0, x)}+{max(0, y)}")
        try:
            d.wait_visibility()
            d.grab_set()
        except tk.TclError:
            pass
        d.focus_set()
        self.root.wait_window(d)
        return res or None

    def _run_rebuild(self, steps, out, notes, unzipped):
        t_start = time.time()
        ok, err = False, ""
        try:
            ok, err = self._run_steps(steps)
        except Exception as ex:
            err = str(ex)
        finally:
            if unzipped:
                shutil.rmtree(unzipped, ignore_errors=True)
        if not ok:
            try:
                if os.path.exists(out) and os.path.getmtime(out) >= t_start - 1:
                    os.remove(out)
            except Exception:
                pass
        self.ui(lambda: self._rebuild_done(ok, out, err, time.time() - t_start, notes))

    def _rebuild_done(self, ok, out, err, elapsed, notes):
        self.exporting = False
        self.export_btn.configure(text="Export…")
        if ok:
            self.progress["value"] = 1000
            msg = f"Rebuilt {os.path.basename(out)}\n{fmt_size(path_size(out))} in {elapsed:.1f}s"
            if notes:
                msg += "\n" + "\n".join(notes)
            self.status_lbl.configure(text=msg)
            if messagebox.askyesno(APP_NAME, "Video rebuilt from the frames.\n\n" +
                                   ("\n".join(notes) + "\n\n" if notes else "") +
                                   "Open it in Clipper?"):
                self.load(out)
        elif self.export_cancel:
            self.progress["value"] = 0
            self.status_lbl.configure(text="Rebuild cancelled.")
        else:
            self.progress["value"] = 0
            self.status_lbl.configure(text="Rebuild failed.")
            messagebox.showerror(APP_NAME, "Rebuild failed:\n\n" + (err or "unknown error"))

    def _reveal(self, path):
        try:
            if os.name == "nt":
                subprocess.Popen(["explorer", "/select,", os.path.normpath(path)])
            elif sys.platform == "darwin":
                subprocess.Popen(["open", "-R", path])
            else:
                subprocess.Popen(["xdg-open", os.path.dirname(path)])
        except Exception:
            pass


# ================================================================= batch window
class BatchRow:
    """One clip and the part of a song it gets."""

    def __init__(self, clip):
        self.clip = clip
        self.song = None      # path
        self.part = None      # (start, drop time, is_drop, score)
        self.pinned = False   # changed by hand, so new songs don't reshuffle it
        self.status = ""

    @property
    def length(self):
        return self.clip.end - self.clip.start


class BatchWindow:
    """Drop in songs and clips; every clip gets a random song, cut to a good part."""

    def __init__(self, app):
        self.app = app
        self.rows = []
        self.songs = {}       # path -> analysis dict, None while listening
        self.jobs = queue.Queue()
        self.adding = 0
        self.player = None
        self._img = None
        self.running = False
        w = self.win = tk.Toplevel(app.root)
        w.title(f"Batch: songs + clips — {APP_NAME}")
        w.configure(bg=BG)
        w.geometry(f"1080x{min(760, max(600, app.root.winfo_screenheight() - 120))}")
        w.minsize(940, 600)
        w.protocol("WM_DELETE_WINDOW", self.hide)
        self._build()
        if HAS_DND:
            w.drop_target_register(DND_FILES)
            w.dnd_bind("<<Drop>>", lambda e: self.add_paths(app.root.tk.splitlist(e.data)))
        threading.Thread(target=self._worker, daemon=True).start()
        self._poll()

    def _build(self):
        w = self.win
        bar = ttk.Frame(w)
        bar.pack(fill="x", padx=10, pady=(10, 6))
        for txt, fn in (("+ Add clips…", self.add_clips_dialog), ("+ Add songs…", self.add_songs_dialog),
                        ("Use clips from Your video", self.add_project_clips), ("Clear all", self.clear)):
            ttk.Button(bar, text=txt, command=fn).pack(side="left", padx=(0, 6))
        self.msg = ttk.Label(bar, text="", foreground=MUTED)
        self.msg.pack(side="left", padx=(8, 0))

        foot = ttk.Frame(w)
        foot.pack(side="bottom", fill="x", padx=10, pady=(6, 10))
        self.go_btn = ttk.Button(foot, text="Export all…", style="Accent.TButton", command=self.export)
        self.go_btn.pack(side="right")
        self.prog = ttk.Progressbar(foot, mode="determinate", maximum=1000)
        self.prog.pack(side="left", fill="x", expand=True, padx=(0, 10))

        opts = ttk.Frame(w, style="Panel.TFrame")
        opts.pack(side="bottom", fill="x", padx=10, pady=(6, 0))
        cfg = self.app.cfg
        self.lead_var = tk.StringVar(value=cfg.get("batch_lead") if cfg.get("batch_lead") in BATCH_LEADS
                                     else list(BATCH_LEADS)[0])
        self.keep_var = tk.StringVar(value=cfg.get("batch_sound") if cfg.get("batch_sound") in BATCH_SOUNDS
                                     else list(BATCH_SOUNDS)[0])
        self.shape_var = tk.StringVar(value=cfg.get("batch_shape") if cfg.get("batch_shape") in ASPECTS
                                      else "Original")
        for var, vals, label in ((self.lead_var, BATCH_LEADS, "When the drop hits"),
                                 (self.keep_var, BATCH_SOUNDS, "The clip's own sound"),
                                 (self.shape_var, ASPECTS, "Crop to shape")):
            f = ttk.Frame(opts, style="Panel.TFrame")
            f.pack(side="left", fill="x", expand=True, pady=(0, 10))
            self.app._combo(f, var, list(vals), label)
        self.lead_var.trace_add("write", lambda *a: self._lead_changed())
        for v in (self.keep_var, self.shape_var):
            v.trace_add("write", lambda *a: self.stop_preview())

        top = ttk.Frame(w)
        top.pack(fill="x", padx=10)
        self.view = tk.Frame(top, bg="#000", width=400, height=225)
        self.view.pack(side="right", padx=(10, 0))
        self.view.pack_propagate(False)
        self.view_lbl = tk.Label(self.view, bg="#000", fg=MUTED, font=("Segoe UI", 10),
                                 text="Pick a clip below and press Preview")
        self.view_lbl.place(relx=0.5, rely=0.5, anchor="center")
        self.song_tree = self._tree(top, (("song", "Song", 230, True), ("len", "Length", 80, False),
                                          ("found", "Drops", 110, False), ("used", "Used", 60, False)), 7)

        mid = ttk.Frame(w)
        mid.pack(fill="x", padx=10, pady=(10, 4))
        self.play_btn = ttk.Button(mid, text="▶  Preview", width=11, command=self.toggle_preview)
        self.play_btn.pack(side="left", padx=(0, 6))
        for txt, fn in (("Different part", self.other_part), ("Different song", self.other_song),
                        ("Shuffle all", self.shuffle), ("Remove", self.remove)):
            ttk.Button(mid, text=txt, command=fn).pack(side="left", padx=(0, 6))
        low = ttk.Frame(w)
        low.pack(fill="both", expand=True, padx=10)
        self.tree = self._tree(low, (("clip", "Clip", 230, True), ("len", "Length", 80, False),
                                     ("song", "Song", 230, True), ("part", "Part of the song", 175, False),
                                     ("drop", "Drop hits at", 100, False), ("st", "", 110, False)), 6)
        for t in (self.tree, self.song_tree):
            t.bind("<Delete>", lambda e: self.remove())
        self.tree.bind("<Double-1>", lambda e: self.tree.identify_row(e.y) and self.toggle_preview(restart=True))
        self.tree.bind("<space>", lambda e: (self.toggle_preview(), "break")[1])
        # picking something in one list clears the other, so Remove is never ambiguous
        self.tree.bind("<ButtonRelease-1>", lambda e: self.song_tree.selection_set(()))
        self.song_tree.bind("<ButtonRelease-1>", lambda e: self.tree.selection_set(()))
        self.refresh()

    @staticmethod
    def _tree(parent, cols, height):
        f = ttk.Frame(parent)
        f.pack(side="left", fill="both", expand=True)
        t = ttk.Treeview(f, columns=[c[0] for c in cols], show="headings", height=height)
        sb = ttk.Scrollbar(f, orient="vertical", command=t.yview)
        t.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        t.pack(side="left", fill="both", expand=True)
        for key, text, width, grow in cols:
            t.heading(key, text=text, anchor="w")
            t.column(key, width=width, minwidth=50, stretch=grow, anchor="w")
        return t

    def show(self):
        self.win.deiconify()
        self.win.lift()
        self.win.focus_set()

    def hide(self):
        """Closing the window keeps the lists; a running export carries on."""
        self.stop_preview()
        self.win.withdraw()

    # ---------------------------------------------------------------- adding
    def add_clips_dialog(self):
        p = filedialog.askopenfilenames(parent=self.win, title="Add clips",
                                        initialdir=self.app.cfg.get("open_dir") or None,
                                        filetypes=[("Video files", VIDEO_EXTS), ("All files", "*.*")])
        self.add_paths(p)

    def add_songs_dialog(self):
        p = filedialog.askopenfilenames(
            parent=self.win, title="Add songs", initialdir=self.app.cfg.get("song_dir") or None,
            filetypes=[("Songs", " ".join("*" + e for e in SONG_EXTS)),
                       ("Videos (use their sound)", VIDEO_EXTS), ("All files", "*.*")])
        if p:
            self.app.cfg["song_dir"] = os.path.dirname(p[0])
        self.add_paths(p, as_song=True)

    def add_project_clips(self):
        if not self.app.clips:
            self.say("The \"Your video\" strip is empty.")
            return
        clips = [c for c in self.app.clips if c.info.has_video]
        self._new_rows(clips)

    def add_paths(self, paths, as_song=False):
        """Files or folders, songs and clips mixed; each is sorted by what's in it."""
        files, known = [], tuple(e[1:] for e in VIDEO_EXTS.split()) + SONG_EXTS
        for p in paths:
            if os.path.isdir(p):
                for root, dirs, names in os.walk(p):
                    dirs.sort()
                    files += [os.path.join(root, n) for n in sorted(names, key=natural_key)
                              if n.lower().endswith(known) and not n.startswith(".")]
            else:
                files.append(p)
        self.adding += len(files)
        for f in files:
            self.jobs.put((os.path.normpath(f), as_song))
        self.refresh()

    def _worker(self):
        """Reads new files and listens to songs, off the UI thread."""
        while True:
            path, as_song = self.jobs.get()
            info = song = None
            try:
                info = probe(self.app.ffmpeg, path)
                if as_song or not info.has_video:
                    if not info.has_audio:
                        raise RuntimeError("no sound")
                    self.app.ui(lambda p=path: self._song_found(p))
                    song = analyze_song(self.app.ffmpeg, path)
            except Exception:
                self.app.ui(lambda p=path: self._bad_file(p))
                continue
            if song:
                self.app.ui(lambda p=path, s=song: self._song_ready(p, s))
            else:
                self.app.ui(lambda i=info: self._clip_ready(i))

    def _bad_file(self, path):
        self.adding -= 1
        if self.songs.get(path, 0) is None:
            del self.songs[path]
            self._match()
        self.refresh()
        self.say(f"Couldn't use {os.path.basename(path)}.", ACCENT)

    def _song_found(self, path):
        if path not in self.songs:
            self.songs[path] = None
        self.refresh()

    def _song_ready(self, path, song):
        self.adding -= 1
        if path in self.songs:  # not removed in the meantime
            self.songs[path] = song
            self._match()
        self.refresh()

    def _clip_ready(self, info):
        self.adding -= 1
        self._new_rows([Clip(info, 0.0, info.duration)])

    def _new_rows(self, clips):
        new = [BatchRow(c) for c in clips]
        self.rows += new
        self._match(new)
        self.refresh()

    # ---------------------------------------------------------------- matching
    def _match(self, rows=None):
        """Deal songs to clips at random, evenly. Without rows: every clip that
        wasn't changed by hand."""
        ready = [p for p, s in self.songs.items() if s]
        if rows is None:
            self.stop_preview()
            rows = [r for r in self.rows if not (r.pinned and r.song in ready)]
            for r in rows:
                r.song = r.part = None
        if not ready or not rows:
            return
        for r in random.sample(rows, len(rows)):
            count = {p: sum(1 for x in self.rows if x.song == p) for p in ready}
            low = min(count.values())
            r.song, r.part, r.status = random.choice([p for p in ready if count[p] == low]), None, ""
        self._cut(rows)

    def _cut(self, rows):
        """Choose the part of its song for each of these rows."""
        lead = BATCH_LEADS[self.lead_var.get()]
        for path in {r.song for r in rows if r.song}:
            mine = [r for r in rows if r.song == path]
            taken = [(r.part[0], r.part[0] + r.length) for r in self.rows
                     if r.song == path and r.part and r not in mine]
            for r, part in zip(mine, plan_parts(self.songs[path], [r.length for r in mine], lead, taken)):
                r.part, r.status = part, ""

    def _lead_changed(self):
        self.stop_preview()
        rows = [r for r in self.rows if r.song]
        for r in rows:
            r.part = None
        self._cut(rows)
        self.refresh()

    def _picked(self):
        return [self.rows[int(i)] for i in self.tree.selection() if int(i) < len(self.rows)]

    def shuffle(self):
        if self.running:
            return
        for r in self.rows:
            r.pinned = False
        self._match()
        self.refresh()

    def other_part(self):
        """Next best part of the same song for the picked clips."""
        rows = [r for r in self._picked() if r.song]
        if not rows:
            self.say("Pick a clip in the list first.")
            return
        if self.running:
            return
        self.stop_preview()
        lead = BATCH_LEADS[self.lead_var.get()]
        for r in rows:
            seen = getattr(r, "seen", None)
            if not seen or seen[0] != (r.song, lead):
                seen = r.seen = ((r.song, lead), [])
            seen[1].append(r.part[0])
            parts = song_parts(self.songs[r.song], r.length, lead)
            fresh = [p for p in parts if all(abs(p[0] - s) > min(2.0, r.length / 3) for s in seen[1])]
            if not fresh:  # been through them all: start over
                del seen[1][:]
                fresh = [p for p in parts if abs(p[0] - r.part[0]) > 0.5]
                if not fresh:
                    self.say("That song has no other part long enough for this clip.")
                    continue
            r.part, r.pinned, r.status = fresh[0], True, ""
        self.refresh()

    def other_song(self):
        rows, ready = self._picked(), [p for p, s in self.songs.items() if s]
        if not rows:
            self.say("Pick a clip in the list first.")
            return
        if len(ready) < 2:
            self.say("Add another song first.")
            return
        if self.running:
            return
        self.stop_preview()
        for r in rows:
            r.song, r.part, r.pinned = random.choice([p for p in ready if p != r.song]), None, True
        self._cut(rows)
        self.refresh()

    def remove(self):
        if self.running:
            return
        self.stop_preview()
        songs = [list(self.songs)[int(i)] for i in self.song_tree.selection()]
        gone = self._picked()
        self.rows = [r for r in self.rows if r not in gone]
        for p in songs:
            del self.songs[p]
        orphans = [r for r in self.rows if r.song in songs]
        for r in orphans:
            r.song, r.part, r.pinned = None, None, False
        self._match(orphans)
        self.refresh()

    def clear(self):
        if self.running or not (self.rows or self.songs):
            return
        if messagebox.askyesno(APP_NAME, "Remove all songs and clips from the batch?", parent=self.win):
            self.stop_preview()
            self.rows, self.songs = [], {}
            self.refresh()

    # ---------------------------------------------------------------- lists
    def say(self, text, color=MUTED):
        self.msg.configure(text=text, foreground=color)

    def _values(self, r):
        base = (os.path.basename(r.clip.info.path), fmt_time(r.length)[:-2])
        if not r.song:
            return base + (("listening…" if self.songs else "drop a song in"), "", "", r.status)
        start, hit, is_drop, _ = r.part
        song = self.songs[r.song]
        if song["duration"] < r.length - 0.05:
            part = "whole song, repeating"
        else:
            part = f"{fmt_time(start)[:-2]} – {fmt_time(start + r.length)[:-2]}"
        at = fmt_time(hit - start)[:-2] if is_drop else "no drop here"
        return base + (os.path.basename(r.song), part, at, r.status)

    def refresh(self):
        def fill(tree, values):
            keep = [i for i in tree.selection() if int(i) < len(values)] if \
                len(tree.get_children()) == len(values) else []
            tree.delete(*tree.get_children())
            for i, v in enumerate(values):
                tree.insert("", "end", iid=str(i), values=v)
            tree.selection_set(keep)
        songs = []
        for p, s in self.songs.items():
            drops = sum(1 for x in s["points"] if x[2]) if s else 0
            songs.append((os.path.basename(p), fmt_time(s["duration"])[:-2] if s else "",
                          "listening…" if not s else str(drops) if drops else "no clear drop",
                          f"{sum(1 for r in self.rows if r.song == p)}×" if s else ""))
        fill(self.song_tree, songs)
        fill(self.tree, [self._values(r) for r in self.rows])
        if self.adding > 0:
            self.say(f"Reading {self.adding} file{'s' if self.adding > 1 else ''}…", ACCENT)
        elif not self.rows and not self.songs:
            self.say("Drop songs and clips anywhere in this window." if HAS_DND else "Add songs and clips to start.")
        elif not self.songs:
            self.say("Now add at least one song.")
        elif not self.rows:
            self.say("Now add some clips.")
        else:
            self.say(f"{len(self.rows)} clip{'s' if len(self.rows) > 1 else ''}, "
                     f"{len(self.songs)} song{'s' if len(self.songs) > 1 else ''}.")

    # ---------------------------------------------------------------- preview
    def _S(self):
        return dict(aspect=self.shape_var.get(), crop_pos=50.0, encoder=self.app.enc_var.get())

    def toggle_preview(self, restart=False):
        was = self.player
        self.stop_preview()
        if was and not restart:
            return
        rows = self._picked() or self.rows[:1]
        if not rows or not rows[0].song:
            self.say("Add a clip and a song first.")
            return
        r = rows[0]
        self.tree.selection_set(str(self.rows.index(r)))
        self.app.stop_play()
        info, d = r.clip.info, r.length
        crop = crop_box(info, self._S())
        iw, ih = crop[:2] if crop else (info.width, info.height)
        k = min(400 / iw, 225 / ih)
        w, h = even(iw * k), even(ih * k)
        fps = max(5.0, min(info.fps, Player.COLLAGE_FPS))
        vf = f"crop={crop[0]}:{crop[1]}:{crop[2]}:{crop[3]}," if crop else ""
        v = [self.app.ffmpeg, "-v", "error", "-ss", f"{r.clip.start:.4f}", "-i", info.path, "-t", f"{d:.4f}",
             "-an", "-vf", f"{vf}fps={fps:g},scale={w}:{h}", "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]
        args, g = batch_audio(info, r.clip, r.song, self.songs[r.song], r.part[0],
                              BATCH_SOUNDS[self.keep_var.get()])
        a = [self.app.ffmpeg, "-v", "error"] + args + ["-filter_complex", g, "-map", "[a]", "-ac", "2",
                                                      "-ar", str(Player.SR), "-f", "s16le", "-"]
        fake = VideoInfo(fps=info.fps, has_audio=True, has_video=True, path=info.path)
        self.player = Player(self.app.ffmpeg, fake, 0.0, d, w, h, True, (v, a))
        self.player.start()
        self.play_btn.configure(text="❚❚  Stop")
        if not HAS_SD:
            self.say("No sound in previews: sounddevice isn't installed.")

    def stop_preview(self):
        if self.player:
            self.player.stop()
            self.player = None
            self.play_btn.configure(text="▶  Preview")

    def _poll(self):
        p = self.player
        if p is not None:
            f = p.take()
            if f is not None:
                self._img = ImageTk.PhotoImage(Image.frombytes("RGB", (p.w, p.h), f[1]))
                self.view_lbl.configure(image=self._img, text="")
            if p.done:
                self.stop_preview()
        self.win.after(15, self._poll)

    # ---------------------------------------------------------------- export
    def export(self):
        app = self.app
        if self.running:
            app.export()  # cancels while something is exporting
            return
        if app.exporting:
            messagebox.showinfo(APP_NAME, "Wait for the current export to finish first.", parent=self.win)
            return
        if self.adding > 0:
            self.say("Still reading files. Try again in a moment.", ACCENT)
            return
        rows = [r for r in self.rows if r.song]
        if not rows:
            self.say("Add at least one clip and one song first.", ACCENT)
            return
        folder = filedialog.askdirectory(parent=self.win, title="Choose a folder for the finished videos",
                                         initialdir=app.cfg.get("batch_dir") or app.cfg.get("export_dir") or None)
        if not folder:
            return
        self.stop_preview()
        app.stop_play()
        app.cfg.update(batch_dir=folder, batch_lead=self.lead_var.get(), batch_sound=self.keep_var.get(),
                       batch_shape=self.shape_var.get())
        app._save_cfg()
        S, keep, used, jobs = self._S(), BATCH_SOUNDS[self.keep_var.get()], set(), []

        def stem(p):
            return os.path.splitext(os.path.basename(p))[0][:60].strip(" .")
        for r in rows:
            base, i = os.path.join(folder, f"{stem(r.clip.info.path)} - {stem(r.song)}"), 1
            out = base + ".mp4"
            while os.path.normcase(out) in used or os.path.exists(out):  # never overwrite anything
                i += 1
                out = f"{base} ({i}).mp4"
            used.add(os.path.normcase(out))
            r.status = "waiting"
            jobs.append((r, r.clip, r.song, self.songs[r.song], r.part[0], out))
        for r in self.rows:
            if not r.song:
                r.status = ""
        self.refresh()
        self.running = app.exporting = True
        app.export_cancel = False
        self.go_btn.configure(text="Cancel")
        app.export_btn.configure(text="Cancel export")
        app.status_lbl.configure(text="Batch export running…")
        threading.Thread(target=self._run, args=(jobs, S, keep), daemon=True).start()

    def _set_status(self, r, text):
        r.status = text
        if r in self.rows:
            i = str(self.rows.index(r))
            if self.tree.exists(i):
                self.tree.set(i, "st", text)
                self.tree.see(i)

    def _run(self, jobs, S, keep):
        app, good, errors = self.app, [], []
        for k, (r, clip, path, song, start, out) in enumerate(jobs):
            if app.export_cancel:
                break
            app.ui(lambda r=r: self._set_status(r, "exporting…"))

            def progress(v, k=k):
                self.prog["value"] = (k + v) / len(jobs) * 1000
            ok, err = False, ""
            try:
                st = plan_batch(app.ffmpeg, clip, path, song, start, S, keep, out, app.hw)
                ok, err = app._run_steps([st], progress)
                if not ok and st["hw"] and not app.export_cancel:
                    st = plan_batch(app.ffmpeg, clip, path, song, start, dict(S, encoder="CPU (x264)"),
                                    keep, out, app.hw)
                    ok, err = app._run_steps([st], progress)
            except Exception as ex:
                err = str(ex)
            if ok:
                good.append(out)
            else:
                try:
                    os.remove(out)  # the name was free, so this is our own partial file
                except OSError:
                    pass
                if not app.export_cancel:  # one bad file doesn't stop the rest
                    errors.append(f"{os.path.basename(clip.info.path)}: {(err or 'unknown error').strip()[-200:]}")
            text = "done" if ok else "" if app.export_cancel else "failed"
            app.ui(lambda r=r, t=text: self._set_status(r, t))
        app.ui(lambda: self._finished(good, errors, len(jobs)))

    def _finished(self, good, errors, total):
        app = self.app
        cancelled = app.export_cancel
        self.running = app.exporting = False
        self.go_btn.configure(text="Export all…")
        app.export_btn.configure(text="Export…")
        self.prog["value"] = 0 if cancelled else 1000
        for r in self.rows:
            if r.status == "waiting":
                r.status = ""
        self.refresh()
        text = f"{'Cancelled. ' if cancelled else ''}{len(good)} of {total} videos saved."
        self.say(text, ACCENT)
        app.status_lbl.configure(text="Batch: " + text)
        parent = self.win if self.win.winfo_viewable() else app.root
        if errors:
            messagebox.showerror(APP_NAME, text + "\n\n" + "\n\n".join(errors[:5]), parent=parent)
        elif good and not cancelled and messagebox.askyesno(
                APP_NAME, text + "\n\nShow them in their folder?", parent=parent):
            app._reveal(good[0])


def main():
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
    root = TkinterDnD.Tk() if HAS_DND else tk.Tk()
    ClipperApp(root, sys.argv[1:])
    root.mainloop()


if __name__ == "__main__":
    main()
