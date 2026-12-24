# Clipper

A simple video clipper for Windows, written in Python with ffmpeg.

- Cut on a zoomable timeline with thumbnails and waveform
- Join clips from several videos, or show them all at once in a looping collage
- Put a song over the result, cut to its best part
- Batch mode: random songs under many clips, cut to the songs' drops
- Export MP4, WebM, GIF, MP3, image frames, or a lossless fast copy

## Run it

Install [Python 3.9+](https://www.python.org/downloads/), [download this repo as a ZIP](https://github.com/kefirman9000/clipper/archive/refs/heads/main.zip),
unzip it and double-click `Clipper.bat`. The first run installs what it needs.
[README.txt](README.txt) explains every feature.

## Updates

Clipper checks `version.json` on `main` once a day and offers newer versions. To release one:

```
python tools/release.py 2.2.0 "- What's new"
git commit -am "Release 2.2.0"
git push
```

A new program file must be listed under `files` in `version.json` to reach existing copies.
