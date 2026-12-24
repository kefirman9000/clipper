CLIPPER - simple video clipper
==============================

RUN
  Double-click Clipper.bat. The first time it runs, it installs what it needs
  (Pillow, ffmpeg, numpy, sounddevice, drag-and-drop). You need Python 3.9+
  from python.org.
  Optional: run build_exe.bat to make a standalone dist\Clipper.exe.
  You can also drag one or more videos onto Clipper.bat.

BASICS
  - Open a video: Open..., Ctrl+O, or drag a file onto the window.
  - Drag the yellow handles on the timeline to set the start and end, or
    type exact times into the Start and End boxes (e.g. 1:23.5).
  - Drag inside the selection to move it as a whole. Shift+drag draws a new one.
  - Click anywhere to put the playhead there, or drag along the ruler to scrub.
  - The blue waveform under the thumbnails shows the sound, so you can cut
    on a word or a beat.
  - Space plays the selection with sound. Tick Loop to repeat it.

TIMELINE ZOOM
  - The mouse wheel zooms around the mouse. There is also a zoom slider, the
    + / - buttons and keys, Fit (Ctrl+0) and Zoom to selection (Z).
  - When zoomed in, drag outside the selection to move the timeline. Dragging
    with the right or middle button works anywhere, and so do Shift+wheel and
    the scrollbar. Handles dragged past the edge keep the timeline moving.

YOUR VIDEO (several clips, from one or more videos)
  - "+ Add videos..." adds whole files to the "Your video" strip at the bottom.
    Videos dropped anywhere on the window are added the same way. The first
    video opens for trimming, and its selection becomes clip 1 when you add more.
  - Or open a video, set a selection and press A to add just that part.
  - In the strip: drag a clip to reorder, drag its edge to trim, Del removes
    it, Ctrl+Z undoes. The wheel zooms here too.
  - Click a clip to load it into the handles. If you change the handles, press
    U ("Update clip") to save them back into it.
  - "Play all" (Shift+Space) plays the clips in order, with a short pause
    between them that is not in the exported file.
  - "Source" picks which opened video is on the timeline.
  - On the Export tab, "What to export" offers:
      Current selection             just what's between the handles
      All clips, separate files     one file per clip, into a folder you pick
      All clips, joined into one    a single file with the clips back to back
      All clips, side by side       a collage, see below
  - Joined clips from different videos are matched to the shape of clip 1.
    "Different shapes" adds black bars or crops to fill. Fast copy can't join
    different videos or make a collage.

COLLAGE
  - Shows every clip at once, for example several angles of one scene. The
    clips are arranged automatically. The collage lasts as long as the longest
    video, and shorter clips repeat until then.
  - Collage shape: Auto fits the clips together with no bars or cropping, or
    pick 16:9, 9:16, 1:1 or 4:5.
  - Collage sound: all clips mixed, the longest clip, or one clip you choose.
    For several angles of the same scene, one clip usually sounds best.
  - "Play collage" previews it (up to the first 5 minutes).
  - Clips all start together. Trim their starts to line up the action.
  - For music, use the Music tab.

MUSIC (Music tab)
  Puts a song over whatever you export: the selection, the joined clips or
  the collage. Choose one, or drop a song on the window once a video is open.
  - Start: "Best part" finds the song's drop and leads into it. "Next part"
    tries the next best one. You can also type a time, like 1:05.
  - The clips' own sound can be replaced, kept quietly under the song or kept
    at full volume. "Remove audio" on the Export tab drops it, not the song.
  - Play, Play all and Play collage include the song.
  - It works with every format except GIF. Fast copy leaves the picture as it is.

BATCH: SONGS + CLIPS
  Click "Batch..." and drop songs, clips or whole folders onto
  that window, all mixed together. Clipper sorts them out. (Files dropped on
  the main window still go into your project.)
  - Every clip gets a random song. Songs are spread evenly, so none is used
    twice until all have been used once.
  - Clipper listens to each song for its drops: where the sound and bass jump
    and stay up. The clip gets the part around a drop. Songs without a clear
    drop use their fullest parts.
  - When a song is used more than once, each clip gets a different part. If
    the song has no more good parts, the best ones are used again.
  - "When the drop hits" sets where in the clip the drop lands.
  - Preview plays a clip with its song. "Different part" and "Different song"
    change the clips you picked, "Shuffle all" deals everything again.
  - Change a clip by hand and it keeps its song when you add more songs.
  - "Use clips from Your video" adds the trimmed clips from your project.
  - Export all saves one MP4 per clip, named "clip - song.mp4". Existing files
    are never overwritten. Whole H.264/HEVC clips keep their exact picture;
    trimmed, cropped or other clips are re-encoded at high quality.

EXPORT
  MP4 (H.264)          Plays everywhere. Frame-accurate. You can choose a
                       hardware encoder (NVIDIA / AMD / Intel) if your PC has
                       one; "Auto" uses it. If it fails, Clipper falls back to
                       the CPU.
  WebM (VP9)           Smaller web files. Slower to encode.
  GIF                  Silent loop with its own frame-rate setting.
  MP3                  Audio only.
  Frames (image sequence)
                       Every frame as a numbered picture (frame_000001.png ...)
                       in a new folder, plus audio.flac and clipper_frames.json
                       (frame rate, size, source). Pick PNG (lossless) or JPG
                       (smaller). Crop, speed, fades, mutes and resolution all
                       apply. With "All clips, separate files" each clip gets
                       its own folder.
  Original (fast copy) Lossless and fast. With "Exact cut (smart)" on, only
                       the frames before the first keyframe and after the last
                       one are re-encoded, plus the audio, so the cut is
                       frame-exact. This works on H.264 MP4/MOV files. Other
                       files snap to keyframes.

  Quality: High / Medium / Small file, or "Target file size". Pick a preset
  (10 MB for Discord, 25 MB for email, ...) or type any number of MB. Clipper
  aims just under that size and scales the video down if it has to. If the
  result lands over, it re-encodes once a little smaller.
  The yellow line above the Export button estimates the output size.

EDIT TAB (applies to MP4, WebM, GIF, MP3 and Frames; not fast copy)
  Crop to shape    9:16 for Shorts/TikTok/Reels, 1:1, 4:5 or 16:9. The
                   preview shows the crop, and the Crop position slider moves
                   it.
  Speed            0.25x to 4x. The audio keeps its pitch.
  Fade in/out      Video and audio fade together.
  Mute a part      Set the handles over the part, then click "Mute
                   selection" (or press M). Muted parts show red on the
                   waveform.

FRAMES -> VIDEO (rebuild)
  Click "Frames → Video…" and pick a frames folder, or drop the folder (or a
  .zip of it) onto the window or onto Clipper.bat. Clipper reads the frame
  rate and sound from clipper_frames.json, so a folder it exported rebuilds
  at the exact original timing with the sound back in. You can change the
  frame rate, sound file and quality before it builds the MP4. When it's
  done it offers to open the new video.
  - Edit the pictures freely in between. A frame you resize is fitted into
    the first frame's size. If you delete or add frames, the video gets
    shorter or longer and Clipper warns that the sound may drift.
  - Folders from other programs work too: any numbered PNG/JPG/BMP/TIFF/WebP
    pictures, sorted by number (shot 2 comes before shot 10). Without a
    clipper_frames.json, type the frame rate yourself.

KEYS
  Space play/pause   Shift+Space play all   I / O set start/end
  A add clip   U update clip   Del remove clip   Ctrl+Z undo clip change
  M mute selection   Z zoom to selection   + / - zoom   Ctrl+0 fit
  Left/Right step one frame (Shift = 1 second)   Home/End jump to start/end
  Ctrl+O open   Ctrl+E export

UPDATES
  Clipper looks for a new version on GitHub once a day and shows "Update to ..."
  at the bottom right. Nothing is installed until you click it and agree. Untick
  "Daily" to only check when you press the button. The files it replaces are
  kept in the "previous version" folder: to go back, copy them over the new ones.
  Clipper.exe can't update itself, so there the button opens the download page.

Clipper remembers your export settings, folders and window size.
If you prefer your own ffmpeg, put ffmpeg.exe next to clipper.pyw.
