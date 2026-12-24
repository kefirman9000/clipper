@echo off
setlocal
cd /d "%~dp0"
set PY=
where py >nul 2>nul && set PY=py
if not defined PY where python >nul 2>nul && set PY=python
if not defined PY (
  echo Python 3 is not installed. Get it from https://www.python.org/downloads/
  echo ^(tick "Add python.exe to PATH" during setup^), then run this again.
  pause
  exit /b 1
)
%PY% -c "import PIL, imageio_ffmpeg, numpy, sounddevice, tkinterdnd2" >nul 2>nul
if errorlevel 1 (
  echo Installing what Clipper needs ^(one time^): Pillow, ffmpeg, numpy, sounddevice, drag-and-drop...
  %PY% -m pip install --disable-pip-version-check -r requirements.txt
  if errorlevel 1 ( pause & exit /b 1 )
)
start "" %PY%w "%~dp0clipper.pyw" %*
