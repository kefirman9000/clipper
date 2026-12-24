@echo off
REM Optional: builds a standalone Clipper.exe (no Python needed to run it) into .\dist
cd /d "%~dp0"
set PY=py
where py >nul 2>nul || set PY=python
%PY% -m pip install --disable-pip-version-check -r requirements.txt pyinstaller
%PY% -m PyInstaller --noconfirm --onefile --windowed --name Clipper ^
  --collect-all imageio_ffmpeg --collect-all tkinterdnd2 --collect-all sounddevice clipper.pyw
echo.
echo Done: dist\Clipper.exe
pause
