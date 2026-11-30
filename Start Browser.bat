@echo off
cd /d "%~dp0"
python -B launch_browser.py
if errorlevel 1 (
  echo.
  echo The browser could not start. Check the message above.
  pause
)
