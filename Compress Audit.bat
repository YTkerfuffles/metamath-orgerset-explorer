@echo off
setlocal
if "%~1"=="" (
  echo Drag your audit JSON file onto this Compress Audit.bat file.
  echo The compressed .json.gz file will appear beside the original.
  pause
  exit /b 1
)
python "%~dp0compress_audit.py" "%~f1"
if errorlevel 1 (
  echo.
  echo Compression failed. Check the message above.
  pause
  exit /b 1
)
echo.
echo Upload the .json.gz file beside its matching database in the repository root.
pause
