@echo off
setlocal enableextensions enabledelayedexpansion

rem ------------------------------------------------------------------
rem Regression runner for xf2c.py (Fortran -> C transpiler)
rem
rem Usage:
rem   xf2c.bat
rem   xf2c.bat file1.f90 file2.f90
rem   xf2c.bat --limit 5
rem   xf2c.bat --limit 5 file1.f90 file2.f90
rem
rem Notes:
rem - Expects xf2c.py in the current directory.
rem - For --run-both, xf2c.py invokes: gfortran + gcc.
rem - Edit OPTS below if you want less output (e.g. remove --tee).
rem - Default file list comes from fortran_files.txt.
rem - Command-line file arguments override fortran_files.txt.
rem ------------------------------------------------------------------

set "PY=python"
set "XF2C=xf2c.py"
set "FILELIST=fortran_files.txt"
set "OPTS=--run-both --tee"
set "LIMIT="
set "ARG_FILES="

if not exist "%XF2C%" (
  echo [ERROR] %XF2C% not found in current directory.
  exit /b 1
)

set /a TOTAL=0
set /a PASS=0
set /a FAIL=0
set /a SKIP=0
set "FAILED_LIST="

call :parse_args %*
if errorlevel 1 exit /b 1

if not "%ARG_FILES%"=="" goto :run_args

if not exist "%FILELIST%" (
  echo [ERROR] %FILELIST% not found in current directory.
  exit /b 1
)

for /f "usebackq delims=" %%F in ("%FILELIST%") do (
  set "LINE=%%F"
  if defined LINE if not "!LINE:~0,1!"=="#" call :maybe_run "%%F"
)
goto :summary

:run_args
for %%F in (%ARG_FILES%) do call :maybe_run "%%~F"

:summary

echo ============================================================
echo TOTAL=%TOTAL% PASS=%PASS% FAIL=%FAIL% SKIP=%SKIP%
if %FAIL% gtr 0 (
  echo FAILED .f90 FILES:
  for %%A in (!FAILED_LIST!) do echo   %%A
)
echo ============================================================

exit /b %FAIL%

:parse_args
if "%~1"=="" goto :eof
if /i "%~1"=="--limit" (
  if "%~2"=="" (
    echo [ERROR] --limit requires an integer argument.
    exit /b 1
  )
  set "LIMIT=%~2"
  shift
  shift
  goto :parse_args
)
set "ARG_FILES=%ARG_FILES% "%~1""
shift
goto :parse_args

:maybe_run
if not "%LIMIT%"=="" (
  if !TOTAL! geq !LIMIT! goto :eof
)
call :run %*
goto :eof

:run
set "SRC=%~1"

if not exist "%SRC%" (
  echo ------------------------------------------------------------
  echo [SKIP] %SRC% not found
  set /a SKIP+=1
  goto :eof
)

set /a TOTAL+=1
echo ------------------------------------------------------------
echo [TEST] %SRC%
type %SRC%
echo.
%PY% "%XF2C%" "%SRC%" %OPTS%
set "RC=!ERRORLEVEL!"

if "!RC!"=="0" (
  echo [PASS] %SRC%
  set /a PASS+=1
) else (
  echo [FAIL] %SRC% ^(exit !RC!^)
  set /a FAIL+=1
  set "FAILED_LIST=!FAILED_LIST! %SRC%"
)

echo.
goto :eof
