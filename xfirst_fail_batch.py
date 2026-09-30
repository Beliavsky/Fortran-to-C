"""Run xf2c.py over a tree of .f90 files and stop at the first compile failure."""

from __future__ import annotations

import argparse
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path


def _parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run xf2c.py on .f90 files and stop at the first failure."
    )
    parser.add_argument(
        "root",
        nargs="?",
        default="",
        help="Root directory to search recursively for .f90 files.",
    )
    parser.add_argument(
        "--file-list",
        default="",
        help="Text file listing .f90 files to process in order. If given, recursive search is skipped.",
    )
    parser.add_argument(
        "--xf2c",
        default="xf2c.py",
        help="Path to xf2c.py. Default: xf2c.py",
    )
    parser.add_argument(
        "--python",
        dest="python_cmd",
        default=sys.executable,
        help="Python executable used to invoke xf2c.py.",
    )
    parser.add_argument(
        "--opts",
        default="--compile",
        help="Extra options passed to xf2c.py. Default: '--compile'.",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Process at most this many .f90 files.",
    )
    parser.add_argument(
        "--match",
        default="*.f90",
        help="Glob pattern used under the root. Default: '*.f90'.",
    )
    parser.add_argument(
        "--show-pass-output",
        action="store_true",
        help="Print stdout/stderr for successful runs too.",
    )
    parser.add_argument(
        "--max-failures",
        type=int,
        default=1,
        help="Stop after this many xf2c failures. Default: 1. Use 0 to never stop because of failures.",
    )
    parser.add_argument(
        "--no-gfortran-check",
        action="store_true",
        help="Skip the default 'gfortran -c' precheck and run xf2c.py on every file.",
    )
    return parser.parse_args()


def _render_output(text: str) -> str:
    return text.rstrip("\n")


def _load_sources(args: argparse.Namespace) -> list[Path]:
    if args.file_list:
        file_list = Path(args.file_list)
        if not file_list.is_file():
            raise FileNotFoundError(f"{file_list} not found")
        base = file_list.parent
        sources: list[Path] = []
        for raw in file_list.read_text(encoding="utf-8", errors="replace").splitlines():
            line = raw.strip()
            if not line or line.lstrip().startswith("#"):
                continue
            src = Path(line)
            if not src.is_absolute():
                src = (base / src).resolve()
            sources.append(src)
        return sources

    root = Path(args.root)
    if not root.is_dir():
        raise NotADirectoryError(f"root directory not found: {root}")
    return [p for p in sorted(root.rglob(args.match)) if p.is_file() and p.suffix.lower() == ".f90"]


def _gfortran_compiles(src: Path) -> tuple[bool, str, str]:
    fd, obj_name = tempfile.mkstemp(prefix="__xfirst_fail_", suffix=".o")
    obj_path = Path(obj_name)
    os.close(fd)
    try:
        proc = subprocess.run(
            ["gfortran", "-c", str(src), "-o", str(obj_path)],
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        try:
            obj_path.unlink()
        except OSError:
            pass
    return proc.returncode == 0, proc.stdout or "", proc.stderr or ""


def main() -> int:
    args = _parse_args()
    xf2c_path = Path(args.xf2c)
    if not xf2c_path.is_file():
        print(f"[ERROR] xf2c.py not found: {xf2c_path}", file=sys.stderr)
        return 1

    try:
        files = _load_sources(args)
    except (FileNotFoundError, NotADirectoryError) as exc:
        print(f"[ERROR] {exc}", file=sys.stderr)
        return 1
    if args.limit is not None:
        if args.limit < 0:
            print("[ERROR] --limit must be nonnegative.", file=sys.stderr)
            return 1
        files = files[: args.limit]
    if args.max_failures < 0:
        print("[ERROR] --max-failures must be nonnegative.", file=sys.stderr)
        return 1
    if not files:
        if args.file_list:
            print(f"[ERROR] no .f90 files found in {args.file_list}", file=sys.stderr)
        else:
            print(f"[ERROR] no .f90 files found under {args.root}", file=sys.stderr)
        return 1

    xf2c_opts = shlex.split(args.opts)
    total = 0
    num_failed = 0
    failed_sources: list[Path] = []
    for src in files:
        total += 1
        print("------------------------------------------------------------")
        print(f"[{total}] {src}")
        if not args.no_gfortran_check:
            ok_gfortran, gf_stdout, gf_stderr = _gfortran_compiles(src)
            if not ok_gfortran:
                print("[SKIP] gfortran -c failed")
                if gf_stdout:
                    print("--- gfortran stdout ---")
                    print(_render_output(gf_stdout))
                if gf_stderr:
                    print("--- gfortran stderr ---")
                    print(_render_output(gf_stderr))
                continue
        cmd = [args.python_cmd, str(xf2c_path), str(src), *xf2c_opts]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if args.show_pass_output and proc.stdout:
            print(_render_output(proc.stdout))
        if args.show_pass_output and proc.stderr:
            print(_render_output(proc.stderr), file=sys.stderr)
        if proc.returncode == 0:
            print("[PASS]")
            continue

        print(f"[FAIL] exit {proc.returncode}")
        if proc.stdout:
            print("--- stdout ---")
            print(_render_output(proc.stdout))
        if proc.stderr:
            print("--- stderr ---")
            print(_render_output(proc.stderr))
        num_failed += 1
        failed_sources.append(src)
        if args.max_failures != 0 and num_failed >= args.max_failures:
            print("------------------------------------------------------------")
            print(f"Stopped after {num_failed} failure(s).")
            for i, failed_src in enumerate(failed_sources, start=1):
                print(f"Failure {i}: {failed_src}")
            return proc.returncode or 1

    print("============================================================")
    if num_failed == 0:
        print(f"All {total} file(s) passed.")
    else:
        print(f"Completed {total} file(s) with {num_failed} failure(s).")
        for i, failed_src in enumerate(failed_sources, start=1):
            print(f"Failure {i}: {failed_src}")
    print("============================================================")
    return 0 if num_failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
