"""Run xf2c.py over a tree of .f90 files and stop at the first compile failure."""

from __future__ import annotations

import argparse
import shlex
import subprocess
import sys
from pathlib import Path


def _parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Recursively run xf2c.py on .f90 files and stop at the first failure."
    )
    parser.add_argument(
        "root",
        help="Root directory to search recursively for .f90 files.",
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
    return parser.parse_args()


def _render_output(text: str) -> str:
    return text.rstrip("\n")


def main() -> int:
    args = _parse_args()
    root = Path(args.root)
    xf2c_path = Path(args.xf2c)
    if not root.is_dir():
        print(f"[ERROR] root directory not found: {root}", file=sys.stderr)
        return 1
    if not xf2c_path.is_file():
        print(f"[ERROR] xf2c.py not found: {xf2c_path}", file=sys.stderr)
        return 1

    files = sorted(root.rglob(args.match))
    files = [p for p in files if p.is_file() and p.suffix.lower() == ".f90"]
    if args.limit is not None:
        if args.limit < 0:
            print("[ERROR] --limit must be nonnegative.", file=sys.stderr)
            return 1
        files = files[: args.limit]
    if not files:
        print(f"[ERROR] no .f90 files found under {root}", file=sys.stderr)
        return 1

    xf2c_opts = shlex.split(args.opts)
    total = 0
    for src in files:
        total += 1
        print("------------------------------------------------------------")
        print(f"[{total}] {src}")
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
        print("------------------------------------------------------------")
        print(f"First failing file: {src}")
        return proc.returncode or 1

    print("============================================================")
    print(f"All {total} file(s) passed.")
    print("============================================================")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
