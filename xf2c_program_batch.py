"""Batch-run xf2c over complete Fortran programs.

The default input is one or more `*_files.txt` manifests, each containing one
Fortran source path per line in the order needed to build the original program
with gfortran. The runner can also consume the multi-program list written by
`xmake_to_list.py`, or derive those program lists directly from a Makefile.
"""

from __future__ import annotations

import argparse
import glob
import importlib.util
import json
import os
import shlex
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path


@dataclass
class ProgramCase:
    label: str
    base_dir: Path
    sources: list[str]


def _parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run xf2c.py over complete Fortran programs described by source-list manifests."
    )
    parser.add_argument(
        "manifests",
        nargs="*",
        help="Manifest files to process. If omitted, --manifest-glob is used from --root.",
    )
    parser.add_argument(
        "--root",
        default=".",
        help="Root directory containing the manifest files. Default: current directory.",
    )
    parser.add_argument(
        "--manifest-glob",
        default="*_files.txt",
        help="Glob used under --root when no manifest files are given.",
    )
    parser.add_argument(
        "--program-list",
        help=(
            "Multi-program source list, such as the output of xmake_to_list.py. "
            "Each non-comment line is one complete program; an optional 'dir: PATH' "
            "line sets the base directory."
        ),
    )
    parser.add_argument(
        "--makefile",
        help=(
            "GNU-style Makefile to scan with ../xmake_to_list.py, then run each "
            "inferred complete program."
        ),
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=None,
        help="Process at most this many manifests.",
    )
    parser.add_argument(
        "--skip",
        type=int,
        default=0,
        help="Skip the first N manifests/programs before doing any build or transpile work.",
    )
    parser.add_argument(
        "--max-fail",
        type=int,
        default=None,
        help="Stop after this many complete programs fail.",
    )
    parser.add_argument(
        "--xf2c",
        default="xf2c.py",
        help="Path to xf2c.py.",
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
        "--show-fail-output",
        dest="show_fail_output",
        action="store_true",
        default=True,
        help="Print captured stdout/stderr for failed manifests. Default: on.",
    )
    parser.add_argument(
        "--no-fail-output",
        dest="show_fail_output",
        action="store_false",
        help="Hide captured stdout/stderr for failed manifests.",
    )
    parser.add_argument(
        "--keep-source",
        action="store_true",
        help="Keep generated combined Fortran source files and print their paths.",
    )
    return parser.parse_args()


def _resolve_manifests(args: argparse.Namespace) -> list[Path]:
    if args.manifests:
        return [Path(p) for p in args.manifests]
    root = Path(args.root)
    return [Path(p) for p in sorted(glob.glob(str(root / args.manifest_glob)))]


def _read_manifest_sources(path: Path) -> list[str]:
    return [
        line.strip()
        for line in path.read_text(encoding="utf-8", errors="replace").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]


def _read_program_list(path: Path) -> list[ProgramCase]:
    base_dir = path.parent
    cases: list[ProgramCase] = []
    for lineno, raw in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.lower().startswith("dir:"):
            new_base = Path(line.split(":", 1)[1].strip())
            base_dir = new_base if new_base.is_absolute() else (path.parent / new_base).resolve()
            continue
        sources = line.split()
        if not sources:
            continue
        if any(src == "..." for src in sources):
            raise ValueError(f"{path}:{lineno}: display-only ellipsis is not valid in a program list")
        target = Path(sources[-1]).name
        cases.append(ProgramCase(f"{path.name}:{lineno}:{target}", base_dir, sources))
    return cases


def _load_make_to_list_module():
    # (In this directory; in the older layout, it was in the parent.)
    here = Path(__file__).resolve().parent
    module_path = here / "xmake_to_list.py"
    if not module_path.is_file():
        module_path = here.parent / "xmake_to_list.py"
    if not module_path.is_file():
        raise FileNotFoundError(f"Makefile parser not found: {module_path}")
    spec = importlib.util.spec_from_file_location("xmake_to_list", module_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"could not load Makefile parser: {module_path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _cases_from_makefile(makefile: Path) -> list[ProgramCase]:
    module = _load_make_to_list_module()
    programs, missing = module.build_program_lists(makefile)
    cases = [ProgramCase(target, makefile.parent, sources) for target, sources in programs]
    if missing:
        print(f"[INFO] Makefile targets without inferred source lists: {len(missing)}")
    return cases


def _resolve_cases(args: argparse.Namespace) -> list[ProgramCase]:
    if args.makefile and args.program_list:
        raise ValueError("use only one of --makefile or --program-list")
    if args.makefile and args.manifests:
        raise ValueError("positional manifests cannot be combined with --makefile")
    if args.program_list and args.manifests:
        raise ValueError("positional manifests cannot be combined with --program-list")

    if args.makefile:
        makefile = Path(args.makefile).resolve()
        if not makefile.is_file():
            raise FileNotFoundError(f"makefile not found: {makefile}")
        return _cases_from_makefile(makefile)

    if args.program_list:
        program_list = Path(args.program_list).resolve()
        if not program_list.is_file():
            raise FileNotFoundError(f"program list not found: {program_list}")
        return _read_program_list(program_list)

    cases: list[ProgramCase] = []
    for manifest in _resolve_manifests(args):
        cases.append(ProgramCase(manifest.name, manifest.parent, _read_manifest_sources(manifest)))
    return cases


def _source_path(base_dir: Path, source: str) -> Path:
    path = Path(source)
    return path if path.is_absolute() else base_dir / path


def _safe_stem(label: str) -> str:
    stem = Path(label).stem
    safe = "".join(ch if ch.isalnum() or ch in "._-" else "_" for ch in stem)
    return safe or "program"


def _write_combined_source(case: ProgramCase) -> Path:
    parts: list[str] = []
    for src in case.sources:
        src_path = _source_path(case.base_dir, src)
        text = src_path.read_text(encoding="utf-8", errors="replace")
        parts.append(f"! xf2c_program_batch source: {src_path.name}\n{text.rstrip()}\n")
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        suffix=".f90",
        prefix=f"{_safe_stem(case.label)}_xf2c_",
        dir=case.base_dir,
        delete=False,
    ) as tmp:
        tmp.write("\n".join(parts))
        return Path(tmp.name)


def _format_seconds(value: float) -> str:
    return f"{value:.2f}s"


def main() -> int:
    args = _parse_args()
    try:
        cases = _resolve_cases(args)
    except (OSError, ValueError, ImportError) as exc:
        print(f"[ERROR] {exc}", file=sys.stderr)
        return 1
    if args.skip < 0:
        print("[ERROR] --skip must be nonnegative.", file=sys.stderr)
        return 1
    if args.limit is not None:
        if args.limit < 0:
            print("[ERROR] --limit must be nonnegative.", file=sys.stderr)
            return 1
        cases = cases[: args.limit]
    if args.max_fail is not None and args.max_fail <= 0:
        print("[ERROR] --max-fail must be positive.", file=sys.stderr)
        return 1
    skipped_by_option = min(args.skip, len(cases))
    if skipped_by_option:
        cases = cases[skipped_by_option:]
    if not cases:
        print(f"[SKIP] skipped {skipped_by_option} program(s) by --skip")
        print("============================================================")
        print(f"TOTAL=0 PASS=0 FAIL=0 SKIP={skipped_by_option} FORTRAN_FAIL=0 COMBINED_FORTRAN_FAIL=0")
        print("Total time: 0.00s")
        print("Time compiling Fortran: 0.00s")
        print("Time transpiling: 0.00s")
        print("Time compiling C: 0.00s")
        print("============================================================")
        return 0

    xf2c_path = Path(args.xf2c)
    if not xf2c_path.is_file():
        print(f"[ERROR] {xf2c_path} not found.", file=sys.stderr)
        return 1
    xf2c_path = xf2c_path.resolve()

    opts = shlex.split(args.opts)
    total = 0
    passed = 0
    failed = 0
    fortran_failed = 0
    combined_fortran_failed = 0
    skipped = skipped_by_option
    failed_list: list[str] = []
    fortran_failed_list: list[str] = []
    combined_fortran_failed_list: list[str] = []
    total_start = time.perf_counter()
    total_compile_fortran = 0.0
    total_transpile = 0.0
    total_compile_c = 0.0

    if skipped_by_option:
        print(f"[SKIP] skipped {skipped_by_option} program(s) by --skip")

    for case in cases:
        print("------------------------------------------------------------")
        print(f"[PROGRAM] {case.label}")
        if not case.sources:
            print(f"[SKIP] empty program list: {case.label}")
            skipped += 1
            continue

        target = _source_path(case.base_dir, case.sources[-1])
        total += 1
        print(f"[TARGET] {target.name}")
        compile_cmd = "gfortran " + " ".join(Path(src).name for src in case.sources)
        print(f"[BUILD] {compile_cmd}")
        combined_path: Path | None = None
        timings_path: Path | None = None
        f_exe = case.base_dir / f"__xf2c_program_batch_{_safe_stem(case.label)}.exe"
        combined_exe = case.base_dir / f"__xf2c_program_batch_{_safe_stem(case.label)}_combined.exe"
        try:
            t_compile_fortran = time.perf_counter()
            f_proc = subprocess.run(
                ["gfortran", *case.sources, "-o", f_exe.name],
                cwd=case.base_dir,
                capture_output=True,
                text=True,
                check=False,
            )
            total_compile_fortran += time.perf_counter() - t_compile_fortran
            if f_proc.returncode != 0:
                print(f"[FORTRAN FAIL] {case.label} (exit {f_proc.returncode})")
                fortran_failed += 1
                fortran_failed_list.append(case.label)
                if args.show_fail_output:
                    if f_proc.stdout:
                        print(f_proc.stdout, end="" if f_proc.stdout.endswith("\n") else "\n")
                    if f_proc.stderr:
                        print(f_proc.stderr, end="" if f_proc.stderr.endswith("\n") else "\n", file=sys.stderr)
                proc = None
                print()
                continue
            print(f"[FORTRAN PASS] {case.label}")
            combined_path = _write_combined_source(case)
            t_compile_fortran = time.perf_counter()
            combined_proc = subprocess.run(
                ["gfortran", str(combined_path), "-o", combined_exe.name],
                cwd=case.base_dir,
                capture_output=True,
                text=True,
                check=False,
            )
            total_compile_fortran += time.perf_counter() - t_compile_fortran
            if combined_proc.returncode != 0:
                print(f"[COMBINED FORTRAN FAIL] {case.label} (exit {combined_proc.returncode})")
                combined_fortran_failed += 1
                combined_fortran_failed_list.append(case.label)
                if args.show_fail_output:
                    if combined_proc.stdout:
                        print(combined_proc.stdout, end="" if combined_proc.stdout.endswith("\n") else "\n")
                    if combined_proc.stderr:
                        print(combined_proc.stderr, end="" if combined_proc.stderr.endswith("\n") else "\n", file=sys.stderr)
                proc = None
                print()
                continue
            print(f"[COMBINED FORTRAN PASS] {case.label}")
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                suffix=".json",
                prefix=f"{_safe_stem(case.label)}_xf2c_timings_",
                dir=case.base_dir,
                delete=False,
            ) as tmp_json:
                timings_path = Path(tmp_json.name)
            env = dict(os.environ)
            env["XF2C_TIMINGS_JSON"] = str(timings_path)
            cmd = [args.python_cmd, str(xf2c_path), str(combined_path), *opts]
            proc = subprocess.run(
                cmd,
                cwd=case.base_dir,
                capture_output=True,
                text=True,
                check=False,
                env=env,
            )
            if timings_path.is_file():
                try:
                    phase_data = json.loads(timings_path.read_text(encoding="utf-8"))
                    total_transpile += float(phase_data.get("transpile", 0.0) or 0.0)
                    total_compile_c += float(phase_data.get("compile_c", 0.0) or 0.0)
                except (OSError, ValueError, TypeError):
                    pass
        finally:
            if combined_path is not None and args.keep_source:
                print(f"[KEEP] combined source: {combined_path}")
            elif combined_path is not None:
                try:
                    combined_path.unlink()
                except OSError:
                    pass
            if timings_path is not None:
                try:
                    timings_path.unlink()
                except OSError:
                    pass
            try:
                if f_exe.exists():
                    f_exe.unlink()
            except OSError:
                pass
            try:
                if combined_exe.exists():
                    combined_exe.unlink()
            except OSError:
                pass
        if proc is None:
            pass
        elif proc.returncode == 0:
            print(f"[PASS] {case.label}")
            passed += 1
        else:
            print(f"[FAIL] {case.label} (exit {proc.returncode})")
            failed += 1
            failed_list.append(case.label)
            if args.show_fail_output:
                if proc.stdout:
                    print(proc.stdout, end="" if proc.stdout.endswith("\n") else "\n")
                if proc.stderr:
                    print(proc.stderr, end="" if proc.stderr.endswith("\n") else "\n", file=sys.stderr)
        print()
        if args.max_fail is not None and failed >= args.max_fail:
            print(f"[STOP] reached --max-fail {args.max_fail}")
            break

    print("============================================================")
    print(
        f"TOTAL={total} PASS={passed} FAIL={failed} SKIP={skipped} "
        f"FORTRAN_FAIL={fortran_failed} COMBINED_FORTRAN_FAIL={combined_fortran_failed}"
    )
    total_elapsed = time.perf_counter() - total_start
    print(f"Total time: {_format_seconds(total_elapsed)}")
    print(f"Time compiling Fortran: {_format_seconds(total_compile_fortran)}")
    print(f"Time transpiling: {_format_seconds(total_transpile)}")
    print(f"Time compiling C: {_format_seconds(total_compile_c)}")
    if failed_list:
        print("FAILED F2C/C BUILDS:")
        for name in failed_list:
            print(f"  {name}")
    if fortran_failed_list:
        print("FAILED FORTRAN BUILDS:")
        for name in fortran_failed_list:
            print(f"  {name}")
    if combined_fortran_failed_list:
        print("FAILED COMBINED FORTRAN BUILDS:")
        for name in combined_fortran_failed_list:
            print(f"  {name}")
    print("============================================================")
    return failed + fortran_failed + combined_fortran_failed


if __name__ == "__main__":
    raise SystemExit(main())
