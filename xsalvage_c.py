"""Salvage a C source file by iteratively removing functions with hard compile errors.

This tool compiles a C file with ``gcc -fsyntax-only``, attributes hard errors to
the enclosing function when possible, removes those function definitions, and
retries until the remaining file compiles or no more progress can be made.

It is intended as a debugging aid for large generated C files. It preserves
top-level declarations and writes both a salvaged C source and a report listing
removed functions. It does not guarantee semantic correctness of the remaining
code.
"""

import argparse
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, List, Optional


CONTROL_KEYWORDS = {
    "if",
    "for",
    "while",
    "switch",
    "return",
    "sizeof",
}


@dataclass
class CFunction:
    name: str
    start_line: int
    end_line: int


def _looks_like_function_signature(text: str) -> Optional[str]:
    s = text.strip()
    if not s or s.startswith("#"):
        return None
    if "(" not in s or ")" not in s:
        return None
    if s.endswith(";"):
        return None
    m = re.search(r"([A-Za-z_]\w*)\s*\(", s)
    if not m:
        return None
    name = m.group(1)
    if name in CONTROL_KEYWORDS:
        return None
    return name


def find_c_functions(text: str) -> List[CFunction]:
    lines = text.splitlines(keepends=True)
    funcs: List[CFunction] = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if "{" not in line:
            i += 1
            continue
        sig_lines: List[str] = []
        start = i
        j = i
        while j >= 0:
            cur = lines[j]
            sig_lines.insert(0, cur)
            if ";" in cur or "}" in cur or cur.strip().startswith("#"):
                break
            if "(" in cur:
                break
            j -= 1
        sig_text = "".join(sig_lines)
        name = _looks_like_function_signature(sig_text)
        if name is None:
            i += 1
            continue
        brace_depth = 0
        k = i
        seen_open = False
        while k < n:
            for ch in lines[k]:
                if ch == "{":
                    brace_depth += 1
                    seen_open = True
                elif ch == "}":
                    brace_depth -= 1
                    if seen_open and brace_depth == 0:
                        funcs.append(CFunction(name=name, start_line=j + 1, end_line=k + 1))
                        break
            else:
                k += 1
                continue
            break
        i = max(i + 1, k + 1)
    dedup: List[CFunction] = []
    seen = set()
    for fn in funcs:
        key = (fn.name, fn.start_line, fn.end_line)
        if key not in seen:
            seen.add(key)
            dedup.append(fn)
    return dedup


def compile_c(source: Path, compiler: str, cc_args: Iterable[str]) -> subprocess.CompletedProcess[str]:
    cmd = [compiler, "-fsyntax-only", *cc_args, source.name]
    return subprocess.run(
        cmd,
        cwd=source.parent,
        capture_output=True,
        text=True,
        check=False,
    )


def parse_error_functions(stderr: str) -> List[str]:
    current_func: Optional[str] = None
    bad_funcs: List[str] = []
    top_level_error = False
    for raw in stderr.splitlines():
        m_func = re.search(r"In function '([^']+)'", raw)
        if m_func:
            current_func = m_func.group(1)
            continue
        if "error:" in raw:
            if current_func is None:
                top_level_error = True
            else:
                bad_funcs.append(current_func)
    if top_level_error:
        bad_funcs.append("__TOP_LEVEL__")
    out: List[str] = []
    seen = set()
    for name in bad_funcs:
        if name not in seen:
            seen.add(name)
            out.append(name)
    return out


def remove_functions(text: str, funcs: List[CFunction], names: Iterable[str]) -> str:
    lines = text.splitlines(keepends=True)
    remove_names = set(names)
    kept: List[str] = []
    for idx, line in enumerate(lines, start=1):
        fn = next((f for f in funcs if f.start_line <= idx <= f.end_line and f.name in remove_names), None)
        if fn is None:
            kept.append(line)
        elif idx == fn.start_line:
            kept.append(f"/* xsalvage_c.py removed failing function {fn.name} */\n")
    return "".join(kept)


def default_output_path(source: Path) -> Path:
    return source.with_name(source.stem + "_salvaged.c")


def default_report_path(source: Path) -> Path:
    return source.with_name(source.stem + "_salvaged_removed.txt")


def main() -> int:
    parser = argparse.ArgumentParser(description="Iteratively remove failing C functions until the remaining file compiles.")
    parser.add_argument("source", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--compiler", default="gcc")
    parser.add_argument("--cc-arg", action="append", default=[])
    parser.add_argument("--max-rounds", type=int, default=50)
    args = parser.parse_args()

    source = args.source.resolve()
    if not source.exists():
        print(f"source not found: {source}", file=sys.stderr)
        return 2

    text = source.read_text(encoding="utf-8")
    removed: List[str] = []
    round_no = 0
    last_stderr = ""

    while round_no < args.max_rounds:
        round_no += 1
        funcs = find_c_functions(text)
        tmp_path = source.parent / "__xsalvage_tmp__.c"
        tmp_path.write_text(text, encoding="utf-8")
        try:
            proc = compile_c(source=tmp_path, compiler=args.compiler, cc_args=args.cc_arg)
        finally:
            if tmp_path.exists():
                tmp_path.unlink()
        last_stderr = proc.stderr
        if proc.returncode == 0:
            break
        bad_funcs = parse_error_functions(proc.stderr)
        if "__TOP_LEVEL__" in bad_funcs:
            print("top-level compile errors prevent function-only salvage", file=sys.stderr)
            break
        if not bad_funcs:
            print("could not attribute compile errors to functions", file=sys.stderr)
            break
        found = [fn.name for fn in funcs if fn.name in set(bad_funcs)]
        if not found:
            print("attributed failing functions not found in parsed source", file=sys.stderr)
            break
        text = remove_functions(text, funcs, found)
        for name in found:
            if name not in removed:
                removed.append(name)

    out_path = args.output.resolve() if args.output else default_output_path(source)
    report_path = args.report.resolve() if args.report else default_report_path(source)
    out_path.write_text(text, encoding="utf-8")
    report_lines = [
        f"source={source}",
        f"rounds={round_no}",
        f"removed_count={len(removed)}",
        "removed_functions:",
        *removed,
    ]
    if last_stderr:
        report_lines.extend(["", "last_stderr:", last_stderr])
    report_path.write_text("\n".join(report_lines), encoding="utf-8")

    final_tmp = source.parent / "__xsalvage_final__.c"
    final_tmp.write_text(text, encoding="utf-8")
    try:
        final_proc = compile_c(source=final_tmp, compiler=args.compiler, cc_args=args.cc_arg)
    finally:
        if final_tmp.exists():
            final_tmp.unlink()

    print(f"Wrote {out_path}")
    print(f"Wrote {report_path}")
    print(f"Removed {len(removed)} functions")
    if removed:
        print("Removed names:")
        for name in removed:
            print(name)
    print("Final compile status:", "PASS" if final_proc.returncode == 0 else "FAIL")
    return 0 if final_proc.returncode == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
