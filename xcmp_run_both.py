#!/usr/bin/env python3
"""
Run xf2c.py with --run-both, normalize the Fortran and C program outputs,
and show a unified diff.

Normalization:
- strip leading/trailing spaces
- compress repeated whitespace to one space
- convert floats very close to integers to integers
- remove trailing .000... from numeric output
"""

import argparse
import difflib
import math
import re
import subprocess
import sys


number_re = re.compile(
    r"""
    (?<![a-zA-Z_])
    [+-]?
    (?:
        (?:\d+\.\d*|\.\d+|\d+)
        (?:[eEdD][+-]?\d+)?
    )
    """,
    re.VERBOSE,
)


def normalize_number(token, int_tol):
    """Normalize one numeric token."""
    t = token.replace("d", "e").replace("D", "E")
    try:
        x = float(t)
    except ValueError:
        return token

    if not math.isfinite(x):
        return token.lower()

    if abs(x) <= int_tol:
        return "0"

    xr = round(x)
    if abs(x - xr) <= int_tol:
        return str(int(xr))

    s = f"{x:.12g}".lower()
    if "e" not in s and "." in s:
        s = s.rstrip("0").rstrip(".")
    return s


def normalize_line(line, int_tol):
    """Normalize one output line."""
    line = line.strip()
    line = re.sub(r"\s+", " ", line)
    line = number_re.sub(lambda m: normalize_number(m.group(0), int_tol), line)
    line = re.sub(r"\s+", " ", line).strip()
    return line


def extract_outputs(text):
    """Extract original Fortran output and transformed C output."""
    lines = text.splitlines()
    fort_lines = []
    c_lines = []
    section = None

    for line in lines:
        if line.startswith("Run (original-fortran): PASS"):
            section = "fortran"
            continue

        if line.startswith("Run (transformed-c): PASS"):
            section = "c"
            continue

        if section == "fortran" and (
            line.startswith("Wrote temp.c")
            or line.startswith("Build (transformed-c):")
            or line.startswith("Run (transformed-c):")
        ):
            section = None

        if section == "fortran":
            fort_lines.append(line)
        elif section == "c":
            c_lines.append(line)

    return fort_lines, c_lines


def print_section(title, lines):
    """Print a titled section."""
    print(title)
    for line in lines:
        print(line)
    print()


def main():
    parser = argparse.ArgumentParser(
        description="Run xf2c.py --run-both, normalize outputs, and diff them."
    )
    parser.add_argument("source", help="Fortran source file")
    parser.add_argument("--xf2c", default="xf2c.py", help="Path to xf2c.py")
    parser.add_argument("--python", default=sys.executable, help="Python executable")
    parser.add_argument(
        "--int-tol",
        type=float,
        default=1e-5,
        help="Tolerance for rounding floats to integers",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Print normalized Fortran and C outputs",
    )
    parser.add_argument(
        "--raw",
        action="store_true",
        help="Print raw Fortran and C outputs",
    )

    args, extra = parser.parse_known_args()

    cmd = [args.python, args.xf2c, args.source]
    if "--run-both" not in extra:
        cmd.append("--run-both")
    cmd.extend(extra)

    proc = subprocess.run(cmd, capture_output=True, text=True, errors="replace")

    if proc.returncode != 0:
        sys.stdout.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        sys.exit(proc.returncode)

    fort_raw, c_raw = extract_outputs(proc.stdout)

    if not fort_raw:
        print("Could not find original Fortran output in xf2c.py output.", file=sys.stderr)
        sys.exit(2)

    if not c_raw:
        print("Could not find transformed C output in xf2c.py output.", file=sys.stderr)
        sys.exit(2)

    fort_norm = [normalize_line(line, args.int_tol) for line in fort_raw]
    c_norm = [normalize_line(line, args.int_tol) for line in c_raw]

    if args.raw:
        print_section("--- raw fortran ---", fort_raw)
        print_section("--- raw c ---", c_raw)

    if args.verbose:
        print_section("--- normalized fortran ---", fort_norm)
        print_section("--- normalized c ---", c_norm)

    if fort_norm == c_norm:
        print("Normalized outputs match.")
        sys.exit(0)

    diff = difflib.unified_diff(
        fort_norm,
        c_norm,
        fromfile="fortran(normalized)",
        tofile="c(normalized)",
        lineterm="",
    )

    print("Normalized outputs differ:")
    for line in diff:
        print(line)

    sys.exit(1)


if __name__ == "__main__":
    main()
