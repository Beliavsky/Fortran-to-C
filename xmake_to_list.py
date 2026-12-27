"""Create an xprune_program_batch.py --program-list file from a makefile.

The output is one executable build per line as an ordered list of Fortran
source files. The first line is ``dir: ...`` so relative basenames resolve
against the makefile directory.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

from fortran_scan import load_source_files, order_files_least_dependent


ASSIGN_RE = re.compile(r"^\s*([A-Za-z_]\w*)\s*([:+?]?=)\s*(.*)$")
VAR_REF_RE = re.compile(r"\$\(([^()]+)\)")
TARGET_RE = re.compile(r"^\s*([^:#=\s][^:=#]*)\s*:\s*(.*)$")


def _join_make_continuations(text: str) -> list[str]:
    lines = text.splitlines()
    out: list[str] = []
    buf = ""
    for raw in lines:
        line = raw.rstrip()
        if buf:
            buf += line.lstrip()
        else:
            buf = line
        if buf.endswith("\\"):
            buf = buf[:-1].rstrip() + " "
            continue
        out.append(buf)
        buf = ""
    if buf:
        out.append(buf)
    return out


def _expand_vars(text: str, vars_map: dict[str, str], depth: int = 0) -> str:
    if depth > 30 or "$(" not in text:
        return text

    def repl(m: re.Match[str]) -> str:
        name = m.group(1).strip()
        val = vars_map.get(name, "")
        return _expand_vars(val, vars_map, depth + 1)

    out = VAR_REF_RE.sub(repl, text)
    if out == text:
        return out
    return _expand_vars(out, vars_map, depth + 1)


def _tokenize_words(text: str) -> list[str]:
    return [tok for tok in re.split(r"\s+", text.strip()) if tok]


def _parse_makefile(makefile: Path) -> tuple[dict[str, str], dict[str, str]]:
    text = makefile.read_text(encoding="utf-8", errors="ignore")
    lines = _join_make_continuations(text)
    vars_map: dict[str, str] = {}
    targets: dict[str, str] = {}
    for line in lines:
        stripped = line.strip()
        if not stripped or stripped.startswith("#") or stripped.startswith("\t"):
            continue
        m_assign = ASSIGN_RE.match(line)
        if m_assign:
            name, op, value = m_assign.groups()
            if op == "+=" and name in vars_map:
                vars_map[name] = vars_map[name] + " " + value.strip()
            else:
                vars_map[name] = value.strip()
            continue
        m_target = TARGET_RE.match(line)
        if m_target:
            lhs = m_target.group(1).strip()
            rhs = m_target.group(2).strip()
            for target in lhs.split():
                expanded_targets = _tokenize_words(_expand_vars(target.strip(), vars_map))
                for t in expanded_targets:
                    if t:
                        targets[t] = rhs
    return vars_map, targets


def _ordered_exec_targets(vars_map: dict[str, str], targets: dict[str, str]) -> list[str]:
    out: list[str] = []
    seen: set[str] = set()

    def add(name: str) -> None:
        n = name.strip()
        if not n or n.lower() in seen:
            return
        seen.add(n.lower())
        out.append(n)

    exec_text = vars_map.get("exec", "")
    for tok in _tokenize_words(_expand_vars(exec_text, vars_map)):
        add(tok)

    if out:
        return out

    for tgt, deps in targets.items():
        low_tgt = tgt.lower()
        if low_tgt.endswith((".o", ".mod")) or tgt in {"all", "clean", "run"} or tgt.startswith("run_"):
            continue
        deps_exp = _tokenize_words(_expand_vars(deps, vars_map))
        if any(tok.lower().endswith(".o") for tok in deps_exp):
            add(tgt)
    return out


def _append_unique(items: list[str], item: str) -> None:
    key = item.lower()
    if not any(existing.lower() == key for existing in items):
        items.append(item)


def _deps_to_sources(
    dep_text: str,
    vars_map: dict[str, str],
    targets: dict[str, str],
    seen_objects: set[str] | None = None,
) -> list[str]:
    if seen_objects is None:
        seen_objects = set()
    deps = _tokenize_words(_expand_vars(dep_text, vars_map))
    out: list[str] = []
    for tok in deps:
        low = tok.lower()
        if low.endswith(".o"):
            if low in seen_objects:
                continue
            seen_objects.add(low)
            rule_deps = targets.get(tok, "")
            if not rule_deps:
                rule_deps = targets.get(Path(tok).name, "")
            if rule_deps:
                for src in _deps_to_sources(rule_deps, vars_map, targets, seen_objects):
                    _append_unique(out, src)
            else:
                _append_unique(out, str(Path(tok).with_suffix(".f90").name))
        elif low.endswith(".f90"):
            _append_unique(out, Path(tok).name)
    return out


def _source_contains_program(path: Path) -> bool:
    try:
        text = path.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return False
    for raw in text.splitlines():
        code = raw.split("!", 1)[0].strip()
        if re.match(r"^program\s+[A-Za-z_]\w*\b", code, re.IGNORECASE):
            return True
    return False


def _ordered_sources_for_target(makefile: Path, target: str, srcs: list[str]) -> list[str]:
    if len(srcs) <= 1:
        return srcs
    src_paths = [(makefile.parent / src).resolve() for src in srcs]
    infos, any_missing = load_source_files(src_paths)
    if any_missing:
        ordered = list(srcs)
    else:
        ordered_infos, had_cycle = order_files_least_dependent(infos)
        ordered = [info.path.name for info in ordered_infos] if not had_cycle else list(srcs)

    target_stem = Path(target).stem.lower()
    program_indices = [
        idx
        for idx, src in enumerate(ordered)
        if _source_contains_program(makefile.parent / src)
    ]
    main_idx = next(
        (idx for idx in program_indices if Path(ordered[idx]).stem.lower() == target_stem),
        None,
    )
    if main_idx is None and program_indices:
        main_idx = program_indices[-1]
    if main_idx is not None and main_idx != len(ordered) - 1:
        main_src = ordered.pop(main_idx)
        ordered.append(main_src)
    return ordered


def build_program_lists(makefile: Path) -> tuple[list[tuple[str, list[str]]], list[str]]:
    vars_map, targets = _parse_makefile(makefile)
    exec_targets = _ordered_exec_targets(vars_map, targets)
    programs: list[tuple[str, list[str]]] = []
    missing: list[str] = []
    for tgt in exec_targets:
        dep_text = targets.get(tgt, "")
        srcs = _deps_to_sources(dep_text, vars_map, targets)
        if srcs:
            programs.append((tgt, _ordered_sources_for_target(makefile, tgt, srcs)))
        else:
            missing.append(tgt)
    programs.sort(
        key=lambda item: (
            len(item[1]),
            Path(item[1][-1]).name.lower() if item[1] else "",
            item[0].lower(),
        )
    )
    return programs, missing


def _abbreviated_display_lines(
    makefile: Path,
    programs: list[tuple[str, list[str]]],
    *,
    absolute: bool,
) -> list[str]:
    lines: list[str] = [f"# generated from {makefile}"]
    if not absolute:
        lines.append(f"dir: {makefile.parent}")
    prev_srcs: list[str] | None = None
    for _target, srcs in programs:
        src_items = [str((makefile.parent / s).resolve()) for s in srcs] if absolute else srcs
        if prev_srcs is None:
            lines.append(" ".join(src_items))
            prev_srcs = src_items
            continue
        prefix_len = 0
        limit = min(len(prev_srcs), len(src_items))
        while prefix_len < limit and prev_srcs[prefix_len] == src_items[prefix_len]:
            prefix_len += 1
        if prefix_len <= 1:
            lines.append(" ".join(src_items))
        else:
            shown = ["...", src_items[prefix_len - 1], *src_items[prefix_len:]]
            lines.append(" ".join(shown))
        prev_srcs = src_items
    return lines


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Create an xprune_program_batch.py --program-list file from a makefile."
    )
    ap.add_argument("makefile", help="Path to a makefile, such as Makefile.xcorr.")
    ap.add_argument(
        "--out",
        help="Output list path. Default: <makefile stem>_program_list.txt next to the makefile.",
    )
    ap.add_argument(
        "--absolute",
        action="store_true",
        help="Write absolute Fortran paths instead of basenames with a dir: header.",
    )
    ap.add_argument(
        "--verbose",
        action="store_true",
        help="Also emit commented executable targets that had no source list.",
    )
    ap.add_argument(
        "--display",
        action="store_true",
        help="Print an abbreviated display view of the generated program lists.",
    )
    args = ap.parse_args(argv)

    makefile = Path(args.makefile).resolve()
    if not makefile.is_file():
        print(f"makefile not found: {makefile}", file=sys.stderr)
        return 2

    if args.out:
        out_path = Path(args.out)
        if not out_path.is_absolute():
            out_path = (Path.cwd() / out_path).resolve()
    else:
        out_path = makefile.with_name(f"{makefile.stem}_program_list.txt")

    programs, missing = build_program_lists(makefile)

    lines: list[str] = [f"# generated from {makefile}"]
    if not args.absolute:
        lines.append(f"dir: {makefile.parent}")

    for target, srcs in programs:
        src_items = [str((makefile.parent / s).resolve()) for s in srcs] if args.absolute else srcs
        lines.append(" ".join(src_items))

    if args.verbose and missing:
        lines.append("#")
        lines.append("# no source list found for:")
        for tgt in missing:
            lines.append(f"# {tgt}")

    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"wrote {out_path}")
    print(f"programs {len(programs)}")
    if missing:
        print(f"missing_targets {len(missing)}")
    if args.display:
        print()
        for line in _abbreviated_display_lines(makefile, programs, absolute=args.absolute):
            print(line)
    return 0 if programs else 1


if __name__ == "__main__":
    raise SystemExit(main())
