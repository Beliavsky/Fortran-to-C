from __future__ import annotations

import argparse
import glob
import re
import sys
from dataclasses import dataclass
from pathlib import Path

import fortran_scan as fscan


_CHAR_DECL_RE = r"character(?:\s*\((?:[^()]|\([^()]*\))*\)|\*\s*[^,\s]+)?"
_TYPE_PREFIX_RE = (
    rf"(?:double\s+precision|integer(?:\s*\([^)]*\))?|real(?:\s*\([^)]*\))?|"
    rf"logical(?:\s*\([^)]*\))?|complex(?:\s*\([^)]*\))?|{_CHAR_DECL_RE}|"
    rf"type\s*\([^)]*\)|class\s*\([^)]*\))"
)
_BIND_PROC_RE = re.compile(
    rf"^\s*(?P<prefix>(?:(?:pure|elemental|impure|recursive|module)\s+)*)"
    rf"(?:(?P<type>{_TYPE_PREFIX_RE})\s+)?"
    r"(?P<kind>function|subroutine)\s+"
    r"(?P<name>[a-z][a-z0-9_]*)\s*(?P<arglist>\([^)]*\))?"
    r"(?:\s*result\s*\(\s*(?P<result>[a-z_]\w*)\s*\))?"
    r"\s*bind\s*\(\s*c(?P<attrs>(?:\s*,\s*[^)]*)?)\)\s*$",
    re.IGNORECASE,
)
_BIND_ATTR_RE = re.compile(r"\s+bind\s*\(\s*c(?:\s*,\s*[^)]*)?\)", re.IGNORECASE)

_KIND_TO_CTYPE = {
    "c_int": "int",
    "c_short": "short",
    "c_long": "long",
    "c_long_long": "long long",
    "c_signed_char": "signed char",
    "c_size_t": "size_t",
    "c_int8_t": "int8_t",
    "c_int16_t": "int16_t",
    "c_int32_t": "int32_t",
    "c_int64_t": "int64_t",
    "c_float": "float",
    "c_double": "double",
    "c_long_double": "long double",
    "c_float_complex": "float _Complex",
    "c_double_complex": "double _Complex",
    "c_long_double_complex": "long double _Complex",
    "c_bool": "_Bool",
    "c_char": "char",
}


@dataclass
class BindCArg:
    name: str
    ctype: str
    by_value: bool
    is_array: bool


@dataclass
class BindCProcedure:
    fortran_name: str
    c_name: str
    kind: str
    args: list[BindCArg]
    return_ctype: str
    header_line_no: int
    module_name: str | None = None

    @property
    def prototype(self) -> str:
        if not self.args:
            arg_text = "void"
        else:
            parts: list[str] = []
            for arg in self.args:
                arg_decl = arg.ctype
                if arg.is_array or (not arg.by_value and arg.ctype != "void"):
                    arg_decl = f"{arg_decl} *"
                else:
                    arg_decl = f"{arg_decl} "
                parts.append(f"{arg_decl}{arg.name}".replace("  ", " ").strip())
            arg_text = ", ".join(parts)
        return f"{self.return_ctype} {self.c_name}({arg_text});"


def _expand_inputs(patterns: list[str]) -> list[Path]:
    out: list[Path] = []
    for item in patterns:
        matches = [Path(p) for p in glob.glob(item)]
        if matches:
            out.extend(matches)
        else:
            out.append(Path(item))
    return out


def strip_bind_c_attrs(text: str) -> str:
    return _BIND_ATTR_RE.sub("", text)


def _parse_bind_name(attrs: str, fallback: str) -> str:
    m = re.search(r'name\s*=\s*(["\'])(.*?)\1', attrs or "", re.IGNORECASE)
    if m:
        return m.group(2)
    return fallback


def _split_top_level_commas(text: str) -> list[str]:
    return [x.strip() for x in fscan._split_top_level_commas(text) if x.strip()]


def _decl_prefix_and_rhs(line: str) -> tuple[str, str] | None:
    code = fscan.strip_comment(line).strip()
    if not code:
        return None
    if "::" in code:
        prefix, rhs = code.split("::", 1)
        return prefix.strip(), rhs.strip()
    m = re.match(rf"^\s*(?P<prefix>{_TYPE_PREFIX_RE}(?:\s*,\s*[^:]*)?)\s+(?P<rhs>.+)$", code, re.IGNORECASE)
    if not m:
        return None
    return m.group("prefix").strip(), m.group("rhs").strip()


def _base_ctype_from_prefix(prefix: str) -> str:
    p = prefix.strip().lower()
    if p.startswith("double precision"):
        return "double"
    m = re.match(r"^(integer|real|logical|complex|character)\s*(?:\((.*)\))?$", p, re.IGNORECASE)
    if not m:
        return "void"
    kind = m.group(1).lower()
    inner = (m.group(2) or "").strip().lower()
    if kind == "integer":
        return _KIND_TO_CTYPE.get(inner, "int") if inner else "int"
    if kind == "real":
        return _KIND_TO_CTYPE.get(inner, "float") if inner else "float"
    if kind == "logical":
        return "_Bool"
    if kind == "complex":
        return _KIND_TO_CTYPE.get(inner, "float _Complex") if inner else "float _Complex"
    if kind == "character":
        return "char"
    return "void"


def _parse_decl_attrs(prefix: str) -> tuple[str, bool]:
    attrs = [x.strip().lower() for x in _split_top_level_commas(prefix)]
    base = attrs[0] if attrs else prefix.strip()
    ctype = _base_ctype_from_prefix(base)
    by_value = any(a == "value" for a in attrs[1:])
    return ctype, by_value


def _build_decl_map(unit: dict[str, object]) -> dict[str, BindCArg]:
    decls: dict[str, BindCArg] = {}
    for raw in unit.get("body_lines", []):
        parsed = _decl_prefix_and_rhs(str(raw))
        if parsed is None:
            continue
        prefix, rhs = parsed
        ctype, by_value = _parse_decl_attrs(prefix)
        for ent in _split_top_level_commas(rhs):
            if "=" in ent and "=>" not in ent:
                ent = ent.split("=", 1)[0].strip()
            name_m = re.match(r"^([a-z][a-z0-9_]*)", ent, re.IGNORECASE)
            if not name_m:
                continue
            name = name_m.group(1).lower()
            is_array = ("dimension" in prefix.lower()) or ("(" in ent and ")" in ent)
            decls[name] = BindCArg(name=name, ctype=ctype, by_value=by_value, is_array=is_array)
    return decls


def scan_bind_c_procedures(text: str) -> list[BindCProcedure]:
    headers: dict[tuple[int, str], tuple[str, str, str | None]] = {}
    for line_no, stmt in fscan.iter_fortran_statements(text.splitlines()):
        code = fscan.strip_comment(stmt).strip()
        m = _BIND_PROC_RE.match(code)
        if not m:
            continue
        name = m.group("name").lower()
        headers[(line_no, name)] = (
            m.group("kind").lower(),
            _parse_bind_name(m.group("attrs") or "", name),
            (m.group("result") or "").lower() or None,
        )

    if not headers:
        return []

    stripped = strip_bind_c_attrs(text)
    units = fscan.split_fortran_units_simple(stripped)
    out: list[BindCProcedure] = []
    for unit in units:
        if unit.get("kind") not in {"function", "subroutine"}:
            continue
        name = str(unit.get("name", "")).lower()
        key = (int(unit.get("header_line_no", 0) or 0), name)
        hdr = headers.get(key)
        if hdr is None:
            continue
        kind, c_name, result_name = hdr
        decl_map = _build_decl_map(unit)
        args: list[BindCArg] = []
        for arg_name in unit.get("args", []):
            arg_key = str(arg_name).lower()
            args.append(decl_map.get(arg_key, BindCArg(name=arg_key, ctype="int", by_value=False, is_array=False)))
        ret_ctype = "void"
        if kind == "function":
            ret_lookup = result_name or name
            ret_ctype = decl_map.get(ret_lookup, BindCArg(name=ret_lookup, ctype="int", by_value=True, is_array=False)).ctype
        out.append(
            BindCProcedure(
                fortran_name=name,
                c_name=c_name,
                kind=kind,
                args=args,
                return_ctype=ret_ctype,
                header_line_no=key[0],
                module_name=_enclosing_module_name_for_unit(unit),
            )
        )
    return out


def _enclosing_module_name_for_unit(unit: dict[str, object]) -> str | None:
    src = list(unit.get("source_lines", []))
    hline = int(unit.get("header_line_no", 0) or 0)
    if not src or hline <= 0:
        return None
    stack: list[str] = []
    for raw in src[:hline]:
        code = fscan.strip_comment(str(raw)).strip().lower()
        if not code:
            continue
        m_mod = re.match(r"^module\s+([a-z_]\w*)\b", code, re.IGNORECASE)
        if m_mod and not code.startswith("module procedure"):
            stack.append(m_mod.group(1).lower())
            continue
        if re.match(r"^end\s+module\b", code, re.IGNORECASE) and stack:
            stack.pop()
    return stack[-1] if stack else None


def prototypes_to_text(procs: list[BindCProcedure], src_name: str | None = None) -> str:
    out: list[str] = []
    if src_name:
        out.append(f"/* Generated by xbindc.py from {src_name} */")
    out.append("#include <stdint.h>")
    out.append("#include <stddef.h>")
    out.append("")
    for proc in procs:
        out.append(proc.prototype)
    out.append("")
    return "\n".join(out)


def _write_header(src: Path, dst: Path) -> None:
    text = src.read_text(encoding="utf-8")
    procs = scan_bind_c_procedures(text)
    dst.write_text(prototypes_to_text(procs, src.name), encoding="utf-8", newline="\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate simple C prototypes for Fortran bind(c) procedures.",
    )
    parser.add_argument("inputs", nargs="+", help="Input Fortran files or glob patterns.")
    parser.add_argument("--out", help="Output file path for a single input.")
    parser.add_argument("--stdout", action="store_true", help="Write generated prototypes to stdout for a single input.")
    parser.add_argument(
        "--suffix",
        default="_bindc",
        help="Suffix added before the extension when writing sibling output files. Default: %(default)s",
    )
    args = parser.parse_args(argv)

    inputs = _expand_inputs(args.inputs)
    if not inputs:
        print("No input files found.", file=sys.stderr)
        return 1
    if args.stdout and len(inputs) != 1:
        print("--stdout requires exactly one input file.", file=sys.stderr)
        return 2
    if args.out and len(inputs) != 1:
        print("--out requires exactly one input file.", file=sys.stderr)
        return 2
    if args.stdout and args.out:
        print("--stdout and --out cannot be used together.", file=sys.stderr)
        return 2

    if args.stdout:
        src = inputs[0]
        procs = scan_bind_c_procedures(src.read_text(encoding="utf-8"))
        sys.stdout.write(prototypes_to_text(procs, src.name))
        return 0

    for src in inputs:
        if not src.exists():
            print(f"Missing input: {src}", file=sys.stderr)
            return 1
        if args.out:
            dst = Path(args.out)
        else:
            dst = src.with_name(f"{src.stem}{args.suffix}.h")
        _write_header(src, dst)
        print(f"Wrote {dst}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
