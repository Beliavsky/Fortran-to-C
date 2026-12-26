#!/usr/bin/env python3
"""Shared expression scanner utilities for xf2c internals."""

from __future__ import annotations

from typing import List, Optional


def _scan_balanced_parens(text: str, open_pos: int) -> Optional[int]:
    if open_pos < 0 or open_pos >= len(text) or text[open_pos] != "(":
        return None
    depth = 0
    in_single = False
    in_double = False
    i = open_pos
    while i < len(text):
        ch = text[i]
        if ch == "'" and not in_double:
            if in_single and i + 1 < len(text) and text[i + 1] == "'":
                i += 2
                continue
            in_single = not in_single
            i += 1
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            i += 1
            continue
        if not in_single and not in_double:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return i
        i += 1
    return None


def _is_fortran_string_literal(text: str) -> bool:
    t = text.strip()
    while len(t) >= 2 and t[0] == "(" and t[-1] == ")":
        inner_end = _scan_balanced_parens(t, 0)
        if inner_end != len(t) - 1:
            break
        t = t[1:-1].strip()
    if len(t) < 2 or t[0] not in {"'", '"'}:
        return False
    q = t[0]
    i = 1
    while i < len(t):
        ch = t[i]
        if ch == q:
            if i + 1 < len(t) and t[i + 1] == q:
                i += 2
                continue
            return i == len(t) - 1
        i += 1
    return False


def _unquote_fortran_string_literal(text: str) -> str:
    t = text.strip()
    while len(t) >= 2 and t[0] == "(" and t[-1] == ")":
        inner_end = _scan_balanced_parens(t, 0)
        if inner_end != len(t) - 1:
            break
        t = t[1:-1].strip()
    if len(t) >= 2 and t[0] == "'" and t[-1] == "'":
        return t[1:-1].replace("''", "'")
    if len(t) >= 2 and t[0] == '"' and t[-1] == '"':
        return t[1:-1].replace('""', '"')
    return t


def _c_string_literal(text: str) -> str:
    out: List[str] = ['"']
    for ch in text:
        code = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\0":
            out.append("\\0")
        elif 32 <= code <= 126:
            out.append(ch)
        else:
            out.append(f"\\x{code:02x}")
    out.append('"')
    return "".join(out)


def _split_concat_top_level(text: str) -> List[str]:
    out: List[str] = []
    cur: List[str] = []
    depth = 0
    bdepth = 0
    in_single = False
    in_double = False
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "'" and not in_double:
            if in_single and i + 1 < len(text) and text[i + 1] == "'":
                cur.append(ch)
                cur.append(text[i + 1])
                i += 2
                continue
            in_single = not in_single
            cur.append(ch)
            i += 1
            continue
        if in_double and ch == "\\" and i + 1 < len(text):
            cur.append(ch)
            cur.append(text[i + 1])
            i += 2
            continue
        if ch == '"' and not in_single:
            if in_double and i + 1 < len(text) and text[i + 1] == '"':
                cur.append(ch)
                cur.append(text[i + 1])
                i += 2
                continue
            in_double = not in_double
            cur.append(ch)
            i += 1
            continue
        if not in_single and not in_double:
            if ch == "(":
                depth += 1
            elif ch == ")" and depth > 0:
                depth -= 1
            elif ch == "[":
                bdepth += 1
            elif ch == "]" and bdepth > 0:
                bdepth -= 1
            elif ch == "/" and i + 1 < len(text) and text[i + 1] == "/" and depth == 0 and bdepth == 0:
                part = "".join(cur).strip()
                if part:
                    out.append(part)
                cur = []
                i += 2
                continue
        cur.append(ch)
        i += 1
    tail = "".join(cur).strip()
    if tail:
        out.append(tail)
    return out


def _split_colon_top_level(text: str) -> List[str]:
    out: List[str] = []
    cur: List[str] = []
    depth = 0
    bdepth = 0
    in_single = False
    in_double = False
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "'" and not in_double:
            if in_single and i + 1 < len(text) and text[i + 1] == "'":
                cur.append(ch)
                cur.append(ch)
                i += 2
                continue
            in_single = not in_single
            cur.append(ch)
            i += 1
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            cur.append(ch)
            i += 1
            continue
        if not in_single and not in_double:
            if ch == "(":
                depth += 1
            elif ch == ")" and depth > 0:
                depth -= 1
            elif ch == "[":
                bdepth += 1
            elif ch == "]" and bdepth > 0:
                bdepth -= 1
            elif ch == ":" and depth == 0 and bdepth == 0:
                out.append("".join(cur).strip())
                cur = []
                i += 1
                continue
        cur.append(ch)
        i += 1
    out.append("".join(cur).strip())
    return out


def _replace_single_quoted_literals_outside_double(text: str) -> str:
    out = []
    i = 0
    in_double = False
    while i < len(text):
        ch = text[i]
        if ch == '"':
            out.append(ch)
            if in_double and i + 1 < len(text) and text[i + 1] == '"':
                out.append(text[i + 1])
                i += 2
                continue
            in_double = not in_double
            i += 1
            continue
        if ch == "'" and not in_double:
            j = i + 1
            buf = []
            while j < len(text):
                if text[j] == "'":
                    if j + 1 < len(text) and text[j + 1] == "'":
                        buf.append("'")
                        j += 2
                        continue
                    break
                buf.append(text[j])
                j += 1
            if j < len(text) and text[j] == "'":
                out.append(_c_string_literal("".join(buf)))
                i = j + 1
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _replace_double_quoted_literals_outside_single(text: str) -> str:
    def _c_string_literal_idempotent_backslash(s: str) -> str:
        out_lit: List[str] = ['"']
        k = 0
        while k < len(s):
            ch = s[k]
            if ch == "\\":
                if k + 1 < len(s) and s[k + 1] in {'\\', '"'}:
                    out_lit.append("\\")
                    out_lit.append(s[k + 1])
                    k += 2
                    continue
                out_lit.append("\\\\")
                k += 1
                continue
            out_lit.append(_c_string_literal(ch)[1:-1])
            k += 1
        out_lit.append('"')
        return "".join(out_lit)

    out = []
    i = 0
    in_single = False
    while i < len(text):
        ch = text[i]
        if ch == "'":
            out.append(ch)
            if in_single and i + 1 < len(text) and text[i + 1] == "'":
                out.append(text[i + 1])
                i += 2
                continue
            in_single = not in_single
            i += 1
            continue
        if ch == '"' and not in_single:
            j = i + 1
            buf = []
            while j < len(text):
                if (
                    text[j] == "\\"
                    and j + 2 < len(text)
                    and text[j + 1] == '"'
                    and text[j + 2] == '"'
                ):
                    buf.append("\\")
                    buf.append('"')
                    j += 2
                    continue
                if text[j] == '"':
                    if j + 1 < len(text) and text[j + 1] == '"':
                        buf.append('"')
                        j += 2
                        continue
                    break
                buf.append(text[j])
                j += 1
            if j < len(text) and text[j] == '"':
                out.append(_c_string_literal_idempotent_backslash("".join(buf)))
                i = j + 1
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_top_level_binary_operator(expr: str, ops: List[str]) -> Optional[tuple[int, str]]:
    depth = 0
    in_single = False
    in_double = False
    last: Optional[tuple[int, str]] = None
    i = 0
    while i < len(expr):
        ch = expr[i]
        if ch == "'" and not in_double:
            if in_single and i + 1 < len(expr) and expr[i + 1] == "'":
                i += 2
                continue
            in_single = not in_single
            i += 1
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            i += 1
            continue
        if in_single or in_double:
            i += 1
            continue
        if ch in "([":
            depth += 1
            i += 1
            continue
        if ch in ")]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            matched = None
            for op in sorted(ops, key=len, reverse=True):
                if expr.startswith(op, i):
                    matched = op
                    break
            if matched is not None:
                if matched in {"+", "-"}:
                    j = i - 1
                    while j >= 0 and expr[j].isspace():
                        j -= 1
                    prev = expr[j] if j >= 0 else ""
                    if j < 0 or prev in "(,+-*/<>=:":
                        i += len(matched)
                        continue
                    if prev in "eEdD":
                        k = j - 1
                        while k >= 0 and expr[k].isspace():
                            k -= 1
                        if k >= 0 and (expr[k].isdigit() or expr[k] == "."):
                            i += len(matched)
                            continue
                last = (i, matched)
                i += len(matched)
                continue
        i += 1
    return last
