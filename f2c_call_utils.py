#!/usr/bin/env python3
"""Shared call/argument utilities for xf2c internals."""

from __future__ import annotations

import re
from typing import Optional


def _cleanup_optional_actual_placeholders(text: str) -> str:
    return re.sub(r"(?:__)?XF2C_OPTARG_([a-z_]\w*)__", r"\1", text, flags=re.IGNORECASE)


def _optional_char_actual_wrapper(expr: str, intent: Optional[str]) -> str:
    t = expr.strip()
    compact = "".join(t.split())
    if compact.startswith("((constchar*[])") or compact.startswith("((char*[])"):
        return t
    if compact.startswith("(constchar*[])") or compact.startswith("(char*[])"):
        return t
    if (intent or "").lower() == "in":
        return f"((const char*[]){{{expr}}})"
    return f"((char*[]){{(char*)({expr})}})"


def _addressable_actual_expr(cexpr: str, cty: str, opt: bool = False, arrk: bool = False) -> str:
    if opt and cexpr.strip().upper() == "NULL":
        return "NULL"
    compact = "".join(cexpr.strip().split())
    simple_lvalue = re.match(
        r"^\s*[a-z_]\w*(?:\[[^\]]+\])?(?:\s*(?:->|\.)\s*[a-z_]\w*(?:\[[^\]]+\])?)*\s*$",
        cexpr,
        re.IGNORECASE,
    )
    if arrk:
        t = cexpr.strip()
        if t.startswith("&") or t.startswith("({"):
            return t
        if re.match(r"^\(\([^()]+?\[\]\)\{.*\}\)$", t):
            return t
        if simple_lvalue:
            return t
        return f"&(({cty}){{{cexpr}}})"
    if opt and (not arrk):
        cty_l = re.sub(r"\s+", " ", (cty or "").lower()).strip()
        if cty_l.replace("const ", "") == "char *":
            if (
                compact.startswith("((constchar*[]){")
                or compact.startswith("((char*[]){")
                or compact.startswith("(constchar*[]){")
                or compact.startswith("(char*[]){")
            ):
                return cexpr.strip()
            return f"((const char *[]){{{cexpr}}})"
        if cexpr.strip().startswith("&"):
            return cexpr.strip()
        if simple_lvalue:
            return f"&({cexpr})"
        return f"&(({cty}){{{cexpr}}})"
    cty_l = re.sub(r"\s+", " ", (cty or "").lower()).strip()
    if cty_l.replace("const ", "") == "char *" and simple_lvalue:
        return cexpr.strip()
    if simple_lvalue:
        return f"&({cexpr})"
    return f"&(({cty}){{{cexpr}}})"
