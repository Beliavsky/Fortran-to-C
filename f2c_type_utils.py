#!/usr/bin/env python3
"""Shared C type utilities for xf2c internals."""

from __future__ import annotations

from typing import Optional


def _c_ctype_for_dummy(expected_ctype: str, real_type: str) -> str:
    e = (expected_ctype or "").lower()
    if e == "logical":
        return "int"
    return expected_ctype or real_type


def _compatible_actual_for_dummy(actual_ctype: str, expected_ctype: str) -> bool:
    return _compatibility_score(actual_ctype, expected_ctype) >= 0


def _compatibility_score(actual_ctype: str, expected_ctype: str) -> int:
    a = (actual_ctype or "").lower()
    e = (expected_ctype or "").lower()
    if e == "char *":
        return 3 if a == "char *" else (2 if a == "string" else -1)
    if e == "logical":
        return 3 if a == "logical" else -1
    if e == "int":
        return 3 if a == "int" else -1
    if e in {"float", "double"}:
        if a == e:
            return 3
        if a == "int":
            return 1
        if {a, e} == {"float", "double"}:
            return 2
        return -1
    return 3 if a == e else -1


def _complex_ctype(real_type: str) -> str:
    return "double complex" if real_type == "double" else "float complex"


def _is_complex_ctype(ctype: Optional[str]) -> bool:
    return "complex" in (ctype or "").lower()


def _complex_real_expr(expr: str, real_type: str) -> str:
    return f"({'creal' if real_type == 'double' else 'crealf'}({expr}))"


def _complex_imag_expr(expr: str, real_type: str) -> str:
    return f"({'cimag' if real_type == 'double' else 'cimagf'}({expr}))"


def _complex_abs_expr(expr: str, real_type: str) -> str:
    return f"({'cabs' if real_type == 'double' else 'cabsf'}({expr}))"


def _complex_conj_expr(expr: str, real_type: str) -> str:
    return f"({'conj' if real_type == 'double' else 'conjf'}({expr}))"
