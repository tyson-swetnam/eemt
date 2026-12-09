# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Readers for the reference vectors in ``equations/refvec/`` (schema
``eemt-refvec/1``).

Numbers are carried as IEEE-754 binary64 bit patterns (``{"bits": "0x...", "repr":
...}``); the ``repr`` text is informational. Each equation entry has ``id`` (registry
row), ``lean_decl``, ``inputs``, ``outputs``, ``domain``, ``exact``, ``tolerance = {rel,
abs}`` and ``cases``. Canonical families are listed in ``index.json``;
``<family>_legacy.json`` files hold the legacy oracles (``Legacy.*`` / ``Doc.*``
kernels) and are not in the index.
"""

from __future__ import annotations

import json
import math
import struct
from collections.abc import Iterator
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[2]
REFVEC = REPO / "equations" / "refvec"
REGISTRY_JSON = REPO / "equations" / "generated" / "registry.json"


def f64(bits: str) -> float:
    """The binary64 value of a ``0x``-prefixed 16-digit bit pattern."""
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


def to_bits(x: float) -> str:
    return "0x" + struct.pack(">d", x).hex()


def within(got: float, want: float, tol: dict[str, float], exact: bool = False) -> bool:
    """``got`` agrees with ``want``: bit-equal when ``exact``, else
    ``|got - want| <= abs + rel * |want|``; two NaNs or equal infinities agree."""
    if exact:
        return to_bits(got) == to_bits(want) or (got == want)
    if math.isnan(want) or math.isnan(got):
        return math.isnan(want) and math.isnan(got)
    if math.isinf(want) or math.isinf(got):
        return got == want
    return abs(got - want) <= tol["abs"] + tol["rel"] * abs(want)


def load_file(name: str) -> dict[str, Any]:
    return json.loads((REFVEC / name).read_text())


def family_files() -> list[str]:
    """Every vector file except the index, sorted."""
    return sorted(p.name for p in REFVEC.glob("*.json") if p.name != "index.json")


def entries(name: str) -> dict[str, dict[str, Any]]:
    """Equations of one vector file keyed by ``lean_decl``."""
    return {e["lean_decl"]: e for e in load_file(name)["equations"]}


def canonical_by_id() -> dict[str, dict[str, Any]]:
    """Canonical (non-legacy) equation entries keyed by registry row id."""
    out: dict[str, dict[str, Any]] = {}
    for name in family_files():
        if name.endswith("_legacy.json"):
            continue
        for e in load_file(name)["equations"]:
            out[e["id"]] = e
    return out


def case_inputs(case: dict[str, Any]) -> dict[str, float]:
    return {k: f64(v["bits"]) for k, v in case["in"].items()}


def case_outputs(case: dict[str, Any]) -> dict[str, float]:
    return {k: f64(v["bits"]) for k, v in case["out"].items()}


def iter_cases(entry: dict[str, Any]) -> Iterator[tuple[str, list[float], list[float]]]:
    """(case name, inputs in entry order, outputs in entry order) for every case."""
    for c in entry["cases"]:
        x = case_inputs(c)
        y = case_outputs(c)
        yield (
            c["name"],
            [x[n] for n in entry["inputs"]],
            [y[n] for n in entry["outputs"]],
        )


def registry_rows() -> dict[str, dict[str, Any]]:
    """Rows of the generated registry (``eqreg build-index``) keyed by id."""
    data = json.loads(REGISTRY_JSON.read_text())
    return {r["id"]: r for r in data["equations"]}
