# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eemt_core._registry.REGISTRY`` against equations/registry.toml, both ways, for the
rows implemented by lane core-b: families water and npp_eemt (through the
``eemt_core.equations`` facade), eemt_core.terrain, eemt_core.qc and
eemt_workflow.{stats, daymet, grids}.
"""

from __future__ import annotations

import importlib
import inspect
import tomllib
from pathlib import Path
from typing import Any

import pytest

from eemt_core._registry import REGISTRY

REPO = Path(__file__).resolve().parents[2]
LANE_MODULES = (
    "eemt_core._water",
    "eemt_core._npp_eemt",
    "eemt_core.terrain",
    "eemt_core.qc",
    "eemt_workflow.stats",
    "eemt_workflow.daymet",
    "eemt_workflow.grids",
)
FACADE_FAMILIES = ("water", "npp_eemt")

for _m in LANE_MODULES:
    importlib.import_module(_m)


def _rows() -> dict[str, tuple[str, str]]:
    """Registry id -> (module, function) of every lane row with a Python symbol."""
    data = tomllib.loads((REPO / "equations" / "registry.toml").read_text())
    out: dict[str, tuple[str, str]] = {}
    for row in data["equation"]:
        py = (row.get("code") or {}).get("python") or {}
        sym = py.get("symbol")
        if not sym or py.get("status") == "n/a":
            continue
        mod, _, func = sym.split()[0].partition(":")
        mine = mod in LANE_MODULES or (
            mod == "eemt_core.equations" and row["family"] in FACADE_FAMILIES
        )
        if mine:
            out[row["id"]] = (mod, func)
    return out


ROWS = _rows()


def _resolve(mod: str, func: str) -> Any:
    return getattr(importlib.import_module(mod), func)


def test_lane_has_its_rows() -> None:
    # 11 water + 13 npp_eemt (facade; eemt_annual_from_monthly_totals since wave 3)
    # + 7 terrain + 1 qc + 8 stats + 2 daymet + 1 grids
    assert len(ROWS) == 43, sorted(ROWS)


@pytest.mark.parametrize("rid", sorted(ROWS))
def test_row_symbol_is_registered_function(rid: str) -> None:
    mod, func = ROWS[rid]
    fn = _resolve(mod, func)
    assert REGISTRY.get(rid) is fn, f"{rid}: REGISTRY has {REGISTRY.get(rid)!r}"
    assert rid in fn.__eemt_equations__
    assert fn.__module__ in LANE_MODULES
    home = importlib.import_module(fn.__module__)
    assert func in home.__all__, f"{func} missing from {fn.__module__}.__all__"
    doc = inspect.getdoc(fn) or ""
    assert "Source" in doc, f"{rid}: docstring names no source"
    hints = inspect.get_annotations(fn)
    assert "return" in hints, f"{rid}: no return annotation"


def test_registered_lane_functions_are_registry_rows() -> None:
    for rid, fn in REGISTRY.items():
        if fn.__module__ not in LANE_MODULES:
            continue
        assert rid in ROWS, (
            f"{fn.__module__}.{fn.__name__} claims {rid}, not a lane row"
        )
        assert _resolve(*ROWS[rid]) is fn
