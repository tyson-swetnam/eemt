# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Lane core-a rows: registry linkage and the core function contract.

1. ``eemt_core._registry.REGISTRY`` and the ``code.python.symbol`` entries of
   ``equations/registry.toml`` agree both ways for the rows implemented in
   ``eemt_core.{_solar,_climate,_pet,units,calendar,aggregate}`` (core-b checks its own
   rows in its own file).
2. Every such function honours the core contract on its canonical reference-vector
   inputs (which lie inside the row's domain): quiet under ``np.errstate(all="raise")``,
   NaN in any input gives NaN in every output of that element only, float32 stays
   float32, inputs broadcast, and inputs are not modified.

The aggregation rows over a daily series (``time.monthly_sum``, ``time.monthly_mean``,
``time.annual_sum``) take the series itself, so they are exercised in
``test_aggregate.py`` instead of item 2.
"""

from __future__ import annotations

import importlib
import json
import struct
import tomllib
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

import numpy as np
import pytest

import eemt_core.equations  # noqa: F401  (imports every family module)
from eemt_core._registry import REGISTRY

REPO = Path(__file__).resolve().parents[2]
LANE_MODULES = {
    "eemt_core._solar",
    "eemt_core._climate",
    "eemt_core._pet",
    "eemt_core.units",
    "eemt_core.calendar",
    "eemt_core.aggregate",
}
#: Registry modules whose rows belong to this lane, by the family prefix of the row id
#: where the module is shared with core-b (``eemt_core.equations``).
LANE_EQUATION_FAMILIES = {"solar", "climate", "pet"}
SERIES_ROWS = {"time.monthly_sum", "time.monthly_mean", "time.annual_sum"}
#: Rows with no canonical vectors yet: in-domain sample inputs for the contract checks.
SAMPLES: dict[str, list[list[float]]] = {
    "pet.sat_vapour_density": [[23.4, 6.1, 0.0, 199.3], [20.0, 0.0, -30.0, 60.0]],
    "pet.energy_to_water_depth": [[0.0, 1.0e6, 4.5e8, 2.0e9]],
    "time.pa_to_kpa": [[0.0, 610.8, 1500.0, 101325.0]],
    "time.pa_to_hpa": [[0.0, 610.8, 1500.0, 101325.0]],
    "climate.s_topo": [[0.0, 120.5, 152340.5, 3.0e5], [0.0, 40.0, 21007.25, 6.0e4]],
}


def _rows() -> dict[str, tuple[str, str]]:
    """id -> (module, bare function name) for the lane's rows."""
    reg = tomllib.loads((REPO / "equations" / "registry.toml").read_text())
    out = {}
    for row in reg["equation"]:
        py = row.get("code", {}).get("python", {})
        if py.get("status") == "n/a" or not py.get("symbol"):
            continue
        # The bare name is the first token: a few symbols carry a decision note after
        # it (a registry typo, reported for the integrator to fix).
        mod, _, name = py["symbol"].split()[0].partition(":")
        family = row["id"].split(".")[0]
        if mod == "eemt_core.equations" and family in LANE_EQUATION_FAMILIES:
            out[row["id"]] = (mod, name)
        elif mod in {"eemt_core.units", "eemt_core.calendar", "eemt_core.aggregate"}:
            out[row["id"]] = (mod, name)
    return out


ROWS = _rows()


def _home(obj: Any) -> str:
    return getattr(obj, "__module__", None) or type(obj).__module__


def test_lane_row_count() -> None:
    # 5 solar (day_angle and declination since wave 3) + 18 climate (s_topo since
    # wave 3) + 13 pet + 14 units + 6 calendar + 5 aggregate
    assert len(ROWS) == 61, sorted(ROWS)


@pytest.mark.parametrize("rid", sorted(ROWS))
def test_registry_symbol_is_the_registered_function(rid: str) -> None:
    mod, name = ROWS[rid]
    obj = getattr(importlib.import_module(mod), name)
    assert REGISTRY.get(rid) is obj, f"{rid}: {mod}:{name} is not REGISTRY[{rid!r}]"
    assert rid in obj.__eemt_equations__
    home = importlib.import_module(_home(obj))
    assert name in home.__all__, f"{name} missing from {home.__name__}.__all__"


def test_every_lane_function_is_in_the_registry() -> None:
    registered = {rid for rid, fn in REGISTRY.items() if _home(fn) in LANE_MODULES}
    assert registered == set(ROWS)


# --- core function contract on the reference-vector inputs -------------------------


def _f64(bits: str) -> float:
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


def _vectors() -> dict[str, dict[str, Any]]:
    out = {}
    for path in sorted((REPO / "equations" / "refvec").glob("*.json")):
        if path.name == "index.json" or path.name.endswith("_legacy.json"):
            continue
        for e in json.loads(path.read_text())["equations"]:
            out[e["id"]] = e
    return out


VECTORS = _vectors()
CONTRACT_ROWS = sorted(r for r in ROWS if r not in SERIES_ROWS)


def _columns(rid: str) -> list[np.ndarray]:
    if rid in SAMPLES:
        return [np.array(c, dtype=np.float64) for c in SAMPLES[rid]]
    e = VECTORS[rid]
    return [
        np.array([_f64(c["in"][name]["bits"]) for c in e["cases"]], dtype=np.float64)
        for name in e["inputs"]
    ]


def _outs(value: Any) -> list[Any]:
    if isinstance(value, Mapping):
        return list(value.values())
    if isinstance(value, Sequence) and not isinstance(value, str):
        return list(value)
    return [value]


def _call(rid: str, cols: list[np.ndarray]) -> list[np.ndarray]:
    mod, name = ROWS[rid]
    fn = getattr(importlib.import_module(mod), name)
    return [np.asarray(o) for o in _outs(fn(*cols))]


def _same(a: np.ndarray, b: np.ndarray) -> bool:
    return bool(
        np.array_equal(
            np.asarray(a, dtype=np.float64),
            np.asarray(b, dtype=np.float64),
            equal_nan=True,
        )
    )


@pytest.mark.parametrize("rid", CONTRACT_ROWS)
def test_quiet_inside_the_domain(rid: str) -> None:
    cols = _columns(rid)
    with np.errstate(all="raise"):
        _call(rid, cols)


@pytest.mark.parametrize("rid", CONTRACT_ROWS)
def test_inputs_not_modified(rid: str) -> None:
    cols = _columns(rid)
    before = [c.copy() for c in cols]
    _call(rid, cols)
    for b, c in zip(before, cols, strict=True):
        assert np.array_equal(b, c, equal_nan=True)


@pytest.mark.parametrize("rid", CONTRACT_ROWS)
def test_nan_propagates_elementwise(rid: str) -> None:
    cols = _columns(rid)
    ref = _call(rid, cols)
    for i in range(len(cols)):
        poisoned = [c.copy() for c in cols]
        poisoned[i][0] = np.nan
        got = _call(rid, poisoned)
        for r, g in zip(ref, got, strict=True):
            g = np.broadcast_to(g, cols[0].shape)
            assert np.isnan(g[0]), f"{rid}: NaN in input {i} did not reach the output"
            assert _same(g[1:], np.broadcast_to(r, cols[0].shape)[1:])


@pytest.mark.parametrize("rid", CONTRACT_ROWS)
def test_float32_preserved(rid: str) -> None:
    cols = [c.astype(np.float32) for c in _columns(rid)]
    with np.errstate(all="ignore"):
        got = _call(rid, cols)
    for g in got:
        assert g.dtype == np.float32, f"{rid}: float32 inputs gave {g.dtype}"


@pytest.mark.parametrize("rid", CONTRACT_ROWS)
def test_broadcasting(rid: str) -> None:
    cols = _columns(rid)
    n = cols[0].shape[0]
    ref = _call(rid, cols)
    # every input as a column vector: same values, shape (n, 1)
    got = _call(rid, [c[:, None] for c in cols])
    for r, g in zip(ref, got, strict=True):
        assert g.shape == (n, 1)
        assert _same(g[:, 0], np.broadcast_to(r, (n,)))
    # one scalar input against arrays: case k of the scalar row equals the full result
    for k in range(n if len(cols) > 1 else 0):
        mixed = [cols[0][k], *[np.full(n, c[k]) for c in cols[1:]]]
        got = _call(rid, mixed)
        for r, g in zip(ref, got, strict=True):
            assert g.shape == (n,)
            assert _same(g, np.full(n, np.broadcast_to(r, (n,))[k]))
