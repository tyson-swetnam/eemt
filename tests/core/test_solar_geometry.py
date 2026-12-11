# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Rows solar.day_angle and solar.declination in eemt_core (moved from
eemt_workflow.dem, wave 3).

* the Lean reference vectors (equations/refvec/solar.json), read here directly so the
  check does not depend on the registry status of the rows;
* characterisation: the core functions equal the expressions eemt_workflow.dem carried
  before the move (float64, rel 1e-12; in fact bit-equal), on seeded inputs;
* the registry properties of solar.day_angle (W, M, B, L) and the bound of the
  declination, and the core contract (float32 kept, NaN propagates, broadcasting).
"""

from __future__ import annotations

import json
import math
import struct
from pathlib import Path

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core import equations as eq

REPO = Path(__file__).resolve().parents[2]
PROP = settings(deadline=None, max_examples=200)


def _vectors(row: str) -> tuple[list[float], list[float], dict[str, float]]:
    data = json.loads((REPO / "equations" / "refvec" / "solar.json").read_text())
    (e,) = [x for x in data["equations"] if x["id"] == row]

    def f(c: dict) -> float:
        return struct.unpack(">d", bytes.fromhex(c["bits"][2:]))[0]

    (iname,) = e["inputs"]
    (oname,) = e["outputs"]
    xs = [f(c["in"][iname]) for c in e["cases"]]
    ys = [f(c["out"][oname]) for c in e["cases"]]
    return xs, ys, e["tolerance"]


@pytest.mark.parametrize(
    ("row", "fn"),
    [("solar.day_angle", eq.day_angle), ("solar.declination", eq.declination)],
)
def test_against_lean_vectors(row: str, fn) -> None:
    xs, ys, tol = _vectors(row)
    assert xs
    for x, want in zip(xs, ys, strict=True):
        got = float(fn(x))
        assert abs(got - want) <= tol["abs"] + tol["rel"] * abs(want), (row, x)
    np.testing.assert_allclose(fn(np.array(xs)), ys, rtol=1e-12, atol=1e-12)


@pytest.mark.parametrize(
    ("row", "fn"),
    [("solar.day_angle", eq.day_angle), ("solar.declination", eq.declination)],
)
def test_registered(row: str, fn) -> None:
    assert row in fn.__eemt_equations__
    assert fn.__module__ == "eemt_core._solar"


# --- characterisation against the pre-move eemt_workflow.dem expressions ------------


def _legacy_day_angle(j):
    # eemt_workflow/dem.py before the move (wave 2, drivers lane)
    return 2.0 * math.pi * np.asarray(j, dtype=np.float64)[()] / 365.25


def _legacy_declination(jp):
    jp = np.asarray(jp, dtype=np.float64)
    return np.arcsin(0.3978 * np.sin(jp - 1.4 + 0.0355 * np.sin(jp - 0.0489)))[()]


def test_characterisation_matches_the_dem_module_expressions() -> None:
    rng = np.random.default_rng(20261210)
    days = np.concatenate(
        [np.arange(1, 367, dtype=np.float64), rng.uniform(1, 366, 500)]
    )
    np.testing.assert_allclose(
        eq.day_angle(days), _legacy_day_angle(days), rtol=1e-12, atol=0
    )
    jp = rng.uniform(0.0, 2.0 * math.pi, 1000)
    np.testing.assert_allclose(
        eq.declination(jp), _legacy_declination(jp), rtol=1e-12, atol=1e-15
    )
    # integer day numbers (as eemt_workflow.dem passes them) give float64 results
    for d in (1, 79, 172, 355, 365):
        assert eq.day_angle(d) == _legacy_day_angle(d)
        assert eq.declination(eq.day_angle(d)) == _legacy_declination(
            _legacy_day_angle(d)
        )


def test_solstice_and_equinox_values() -> None:
    # Hofierka and Suri 2002 Eq. (15) by hand: day 172 about +23.4 deg, day 355 about
    # -23.4 deg, day 79 (20 March) near 0.
    assert math.degrees(eq.declination(eq.day_angle(172))) == pytest.approx(
        23.44, abs=0.05
    )
    assert math.degrees(eq.declination(eq.day_angle(355))) == pytest.approx(
        -23.44, abs=0.05
    )
    assert abs(math.degrees(eq.declination(eq.day_angle(79)))) < 0.6


# --- registry properties ------------------------------------------------------------


@PROP
@given(st.floats(1.0, 365.0), st.floats(1.0, 365.0))
def test_day_angle_monotone_and_bounded(a: float, b: float) -> None:
    """solar.day_angle M (strictly increasing) and B (in (0, 2 pi) on [1, 365])."""
    ja, jb = eq.day_angle(a), eq.day_angle(b)
    assert 0.0 < ja < 2.0 * math.pi
    if a < b:
        assert ja < jb


def test_day_angle_limits() -> None:
    """solar.day_angle L: dayAngle 0 = 0 and dayAngle 365.25 = 2 pi."""
    assert eq.day_angle(0.0) == 0.0
    assert eq.day_angle(365.25) == pytest.approx(2.0 * math.pi, rel=1e-15)


@PROP
@given(st.floats(-10.0, 20.0))
def test_declination_bound(jp: float) -> None:
    """|delta| <= asin(0.3978) for every day angle (|sin| <= 1)."""
    assert abs(eq.declination(jp)) <= math.asin(0.3978) + 1e-15


# --- core contract --------------------------------------------------------------------


def test_float32_nan_and_broadcasting() -> None:
    d32 = np.array([1.0, 172.0, np.nan], dtype=np.float32)
    a = eq.day_angle(d32)
    assert a.dtype == np.float32 and np.isnan(a[2]) and not np.isnan(a[:2]).any()
    s = eq.declination(a)
    assert s.dtype == np.float32 and np.isnan(s[2])
    grid = eq.declination(eq.day_angle(np.arange(1, 7, dtype=np.float64).reshape(2, 3)))
    assert grid.shape == (2, 3)
    assert isinstance(eq.day_angle(10.0), np.floating)
    days = np.array([5.0, 6.0])
    before = days.copy()
    eq.declination(eq.day_angle(days))
    np.testing.assert_array_equal(days, before)
