# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Properties of the solar rows (registry ``property`` lists of
solar.sunrise_hour_angle, solar.sunrise_sunset_times, solar.day_length) on their
domain: |phi| <= 1.55 rad and |delta| <= 0.41 rad (|C31| >= 1e-4, SDR-027 A).
Closeness tolerances only absorb floating-point rounding of statements proved over
the reals."""

from __future__ import annotations

import json
import math
import struct
from pathlib import Path

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core.equations import day_length, sunrise_hour_angle, sunrise_sunset

pytestmark = pytest.mark.property
PROP = settings(deadline=None, max_examples=200)

LAT = st.floats(-1.55, 1.55)
DECL = st.floats(-0.41, 0.41)
EPS = 1e-12


@PROP
@given(LAT, DECL)
def test_hour_angle_bounds(phi: float, delta: float) -> None:
    w = sunrise_hour_angle(phi, delta)
    assert 0.0 <= w <= math.pi


@PROP
@given(LAT)
def test_equinox_and_equator_give_quarter_turn(x: float) -> None:
    assert sunrise_hour_angle(x, 0.0) == pytest.approx(math.pi / 2, abs=EPS)
    assert sunrise_hour_angle(0.0, max(min(x, 0.41), -0.41)) == pytest.approx(
        math.pi / 2, abs=EPS
    )


@PROP
@given(LAT, DECL)
def test_sun_on_horizon_at_the_hour_angle(phi: float, delta: float) -> None:
    # defining property on the normal branch |tan(phi) tan(delta)| <= 1
    if abs(math.tan(phi) * math.tan(delta)) > 1.0:
        return
    w = sunrise_hour_angle(phi, delta)
    c31 = math.cos(phi) * math.cos(delta)
    c33 = math.sin(phi) * math.sin(delta)
    assert c31 * math.cos(w) + c33 == pytest.approx(0.0, abs=1e-9)


@PROP
@given(LAT, DECL)
def test_hemisphere_symmetry(phi: float, delta: float) -> None:
    assert sunrise_hour_angle(-phi, delta) == pytest.approx(
        math.pi - sunrise_hour_angle(phi, delta), abs=EPS
    )


@PROP
@given(LAT, DECL)
def test_invariant_under_grass_sign_flip(phi: float, delta: float) -> None:
    # GRASS r.sun negates latitude and declination; only sin*sin and cos*cos enter
    assert sunrise_hour_angle(-phi, -delta) == sunrise_hour_angle(phi, delta)


@PROP
@given(st.floats(0.01, 1.55), DECL, DECL)
def test_longer_days_toward_summer_north(phi: float, d1: float, d2: float) -> None:
    lo, hi = sorted((d1, d2))
    assert sunrise_hour_angle(phi, lo) <= sunrise_hour_angle(phi, hi) + EPS
    assert day_length(phi, lo) <= day_length(phi, hi) + 1e-10


@PROP
@given(st.floats(-1.55, -0.01), DECL, DECL)
def test_shorter_days_toward_june_south(phi: float, d1: float, d2: float) -> None:
    lo, hi = sorted((d1, d2))
    assert sunrise_hour_angle(phi, lo) >= sunrise_hour_angle(phi, hi) - EPS


@PROP
@given(LAT, DECL)
def test_sunrise_sunset_bounds_and_sum(phi: float, delta: float) -> None:
    t_r, t_s = sunrise_sunset(phi, delta)
    assert 0.0 <= t_r <= 12.0 <= t_s <= 24.0
    assert t_r + t_s == pytest.approx(24.0, abs=1e-12)


def test_sunrise_sunset_branches() -> None:
    assert tuple(sunrise_sunset(0.7, 0.0)) == pytest.approx((6.0, 18.0), abs=1e-12)
    assert tuple(sunrise_sunset(1.5, 0.4)) == (0.0, 24.0)  # polar day: clamp to -1
    assert tuple(sunrise_sunset(1.5, -0.4)) == (12.0, 12.0)  # polar night: clamp to 1


@PROP
@given(LAT, DECL)
def test_day_length_bounds_and_closed_form(phi: float, delta: float) -> None:
    n = day_length(phi, delta)
    t_r, t_s = sunrise_sunset(phi, delta)
    assert 0.0 <= n <= 24.0
    assert n == pytest.approx(t_s - t_r, abs=1e-12)
    assert n == pytest.approx(
        24.0 * sunrise_hour_angle(phi, delta) / math.pi, abs=1e-12
    )


@PROP
@given(LAT, DECL)
def test_day_length_hemisphere_complement(phi: float, delta: float) -> None:
    assert day_length(-phi, delta) + day_length(phi, delta) == pytest.approx(
        24.0, abs=1e-12
    )


@PROP
@given(LAT)
def test_equinox_twelve_hours(phi: float) -> None:
    assert day_length(phi, 0.0) == pytest.approx(12.0, abs=1e-12)


def test_arrays_match_scalars() -> None:
    phi = np.linspace(-1.5, 1.5, 7)
    delta = np.linspace(-0.4, 0.4, 7)
    got = day_length(phi[:, None], delta[None, :])
    assert got.shape == (7, 7)
    for i, p in enumerate(phi):
        for j, d in enumerate(delta):
            assert got[i, j] == day_length(float(p), float(d))


# The registry symbols of these three rows carry a decision note after the name
# ("day_length (SDR-028 A, approved 2026-11-15)"), so tests/refvec/test_python_core.py
# cannot resolve them until the registry is corrected; check the vectors here with the
# bare names meanwhile.
VECTOR_ROWS = {
    "solar.sunrise_hour_angle": sunrise_hour_angle,
    "solar.sunrise_sunset_times": sunrise_sunset,
    "solar.day_length": day_length,
}


def _f64(bits: str) -> float:
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


@pytest.mark.parametrize("rid", sorted(VECTOR_ROWS))
def test_matches_canonical_vectors(rid: str) -> None:
    data = json.loads(
        (Path(__file__).parents[2] / "equations/refvec/solar.json").read_text()
    )
    (entry,) = [e for e in data["equations"] if e["id"] == rid]
    tol = entry["tolerance"]
    fn = VECTOR_ROWS[rid]
    xs = [[_f64(c["in"][k]["bits"]) for k in entry["inputs"]] for c in entry["cases"]]
    ys = [[_f64(c["out"][k]["bits"]) for k in entry["outputs"]] for c in entry["cases"]]
    cols = [np.array(col) for col in zip(*xs, strict=True)]
    arr = fn(*cols)
    arr = list(arr) if isinstance(arr, tuple) else [arr]
    for i, (x, y) in enumerate(zip(xs, ys, strict=True)):
        got = fn(*x)
        got = list(got) if isinstance(got, tuple) else [got]
        for j, want in enumerate(y):
            for g in (float(got[j]), float(arr[j][i])):
                assert abs(g - want) <= tol["abs"] + tol["rel"] * abs(want), (
                    rid,
                    i,
                    g,
                    want,
                )
