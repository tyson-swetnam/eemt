# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Aggregation rows (eemt_core.aggregate): the canonical vectors through the linear
daily series they are generated on, and the properties of the rows (calendar
partition, bounds, linearity, day weighting, SDR-041 A complete periods)."""

from __future__ import annotations

import json
import struct
from pathlib import Path
from typing import Any

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from eemt_core.aggregate import (
    annual_mean_weighted,
    annual_rate_to_period,
    annual_sum,
    monthly_mean,
    monthly_sum,
)
from eemt_core.calendar import MONTH_DAYS_NONLEAP, Calendar, days_in_year, month_days

PROP = settings(deadline=None, max_examples=100)
REFVEC = Path(__file__).resolve().parents[2] / "equations" / "refvec" / "time.json"


# --- canonical vectors -------------------------------------------------------------
# The vectors of time.monthly_sum, time.monthly_mean and time.annual_sum are generated
# on the linear daily series x_d = a + b d (d = 1..N), so their inputs are (a, b,
# calendar[, month]), not the arguments of the Lean kernels (calendar, series[, month]).
# tests/refvec/test_python_core.py calls the symbol with the vector inputs positionally
# and cannot exercise these rows; this adapter builds the series and calls the core.


def _f64(bits: str) -> float:
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


def _entry(rid: str) -> dict[str, Any]:
    (e,) = [e for e in json.loads(REFVEC.read_text())["equations"] if e["id"] == rid]
    return e


def _series(a: float, b: float, calendar: int) -> np.ndarray:
    d = np.arange(1, int(days_in_year(calendar)) + 1, dtype=np.float64)
    return a + b * d


@pytest.mark.parametrize(
    "rid", ["time.monthly_sum", "time.monthly_mean", "time.annual_sum"]
)
def test_series_rows_match_canonical_vectors(rid: str) -> None:
    e = _entry(rid)
    tol = e["tolerance"]
    fn = {"time.monthly_sum": monthly_sum, "time.monthly_mean": monthly_mean}.get(rid)
    for case in e["cases"]:
        x = {k: _f64(v["bits"]) for k, v in case["in"].items()}
        want = _f64(case["out"][e["outputs"][0]]["bits"])
        cal = int(x["calendar"])
        series = _series(x["a"], x["b"], cal)
        got = (
            annual_sum(cal, series) if fn is None else fn(cal, series, int(x["month"]))
        )
        assert abs(float(got) - want) <= tol["abs"] + tol["rel"] * abs(want), (
            case["name"],
            float(got),
            want,
        )


# --- monthly and annual sums -------------------------------------------------------

CAL = st.sampled_from(list(Calendar))
MONTH = st.integers(1, 12)


def _year(cal: Calendar, elements: Any = None) -> st.SearchStrategy[np.ndarray]:
    return hnp.arrays(
        np.float64,
        (int(days_in_year(cal)), 3),
        elements=st.floats(-1e4, 1e4) if elements is None else elements,
    )


@st.composite
def year_series(draw: st.DrawFn, nonneg: bool = False) -> tuple[Calendar, np.ndarray]:
    cal = draw(CAL)
    lo = 0.0 if nonneg else -1e4
    return cal, draw(_year(cal, st.floats(lo, 1e4)))


@PROP
@given(year_series())
def test_months_partition_the_annual_sum(cs: tuple[Calendar, np.ndarray]) -> None:
    cal, x = cs
    total = annual_sum(cal, x)
    by_month = sum(monthly_sum(cal, x, m) for m in range(1, 13))
    assert np.allclose(total, by_month, rtol=1e-12, atol=1e-8)
    assert np.allclose(total, x.sum(axis=0), rtol=1e-12, atol=1e-8)


@PROP
@given(year_series(nonneg=True), MONTH)
def test_nonnegative_series_nonnegative_totals(
    cs: tuple[Calendar, np.ndarray], m: int
) -> None:
    cal, x = cs
    assert np.all(monthly_sum(cal, x, m) >= 0.0)
    assert np.all(annual_sum(cal, x) >= 0.0)


@PROP
@given(year_series(), MONTH, st.floats(-10.0, 10.0))
def test_monthly_sum_bounds_and_linearity(
    cs: tuple[Calendar, np.ndarray], m: int, c: float
) -> None:
    cal, x = cs
    n = month_days(cal, m)
    s = monthly_sum(cal, x, m)
    assert np.all(s <= n * x.max(axis=0) + 1e-8) and np.all(
        s >= n * x.min(axis=0) - 1e-8
    )
    y = x[::-1]
    lin = monthly_sum(cal, c * x + y, m)
    assert np.allclose(lin, c * s + monthly_sum(cal, y, m), rtol=1e-11, atol=1e-6)


@PROP
@given(year_series(), MONTH)
def test_monthly_mean_times_days_is_the_sum(
    cs: tuple[Calendar, np.ndarray], m: int
) -> None:
    cal, x = cs
    mean = monthly_mean(cal, x, m)
    assert np.allclose(
        mean * month_days(cal, m), monthly_sum(cal, x, m), rtol=1e-14, atol=1e-9
    )
    first = sum(MONTH_DAYS_NONLEAP.days[: m - 1]) if cal == Calendar.NONLEAP else None
    if first is not None:
        block = x[first : first + MONTH_DAYS_NONLEAP(m)]
        assert np.all(block.min(axis=0) - 1e-9 <= mean)
        assert np.all(mean <= block.max(axis=0) + 1e-9)


@PROP
@given(CAL, MONTH, st.floats(-1e4, 1e4))
def test_constant_series_mean(cal: Calendar, m: int, c: float) -> None:
    x = np.full(int(days_in_year(cal)), c)
    assert np.isclose(monthly_mean(cal, x, m), c, rtol=1e-14, atol=1e-12)


def test_incomplete_month_is_nan_sdr041() -> None:
    x = np.ones((365, 2))
    x[150, 0] = np.nan  # May 31 of a non-leap year, first cell only
    may, june = monthly_sum(0, x, 5), monthly_sum(0, x, 6)
    assert np.isnan(may[0]) and may[1] == 31.0
    assert np.all(june == 30.0)
    assert np.isnan(annual_sum(0, x)[0]) and annual_sum(0, x)[1] == 365.0


def test_series_contract() -> None:
    x = np.arange(2 * 365, dtype=np.float32).reshape(2, 365)
    before = x.copy()
    got = monthly_sum(0, x, 2, axis=1)
    assert got.dtype == np.float32 and got.shape == (2,)
    assert np.array_equal(x, before)
    assert monthly_sum(0, x.T, 2)[0] == got[0]
    with pytest.raises(ValueError):
        monthly_sum(2, np.zeros(366), 1)  # Daymet leap years have 365 days
    with pytest.raises(ValueError):
        monthly_sum(0, np.zeros(365), 13)
    with pytest.raises(ValueError):
        monthly_sum(np.array([0, 1]), np.zeros(365), 1)
    with pytest.raises(TypeError):
        monthly_sum(0, 1.0, 1)


@pytest.mark.parametrize("bad", [5.5, 4.999, np.inf, -np.inf])
def test_non_integral_month_or_calendar_raises(bad: float) -> None:
    # Before: int() truncated, so monthly_sum(0, x, 5.5) returned May.
    x = np.arange(365.0)
    with pytest.raises(ValueError, match="integer-valued"):
        monthly_sum(0, x, bad)
    with pytest.raises(ValueError, match="integer-valued"):
        monthly_mean(0, x, bad)
    with pytest.raises(ValueError, match="integer-valued"):
        annual_sum(bad, x)
    with pytest.raises(ValueError, match="must not be NaN"):
        monthly_sum(0, x, np.nan)
    with pytest.raises(TypeError):
        monthly_sum(0, x, "5")
    # Integer-valued floats are still indices, as in eemt_core.calendar.
    assert monthly_sum(0.0, x, 5.0) == monthly_sum(0, x, 5)
    assert monthly_sum(np.float32(0), x, np.int16(5)) == monthly_sum(0, x, 5)
    with np.errstate(all="raise"):
        annual_sum(1, np.linspace(0.0, 30.0, 366))


# --- day-weighted annual mean ---------------------------------------------------------


@PROP
@given(CAL, hnp.arrays(np.float64, (12, 4), elements=st.floats(-60.0, 60.0)))
def test_weighted_mean_between_extremes(cal: Calendar, xbar: np.ndarray) -> None:
    w = annual_mean_weighted(cal, xbar)
    assert np.all(xbar.min(axis=0) - 1e-12 <= w) and np.all(
        w <= xbar.max(axis=0) + 1e-12
    )
    assert np.array_equal(w, annual_mean_weighted(cal, *xbar))


@PROP
@given(year_series())
def test_weighted_mean_of_monthly_means_is_the_daily_mean(
    cs: tuple[Calendar, np.ndarray],
) -> None:
    cal, x = cs
    means = [monthly_mean(cal, x, m) for m in range(1, 13)]
    got = annual_mean_weighted(cal, *means)
    assert np.allclose(got, x.mean(axis=0), rtol=1e-11, atol=1e-9)


@PROP
@given(CAL, st.floats(-60.0, 60.0))
def test_weighted_mean_constant(cal: Calendar, c: float) -> None:
    assert np.isclose(annual_mean_weighted(cal, *([c] * 12)), c, rtol=1e-14, atol=1e-12)


def test_weighted_mean_witness_sdr039() -> None:
    feb = [0.0, 1.0] + [0.0] * 10
    assert annual_mean_weighted(Calendar.NONLEAP, *feb) == 28.0 / 365.0
    assert annual_mean_weighted(np.float32(0.0), *np.float32(feb)).dtype == np.float32
    with pytest.raises(TypeError):
        annual_mean_weighted(0, *feb[:11])


@pytest.mark.parametrize(
    "cal", [0.0, np.float64(0.0), np.array([0.0, 2.0]), np.array([np.nan, 1.0])]
)
def test_weighted_mean_keeps_float32_with_a_float64_calendar(cal: Any) -> None:
    # Before: day counts from a float64 calendar code promoted float32 means to float64.
    means = np.linspace(1.0, 12.0, 12, dtype=np.float32)
    got = annual_mean_weighted(cal, means)
    assert np.asarray(got).dtype == np.float32
    stacked = np.repeat(means[:, None], 2, axis=1)
    assert np.asarray(annual_mean_weighted(cal, stacked)).dtype == np.float32
    want = annual_mean_weighted(0, means.astype(np.float64))
    first = np.asarray(got).reshape(-1)[0]
    if np.isnan(np.asarray(cal, dtype=float).reshape(-1)[0]):
        assert np.isnan(first)  # a NaN calendar code still gives NaN
    else:
        assert np.isclose(first, want, rtol=1e-6)


# --- annual rate to a period -------------------------------------------------------


@PROP
@given(st.floats(0.0, 3000.0), CAL)
def test_monthly_shares_sum_to_the_annual_rate(r: float, cal: Calendar) -> None:
    n_year = int(days_in_year(cal))
    shares = [
        annual_rate_to_period(r, month_days(cal, m), n_year) for m in range(1, 13)
    ]
    assert np.isclose(sum(shares), r, rtol=1e-14, atol=1e-12)


@PROP
@given(st.floats(0.0, 3000.0), st.integers(1, 365))
def test_share_bounds(r: float, n: int) -> None:
    a = annual_rate_to_period(r, n, 365.0)
    assert 0.0 <= a <= r * (1 + 1e-15)
