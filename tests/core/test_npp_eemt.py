# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_core NPP and EEMT equations (src/eemt_core/_npp_eemt.py).

Agreement with the Lean reference vectors is tested in tests/refvec/test_python_core.py;
this module checks the registry properties over the domain (hypothesis) and the array
contract: NaN propagation, float32 preservation, broadcasting, no input mutation and no
floating-point warning on in-domain inputs.
"""

from __future__ import annotations

import math
import warnings
from collections.abc import Callable, Sequence
from typing import Any

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core import equations as eq

prop = pytest.mark.property
SET = settings(max_examples=300, deadline=None)

temp = st.floats(-60.0, 60.0)
precip_yr = st.floats(0.0, 10000.0)
month_mm = st.floats(0.0, 3000.0)
DAYS = [31.0, 28.0, 31.0, 30.0, 31.0, 30.0, 31.0, 31.0, 30.0, 31.0, 30.0, 31.0]


def close(a: Any, b: Any, rel: float = 1e-12, abs_: float = 1e-9) -> bool:
    return bool(np.all(np.abs(np.asarray(a) - np.asarray(b)) <= abs_ + rel * np.abs(b)))


def _trad_sample() -> list[list[float]]:
    t = [[-5.0 + 3.0 * i, 10.0, 25.0] for i in range(12)]
    ppt = [[50.0, 10.0, 200.0] for _ in range(12)]
    pet = [[20.0, 30.0, 100.0] for _ in range(12)]
    d = [[x, x, x] for x in DAYS]
    return t + ppt + pet + d


CASES: list[tuple[Callable[..., Any], Sequence[Sequence[float]]]] = [
    (eq.npp_lieth_temp, [[-60.0, 15.0, 60.0]]),
    (eq.npp_lieth_precip, [[0.0, 850.0, 10000.0]]),
    (eq.npp_miami, [[-60.0, 15.0, 60.0], [0.0, 1430.0, 10000.0]]),
    (eq.npp_trad_annual, _trad_sample()),
    (eq.npp_topo, [[0.0, 1500.0, 4500.0], [-1.0, 0.5, 1.0]]),
    (eq.e_bio, [[0.0, 634.954, 5000.0]]),
    (eq.delta_t, [[-60.0, 0.0, 60.0]]),
    (eq.e_ppt, [[0.0, 100.0, 3000.0], [10.0, 15.0, 60.0]]),
    (eq.e_ppt_trad, [[100.0, 20.0, 3000.0], [50.0, 30.0, 0.0], [15.0, 20.0, -5.0]]),
    (eq.eemt, [[0.0, 1e6, 1e9], [0.0, 2.2e6, 1e9]]),
    (eq.eemt_annual, [[1e6 * (i + 1), 0.0, 1e9] for i in range(24)]),
    (eq.eemt_regime, [[0.0, 70.0, 10000.0]]),
]
IDS = [f.__name__ for f, _ in CASES]


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_quiet_in_domain(fn: Callable[..., Any], sample: Any) -> None:
    args = [np.array(s, dtype=np.float64) for s in sample]
    with warnings.catch_warnings(), np.errstate(all="raise"):
        warnings.simplefilter("error")
        out = np.asarray(fn(*args))
    assert np.all(np.isfinite(out))


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_float32_preserved(fn: Callable[..., Any], sample: Any) -> None:
    args = [np.array(s, dtype=np.float32) for s in sample]
    assert np.asarray(fn(*args)).dtype == np.float32
    mixed = [args[0]] + [float(s[0]) for s in sample[1:]]
    assert np.asarray(fn(*mixed)).dtype == np.float32


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_integers_become_float64(fn: Callable[..., Any], sample: Any) -> None:
    args = [np.round(np.array(s)).astype(np.int64) for s in sample]
    assert np.asarray(fn(*args)).dtype == np.float64


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_nan_propagates(fn: Callable[..., Any], sample: Any) -> None:
    for k in range(len(sample)):
        args = [np.array(s, dtype=np.float64) for s in sample]
        args[k][1] = np.nan
        out = np.asarray(fn(*args))
        assert np.isnan(out[1]), (fn.__name__, k)
        assert np.all(np.isfinite(np.delete(out, 1))), (fn.__name__, k)


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_broadcasting_and_no_mutation(fn: Callable[..., Any], sample: Any) -> None:
    args = [np.array(s, dtype=np.float64) for s in sample]
    shaped = [
        a.reshape(3, 1) if i == 0 else a[:1].reshape(1, 1) * np.ones((1, 4))
        for i, a in enumerate(args)
    ]
    before = [a.copy() for a in shaped]
    want = np.broadcast_shapes(*(a.shape for a in shaped))
    assert np.asarray(fn(*shaped)).shape == want
    for a, b in zip(shaped, before, strict=True):
        assert np.array_equal(a, b)


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_scalar_in_scalar_out(fn: Callable[..., Any], sample: Any) -> None:
    assert np.asarray(fn(*[s[1] for s in sample])).ndim == 0


@pytest.mark.parametrize(("fn", "sample"), CASES, ids=IDS)
def test_list_inputs(fn: Callable[..., Any], sample: Any) -> None:
    got = np.asarray(fn(*[list(s) for s in sample]))
    want = np.asarray(fn(*[np.array(s, dtype=np.float64) for s in sample]))
    assert got.dtype == np.float64
    assert np.array_equal(got, want)


@pytest.mark.parametrize("n_args", [0, 3, 47])
def test_trad_annual_rejects_ragged_records(n_args: int) -> None:
    with pytest.raises(TypeError):
        eq.npp_trad_annual(*([1.0] * n_args))


@pytest.mark.parametrize("n_args", [0, 23])
def test_eemt_annual_rejects_ragged_records(n_args: int) -> None:
    with pytest.raises(TypeError):
        eq.eemt_annual(*([1.0] * n_args))


# ------------------------------------------------------------------- Lieth / Miami


@prop
@SET
@given(temp, temp)
def test_lieth_temp_bounds_and_monotone(t1: float, t2: float) -> None:
    lo, hi = sorted((t1, t2))
    a, b = eq.npp_lieth_temp(lo), eq.npp_lieth_temp(hi)
    assert 0.0 < a <= b < 3000.0


def test_lieth_temp_midpoint() -> None:
    assert close(eq.npp_lieth_temp(1.315 / 0.119), 1500.0, rel=1e-15, abs_=0.0)


@prop
@SET
@given(precip_yr, precip_yr)
def test_lieth_precip_bounds_monotone_subadditive(p1: float, p2: float) -> None:
    lo, hi = sorted((p1, p2))
    a, b = eq.npp_lieth_precip(lo), eq.npp_lieth_precip(hi)
    assert 0.0 <= a <= b < 3000.0
    if p1 > 1.0 and p2 > 1.0:  # strictly subadditive: evaluate on the annual total
        assert eq.npp_lieth_precip(p1 + p2) < a + b
    assert eq.npp_lieth_precip(0.0) == 0.0


@prop
@SET
@given(temp, precip_yr)
def test_miami_is_min_of_branches(t: float, p: float) -> None:
    m = eq.npp_miami(t, p)
    a, b = eq.npp_lieth_temp(t), eq.npp_lieth_precip(p)
    assert m == min(a, b)
    assert 0.0 <= m < 3000.0
    assert eq.npp_miami(t, 0.0) == 0.0


# --------------------------------------------------------------------- NPP_TRAD


def _records(
    ts: Sequence[float], ppt: Sequence[float], pet: Sequence[float]
) -> list[float]:
    return [*ts, *ppt, *pet, *DAYS]


@prop
@SET
@given(
    st.lists(temp, min_size=12, max_size=12),
    st.lists(month_mm, min_size=12, max_size=12),
    st.lists(month_mm, min_size=12, max_size=12),
)
def test_npp_trad_bounds(ts: list[float], ppt: list[float], pet: list[float]) -> None:
    v = eq.npp_trad_annual(*_records(ts, ppt, pet))
    assert 0.0 <= v < 3000.0
    assert (v == 0.0) == (not any(p > e for p, e in zip(ppt, pet, strict=True)))


@prop
@SET
@given(temp)
def test_npp_trad_all_wet_constant_t_is_lieth(t: float) -> None:
    v = eq.npp_trad_annual(*_records([t] * 12, [100.0] * 12, [10.0] * 12))
    assert close(v, eq.npp_lieth_temp(t), rel=1e-12, abs_=1e-12)


@prop
@SET
@given(
    st.lists(temp, min_size=12, max_size=12),
    st.lists(month_mm, min_size=12, max_size=12),
    st.lists(month_mm, min_size=12, max_size=12),
    st.integers(0, 11),
    st.floats(0.0, 20.0),
)
def test_npp_trad_monotone(
    ts: list[float], ppt: list[float], pet: list[float], i: int, dt: float
) -> None:
    base = eq.npp_trad_annual(*_records(ts, ppt, pet))
    warmer = list(ts)
    warmer[i] = min(60.0, ts[i] + dt)
    assert eq.npp_trad_annual(*_records(warmer, ppt, pet)) >= base
    wetter = list(ppt)
    wetter[i] = pet[i] + 1.0  # month i becomes (or stays) wet
    assert eq.npp_trad_annual(*_records(ts, wetter, pet)) >= base - 1e-12


def test_npp_trad_mask_jumps_at_ppt_eq_pet() -> None:
    dry = eq.npp_trad_annual(*_records([15.0] * 12, [50.0] * 12, [50.0] * 12))
    assert dry == 0.0  # PPT = PET is not a wet month


def test_npp_trad_daily_records() -> None:
    n = 365
    t, ppt, pet, d = [15.0] * n, [2.0] * n, [1.0] * n, [1.0] * n
    assert close(eq.npp_trad_annual(*t, *ppt, *pet, *d), eq.npp_lieth_temp(15.0))


# --------------------------------------------------------------------- NPP_TOPO


@prop
@SET
@given(st.floats(0.0, 4500.0), st.floats(-1.0, 1.0))
def test_npp_topo_floor(z: float, n: float) -> None:
    v = eq.npp_topo(z, n)
    lin = 0.39 * z + 346.0 * n - 187.0
    assert v >= 100.0
    assert v == max(100.0, lin)
    assert (v == 100.0) == (lin <= 100.0)
    assert v <= max(100.0, 0.39 * z + 159.0) + 1e-9


def test_npp_topo_negative_legacy_witness() -> None:
    assert eq.npp_topo(400.0, -0.5) == 100.0  # legacy value -204


# ----------------------------------------------------------------------- energies


@prop
@SET
@given(st.floats(0.0, 5000.0), st.floats(0.0, 5000.0))
def test_e_bio_linear(a: float, b: float) -> None:
    assert close(eq.e_bio(a + b), eq.e_bio(a) + eq.e_bio(b), rel=1e-12, abs_=1e-6)
    assert close(eq.e_bio(a), a * 22000.0, rel=1e-15, abs_=1e-300)  # subnormal a/1000
    assert eq.e_bio(0.0) == 0.0


@prop
@SET
@given(temp)
def test_e_bio_of_lieth_below_66mj(t: float) -> None:
    assert 0.0 < eq.e_bio(eq.npp_lieth_temp(t)) < 66e6


@prop
@SET
@given(temp, temp)
def test_delta_t_max_and_lipschitz(t1: float, t2: float) -> None:
    a, b = eq.delta_t(t1), eq.delta_t(t2)
    assert a == max(0.0, t1) and a >= 0.0
    assert abs(a - b) <= abs(t1 - t2)


@prop
@SET
@given(month_mm, st.floats(0.0, 60.0))
def test_e_ppt_nonneg_and_bilinear(f: float, dt: float) -> None:
    v = eq.e_ppt(f, dt)
    assert v >= 0.0
    assert close(eq.e_ppt(2.0 * f, dt), 2.0 * v, rel=1e-15, abs_=1e-300)  # subnormals
    assert eq.e_ppt(0.0, dt) == 0.0 and eq.e_ppt(f, 0.0) == 0.0


@prop
@SET
@given(month_mm, month_mm, temp)
def test_e_ppt_trad_bounds_and_cases(ppt: float, pet: float, t: float) -> None:
    v = eq.e_ppt_trad(ppt, pet, t)
    assert v >= 0.0
    if ppt <= pet or t <= 0.0:
        assert v == 0.0
    elif ppt - pet > 1e-6 and t > 1e-6:
        assert v > 0.0
    assert close(v, eq.e_ppt(max(0.0, ppt - pet), eq.delta_t(t)), rel=0.0, abs_=0.0)


@prop
@SET
@given(month_mm, month_mm, temp, st.floats(0.0, 100.0))
def test_e_ppt_trad_monotone(ppt: float, pet: float, t: float, d: float) -> None:
    v = eq.e_ppt_trad(ppt, pet, t)
    assert eq.e_ppt_trad(ppt + d, pet, t) >= v
    assert eq.e_ppt_trad(ppt, pet + d, t) <= v
    assert eq.e_ppt_trad(ppt, pet, min(60.0, t + d)) >= v


@prop
@SET
@given(st.floats(0.0, 1e9), st.floats(0.0, 1e9))
def test_eemt_is_sum_in_mj(a: float, b: float) -> None:
    v = eq.eemt(a, b)
    assert v >= 0.0
    assert close(v * 1e6, a + b, rel=1e-15, abs_=1e-6)


@prop
@SET
@given(
    st.lists(st.floats(0.0, 1e9), min_size=12, max_size=12),
    st.lists(st.floats(0.0, 1e9), min_size=12, max_size=12),
)
def test_eemt_annual_is_sum_of_months(ppt: list[float], bio: list[float]) -> None:
    v = eq.eemt_annual(*ppt, *bio)
    assert v >= 0.0
    monthly = sum(eq.eemt(a, b) for a, b in zip(ppt, bio, strict=True))
    assert close(v / 1e6, monthly, rel=1e-12, abs_=1e-9)


@prop
@SET
@given(st.floats(0.0, 10000.0))
def test_regime_threshold(x: float) -> None:
    assert eq.eemt_regime(x) == (1.0 if x < 70.0 else 0.0)


def test_regime_unit_bridge() -> None:
    # 70 MJ m-2 yr-1 = 70 / 31.536 W m-2: the class is the same in either unit.
    w = 2.0
    assert eq.eemt_regime(31.536 * w) == (1.0 if w < 70.0 / 31.536 else 0.0)


def test_constants() -> None:
    from eemt_core._npp_eemt import (
        C_WATER,
        EEMT_REGIME_THRESHOLD,
        H_BIO,
        NPP_TOPO_FLOOR,
    )

    assert (C_WATER, H_BIO, NPP_TOPO_FLOOR, EEMT_REGIME_THRESHOLD) == (
        4180.0,
        22e6,
        100.0,
        70.0,
    )
    assert math.isclose(eq.e_ppt(11.14, 15.0), 698478.0, rel_tol=1e-15)


def test_rejects_multi_output_namedtuple() -> None:
    # terrain.northness returns Northness(n, n_from_angles); passed whole, NumPy would
    # broadcast both outputs as an extra axis (npp_topo -> [270.53, 270.53]).
    from eemt_core import terrain as tr

    with pytest.raises(TypeError, match="Northness"):
        eq.npp_topo(1000.0, tr.northness(0.1, -0.2))
    z = np.full((2, 3), 1000.0)
    with pytest.raises(TypeError, match="Northness"):
        eq.npp_topo(z, tr.northness(np.zeros((2, 3)), np.full((2, 3), -0.2)))
    # the field is the intended input; plain tuples stay ordinary array-likes
    n = tr.northness(0.1, -0.2).n
    assert np.shape(eq.npp_topo(1000.0, n)) == ()
    assert np.shape(eq.npp_topo((1000.0, 1200.0), n)) == (2,)
