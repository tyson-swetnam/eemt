# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""No core function accepts a whole multi-output result as one input.

A multi-output result (``HamonPet``, ``PenmanPet``, ``SunriseSunset``, ``Slope``, ...)
is a NamedTuple. Without a guard, ``np.asarray`` turns it into an extra leading axis and
the function silently returns every field's result stacked: for example
``hamon_period(31, hamon_haith_shoemaker(...))`` gave a (2, n) array whose row 0 is the
PET *without* the SDR-068 A freezing rule. Every registered function must raise
``TypeError`` instead, for each of its array inputs: the rows with a canonical
reference-vector case whose inputs are the positional parameters (``ROWS``) are checked
generically, every other row by an explicit call in ``EXPLICIT`` (or a series test), and
:func:`test_every_registered_row_is_checked` fails when a row is in none of them.
"""

from __future__ import annotations

import importlib
import inspect
import json
import pkgutil
import struct
from pathlib import Path
from typing import Any, NamedTuple

import numpy as np
import pytest

import eemt_core
import eemt_core.equations as eq
import eemt_core.units as units
import eemt_workflow
from eemt_core import terrain
from eemt_core._registry import REGISTRY
from eemt_core.aggregate import (
    annual_mean_weighted,
    annual_rate_to_period,
    annual_sum,
    monthly_mean,
    monthly_sum,
)
from eemt_core.calendar import doy_to_month, is_leap_year

REPO = Path(__file__).resolve().parents[2]
GUARD = "pass one of its fields"

# Every module, so REGISTRY is complete whatever the test order (the rows below are
# computed at collection time).
for _pkg in (eemt_core, eemt_workflow):
    for _m in pkgutil.walk_packages(_pkg.__path__, _pkg.__name__ + "."):
        importlib.import_module(_m.name)

#: Registered modules not checked here: eemt_workflow.cli belongs to another lane
#: (its step_minutes_to_hours has no guard yet; reported to the integrator).
UNCHECKED_MODULES = {"eemt_workflow.cli"}


class Pair(NamedTuple):
    a: Any
    b: Any


def _f64(bits: str) -> float:
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


def _first_cases() -> dict[str, list[float]]:
    """Row id -> the inputs of its first canonical reference-vector case, in order."""
    out = {}
    for path in sorted((REPO / "equations" / "refvec").glob("*.json")):
        if path.name == "index.json" or path.name.endswith("_legacy.json"):
            continue
        for e in json.loads(path.read_text())["equations"]:
            case = e["cases"][0]["in"]
            out[e["id"]] = [_f64(case[name]["bits"]) for name in e["inputs"]]
    return out


CASES = _first_cases()


def _positional(fn: Any) -> list[inspect.Parameter] | None:
    """The positional parameters, or None for a variadic signature."""
    params = list(inspect.signature(fn).parameters.values())
    if any(p.kind is p.VAR_POSITIONAL for p in params):
        return None
    return [p for p in params if p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD)]


#: Rows over a daily series: their vector inputs are not the function's parameters
#: (tested separately below).
SERIES_ROWS = {"time.monthly_sum", "time.monthly_mean", "time.annual_sum"}


def _elementwise_rows() -> list[str]:
    """Registered core rows whose vector inputs map one-to-one onto the parameters."""
    rows = []
    for rid, fn in REGISTRY.items():
        if rid not in CASES or rid in SERIES_ROWS or not callable(fn):
            continue
        if fn.__module__ in UNCHECKED_MODULES:
            continue
        params = _positional(fn)
        if params is not None and len(params) == len(CASES[rid]):
            rows.append(rid)
    return sorted(rows)


ROWS = _elementwise_rows()
#: The modules the audit (F-C-570) found unguarded must be covered by ROWS.
AUDITED = (
    "eemt_core._pet",
    "eemt_core._climate",
    "eemt_core.units",
    "eemt_core._solar",
    "eemt_core.aggregate",
)


def test_audited_modules_are_covered() -> None:
    homes = {REGISTRY[r].__module__ for r in ROWS}
    assert set(AUDITED) <= homes, set(AUDITED) - homes
    for rid in (
        "pet.hamon_period",
        "pet.energy_to_water_depth",
        "time.daymet_dayl_hours",
        "climate.air_density",
        "solar.sunrise_hour_angle",
        "solar.sunrise_sunset_times",
        "solar.day_length",
        "time.annual_rate_to_period",
    ):
        assert rid in ROWS


@pytest.mark.parametrize("rid", ROWS)
def test_whole_named_tuple_input_is_refused(rid: str) -> None:
    fn = REGISTRY[rid]
    base = [np.array([v, v]) for v in CASES[rid]]
    for i in range(len(base)):
        args = list(base)
        args[i] = Pair(base[i], base[i])
        with pytest.raises(TypeError, match=GUARD):
            fn(*args)


# --- the audit's reproductions --------------------------------------------------------

H = np.array([14.0, 9.0])
ES = np.array([2.0, 0.6])
T = np.array([20.0, -3.0])


def test_hamon_period_refuses_hamon_pet_result() -> None:
    res = eq.hamon_haith_shoemaker(H, ES, T)
    with pytest.raises(TypeError, match="HamonPet"):
        eq.hamon_period(31.0, res)
    # the field still works, and carries the SDR-068 A freezing rule
    got = eq.hamon_period(31.0, res.pet_sdr068_mm_day)
    assert got.shape == (2,)
    assert got[1] == 0.0


def test_energy_to_water_depth_refuses_penman_pet_result() -> None:
    res = eq.penman_combination(0.145, 0.066, 1.2e7, 1.2, 1.1, 86400.0, 120.0, 15.0)
    assert hasattr(res, "_fields")
    with pytest.raises(TypeError, match=type(res).__name__):
        eq.energy_to_water_depth(res)


def test_dayl_to_hours_refuses_sunrise_sunset_result() -> None:
    with pytest.raises(TypeError, match="SunriseSunset"):
        units.dayl_to_hours(eq.sunrise_sunset(0.7, 0.3))


def test_air_density_refuses_slope_result() -> None:
    with pytest.raises(TypeError, match="Slope"):
        eq.air_density(90.0, terrain.slope_from_gradient(0.1, 0.2))


def test_sunrise_functions_refuse_named_tuples() -> None:
    lat = Pair(0.7, 0.8)
    for fn in (eq.sunrise_hour_angle, eq.sunrise_sunset, eq.day_length):
        with pytest.raises(TypeError, match=GUARD):
            fn(lat, 0.3)
        with pytest.raises(TypeError, match=GUARD):
            fn(0.7, lat)


def test_annual_rate_to_period_refuses_named_tuples() -> None:
    for i in range(3):
        args: list[Any] = [1000.0, 31.0, 365.0]
        args[i] = Pair(args[i], args[i])
        with pytest.raises(TypeError, match=GUARD):
            annual_rate_to_period(*args)


def test_annual_mean_weighted_refuses_named_tuple_month() -> None:
    months: list[Any] = [1.0] * 12
    months[6] = Pair(1.0, 2.0)
    with pytest.raises(TypeError, match=GUARD):
        annual_mean_weighted(0, *months)


@pytest.mark.parametrize("fn", [monthly_sum, monthly_mean, annual_sum])
def test_series_functions_refuse_named_tuples(fn: Any) -> None:
    daily = np.ones(365)
    with pytest.raises(TypeError, match=GUARD):
        fn(Pair(0, 0), daily) if fn is annual_sum else fn(Pair(0, 0), daily, 1)
    with pytest.raises(TypeError, match=GUARD):
        fn(0, Pair(daily, daily)) if fn is annual_sum else fn(0, Pair(daily, daily), 1)


def test_calendar_functions_refuse_named_tuples() -> None:
    with pytest.raises(TypeError, match=GUARD):
        is_leap_year(Pair(2000, 2001))
    with pytest.raises(TypeError, match=GUARD):
        doy_to_month(0, Pair(10, 40))


def test_plain_tuples_and_lists_still_broadcast() -> None:
    # Only NamedTuples are refused: a plain tuple or list is an ordinary array input.
    assert np.allclose(units.j_to_mj((1.0e6, 2.0e6)), [1.0, 2.0])
    assert np.allclose(units.j_to_mj([1.0e6, 2.0e6]), [1.0, 2.0])
    assert np.allclose(annual_rate_to_period((365.0, 730.0), 1.0, 365.0), [1.0, 2.0])


# --- every other registered row: explicit calls ---------------------------------------

_V = np.array([1.0, 2.0])
_SER = np.arange(1.0, 9.0)
_CHM = np.random.default_rng(0).uniform(0.0, 30.0, (40, 40))
_X = np.full(2, -4560250.0)
_Y = np.full(2, 4984000.0)


def _each(n: int) -> list[Any]:
    """One call per position of an ``n``-input function, a Pair at that position."""
    return [
        (lambda f, b, i=i: f(*[b if j == i else _V for j in range(n)]))
        for i in range(n)
    ]


#: Row id -> calls ``(fn, bad) -> result`` that each pass a whole NamedTuple ``bad``
#: (or one built from the right kind of value) as one input; each must raise the guard.
EXPLICIT: dict[str, list[Any]] = {
    "biomass.landscape_energy_sum": [lambda f, b: f(b, _V), lambda f, b: f(_V, b)],
    "biomass.treetop_local_maxima": [
        lambda f, b: f(Pair(_CHM, _CHM)),
        lambda f, b: f(_CHM, exclude=Pair(_CHM > 1, _CHM > 1)),
    ],
    "climate.reference_elevation": [
        lambda f, b: f(b, _V, _V, _V),
        lambda f, b: f(_V, _V, _V, b),
    ],
    "climate.s_topo": _each(2),
    "npp_eemt.eemt_annual": [lambda f, b: f(b, _V, _V, _V)],
    "npp_eemt.eemt_annual_from_monthly_totals": [
        lambda f, b: f(b, *([_V] * 11)),
        lambda f, b: f(*([_V] * 11), b),
    ],
    "npp_eemt.eemt_qc_range": [
        lambda f, b: f(b),
        lambda f, b: f(_V, lo=Pair(0.1, 0.2)),
        lambda f, b: f(_V, hi=Pair(1.0, 2.0)),
    ],
    "npp_eemt.npp_trad_annual": [lambda f, b: f(b, _V, _V, 31.0)],
    "support.daymet_bbox_window": [
        lambda f, b: f(Pair(-110.0, -110.0), 40.0, -109.0, 41.0),
        lambda f, b: f(-110.0, 40.0, -109.0, Pair(41.0, 41.0)),
    ],
    "support.daymet_grid_index": [
        lambda f, b: f(Pair(_X, _X), _Y),
        lambda f, b: f(_X, Pair(_Y, _Y)),
    ],
    "support.ols_trend": [
        lambda f, b: f(Pair(_SER, _SER), _SER),
        lambda f, b: f(_SER, Pair(_SER, _SER)),
    ],
    "support.pearson_r2": [
        lambda f, b: f(Pair(_SER, _SER), _SER),
        lambda f, b: f(_SER, Pair(_SER, _SER)),
    ],
    "support.rolling_mean_5yr": [lambda f, b: f(Pair(_SER, _SER))],
    "support.variance_estimators": [lambda f, b: f(Pair(_SER, _SER))],
    "support.welch_p_value": _each(2),
    "support.welch_satterthwaite_df": _each(4),
    "support.welch_t_statistic": _each(6),
    "support.zscore_monthly": [lambda f, b: f(Pair(_SER, _SER))],
    "terrain.aspect_frame_conversion": [lambda f, b: f(b)],
    "time.annual_mean_weighted": [
        lambda f, b: f(b, *([1.0] * 12)),
        lambda f, b: f(0, *([1.0] * 11), b),
    ],
    "water.mcwi_alpha": [lambda f, b: f(b, _V, _V, _V, _V)],
}
#: Rows whose inputs are scalar floats: ``float()`` of a NamedTuple already raises
#: ``TypeError`` (not the guard's message).
SCALAR_ROWS = {"support.daymet_bbox_window"}


def test_every_registered_row_is_checked() -> None:
    """A registered row dropped by ``_elementwise_rows`` (no reference-vector case,
    variadic signature, inputs not the parameters) must have explicit calls, a series
    test or an unchecked module with a reason; otherwise a new function without
    vectors would silently leave the check."""
    missing = sorted(
        rid
        for rid, fn in REGISTRY.items()
        if callable(fn)
        and rid not in ROWS
        and rid not in SERIES_ROWS
        and rid not in EXPLICIT
        and fn.__module__ not in UNCHECKED_MODULES
    )
    assert not missing, f"rows not checked for the NamedTuple guard: {missing}"
    stale = sorted(set(EXPLICIT) - set(REGISTRY))
    assert not stale, f"EXPLICIT names rows that are not registered: {stale}"


@pytest.mark.parametrize("rid", sorted(EXPLICIT))
def test_explicit_rows_refuse_named_tuples(rid: str) -> None:
    fn = REGISTRY[rid]
    match = None if rid in SCALAR_ROWS else GUARD
    for call in EXPLICIT[rid]:
        with pytest.raises(TypeError, match=match):
            call(fn, Pair(_V, _V))


def test_eemt_in_range_refuses_a_whole_result() -> None:
    """The review's reproduction: before the guard a Pair gave a (2, 2) result."""
    from eemt_core.qc import eemt_in_range

    with pytest.raises(TypeError, match=GUARD):
        eemt_in_range(Pair(np.array([100.0, 600.0]), np.array([100.0, 600.0])))
    assert eemt_in_range(np.array([100.0, 600.0])).tolist() == [True, False]
