# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""No core function accepts a whole multi-output result as one input.

A multi-output result (``HamonPet``, ``PenmanPet``, ``SunriseSunset``, ``Slope``, ...)
is a NamedTuple. Without a guard, ``np.asarray`` turns it into an extra leading axis and
the function silently returns every field's result stacked: for example
``hamon_period(31, hamon_haith_shoemaker(...))`` gave a (2, n) array whose row 0 is the
PET *without* the SDR-068 A freezing rule. Every registered elementwise function must
raise ``TypeError`` instead, for each of its inputs.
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
