# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.drivers with the canonical formula table, on arrays (no GDAL).

``hand_period`` is the independent oracle: the ``eemt_core`` functions applied by hand,
step by step, to the scalar inputs of one cell (it does not use the driver's code). It
is also imported by test_drivers_integration.py, which feeds it values read directly
from the input files.

The tests named ``test_<defect>`` are the regression tests of the findings the scripts'
replacement commits close; each states the finding ids. Where useful, a ``legacy``
assertion shows the defect in the frozen legacy kernel (tests/legacy_oracles).
"""

from __future__ import annotations

import math
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from eemt_core import equations as E
from eemt_core.aggregate import monthly_mean, monthly_sum
from eemt_core.calendar import month_days, month_ranges
from eemt_core.terrain import horn_gradient, northness
from eemt_core.units import celsius_to_kelvin, j_to_mj, wh_to_mj
from eemt_workflow import drivers as DR
from eemt_workflow import layout

REPO = Path(__file__).resolve().parents[2]


def legacy_smoke() -> Any:
    sys.path.insert(0, str(REPO / "tests" / "legacy_oracles"))
    try:
        import oracles
    finally:
        sys.path.pop(0)
    return oracles.load_smoke()


# ------------------------------------------------------------------- hand oracle


def declination_by_hand(yday: int) -> float:
    jp = 2.0 * math.pi * yday / 365.25
    return math.asin(0.3978 * math.sin(jp - 1.4 + 0.0355 * math.sin(jp - 0.0489)))


def day_length_by_hand(lat_deg: float, yday: int) -> float:
    x = -math.tan(math.radians(lat_deg)) * math.tan(declination_by_hand(yday))
    return 24.0 / math.pi * math.acos(min(1.0, max(-1.0, x)))


def hand_period(
    *,
    n_days: float,
    h: float,
    z: float,
    zref: float,
    tmin: float,
    tmax: float,
    prcp: float,
    vp_pa: float,
    s_topo_wh: float,
    s_i: float,
    northness_n: float,
    alpha: float,
    lapse: float = 0.00649,
    albedo: float = 0.2,
    wind: float = 5.0,
) -> dict[str, float]:
    """Canonical EEMT of one cell and period, the core functions applied by hand."""
    tmin_loc = tmin - lapse * (z - zref)  # = E.lapse_adjust (checked below)
    assert tmin_loc == pytest.approx(float(E.lapse_adjust(lapse, tmin, zref, z)))
    tmax_loc = float(E.lapse_adjust(lapse, tmax, zref, z))
    tmean_loc = (tmin_loc + tmax_loc) / 2.0
    tmax_topo = tmax_loc + 1.0 * (s_i - 1.0 / s_i)
    assert tmax_topo == pytest.approx(
        float(E.topo_temperature(lapse, 1.0, tmax, zref, z, s_i, 0.0, 10.0)), rel=1e-12
    )
    tmean_topo = (tmin_loc + tmax_topo) / 2.0

    def e0(t: float) -> float:
        return 0.6108 * math.exp(17.27 * t / (t + 237.3))

    # EEMT_TRAD: Hamon (SDR-007 B, SDR-028 A, SDR-044 A, SDR-068 A)
    es_loc = (e0(tmax_loc) + e0(tmin_loc)) / 2.0
    pet_h = (
        0.0 if tmean_loc <= 0 else n_days * 2.1 * h * h * es_loc / (tmean_loc + 273.2)
    )
    e_ppt_t = 4180.0 * max(0.0, prcp - pet_h) * max(0.0, tmean_loc)
    npp_t = (
        3000.0 / (1.0 + math.exp(1.315 - 0.119 * tmean_loc)) * n_days / 365.0
        if prcp > pet_h
        else 0.0
    )
    e_bio_t = npp_t / 1000.0 * 22e6

    # EEMT_TOPO: Penman (SDR-008 A ...), Budyko (SDR-014 A), MCWI (SDR-011 A)
    e_a = vp_pa / 1000.0
    es_topo = (e0(tmax_topo) + e0(tmin_loc)) / 2.0
    p_atm = 101.3 * ((293.0 - 0.0065 * z) / 293.0) ** 5.26
    gamma = 1.013e-3 * p_atm / (0.622 * 2.45)
    delta = 0.04145 * math.exp(0.06088 * tmean_topo)
    rho = 3.486 * p_atm / (1.01 * (tmean_topo + 273.0))
    r_a = 4.72 * math.log(2.0 / 0.00137) ** 2 / (1.0 + 0.536 * wind)
    tk_max, tk_min = tmax_topo + 273.15, tmin_loc + 273.15
    r_nl = (
        4.903e-9
        * (tk_max**4 + tk_min**4)
        / 2.0
        * (0.34 - 0.14 * math.sqrt(e_a))
        * (1.35 * 1.0 - 0.35)
    )
    r_n = max(0.0, (1.0 - albedo) * s_topo_wh * 0.0036 - n_days * r_nl)  # MJ m-2
    tau = 86400.0 * n_days
    pet_pm = (
        0.0
        if tmean_topo <= 0
        else (delta * r_n * 1e6 + rho * 1013.0 * (es_topo - e_a) * tau / r_a)
        / (2.45e6 * (delta + gamma))
    )
    assert pet_pm == pytest.approx(
        float(
            E.pet_topo_period(
                n_days,
                float(wh_to_mj(s_topo_wh)),
                albedo,
                float(celsius_to_kelvin(tmax_topo)),
                float(celsius_to_kelvin(tmin_loc)),
                e_a,
                1.0,
                tmean_topo,
                float(E.svp_slope_exp_fit(tmean_topo)),
                gamma,
                rho,
                es_topo - e_a,
                r_a,
            )
        ),
        rel=1e-9,
        abs=1e-12,
    )
    aet = float(E.aet_budyko(prcp, pet_pm))
    if prcp > 0 and pet_pm > 0:
        phi = pet_pm / prcp
        assert aet == pytest.approx(
            prcp * (1 + phi - (1 + phi**2.63) ** (1 / 2.63)), rel=1e-9, abs=1e-12
        )
    f = alpha * (prcp - aet)
    e_ppt_o = 4180.0 * f * max(0.0, tmean_topo)
    npp_o = max(100.0, 0.39 * z + 346.0 * northness_n - 187.0) * n_days / 365.0
    e_bio_o = npp_o / 1000.0 * 22e6
    return {
        "EEMT_Trad": (e_ppt_t + e_bio_t) / 1e6,
        "EEMT_Topo": (e_ppt_o + e_bio_o) / 1e6,
        "E_PPT_Trad": e_ppt_t / 1e6,
        "E_BIO_Trad": e_bio_t / 1e6,
        "E_PPT_Topo": e_ppt_o / 1e6,
        "E_BIO_Topo": e_bio_o / 1e6,
        "NPP_Trad": npp_t,
        "NPP_Topo": npp_o,
        "PET_Hamon": pet_h,
        "PET_Penman": pet_pm,
        "AET": aet,
        "T_mean_loc": tmean_loc,
        "T_mean_topo": tmean_topo,
    }


# ---------------------------------------------------------------- synthetic source


def _source(
    seed: int = 11, year: int = 2020, shape: tuple[int, int] = (6, 7), **over: Any
) -> DR.MemorySource:
    rng = np.random.default_rng(seed)
    r, c = shape
    doy = np.arange(1, 366, dtype=np.float64)[:, None, None]
    season = np.sin(2.0 * np.pi * (doy - 105.0) / 365.0)
    tmin = -4.0 + 12.0 * season + rng.normal(0.0, 2.0, (365, r, c))
    tmax = tmin + 8.0 + 6.0 * rng.random((365, r, c))
    prcp = np.where(
        rng.random((365, r, c)) < 0.4, rng.gamma(1.3, 8.0, (365, r, c)), 0.0
    )
    # actual vapour pressure below saturation at T_min (Daymet-like): 60-80 % of e0
    vp = (
        (0.6 + 0.2 * rng.random((365, r, c)))
        * 610.8
        * np.exp(17.27 * tmin / (tmin + 237.3))
    )
    flat = 3500.0 + 3000.0 * season + 0.0 * rng.random((365, r, c))
    flat = np.broadcast_to(flat, (365, r, c)).copy()
    topo = flat * (0.6 + 0.8 * rng.random((1, r, c)))
    yy, xx = np.mgrid[0:r, 0:c]
    dem = 1800.0 + 25.0 * xx + 60.0 * yy + 15.0 * rng.random((r, c))  # falls north
    src = DR.MemorySource(
        dem_values=dem,
        zref_values=np.full((r, c), 2000.0) + 10.0 * rng.random((r, c)),
        latitude_values=35.0 + 0.01 * yy[::-1],
        daily={"tmin": tmin, "tmax": tmax, "prcp": prcp, "vp": vp},
        solar_daily={},
        twi_values=3.0 + 8.0 * rng.random((r, c)),
        dx=10.0,
        dy=10.0,
    )
    # The pipeline layout's solar files (eemt_workflow.layout): S_topo = beam +
    # diffuse (SDR-009 A); total_sun is r.sun glob_rad, which adds a ground-reflected
    # part, so a driver that took glob_rad as S_topo would miss the hand oracle.
    split = np.random.default_rng(seed + 1000)
    # The terrain/flat ratio varies from day to day (and cell to cell), as r.sun's
    # does: the month's S_i (sum/sum, SDR-009 A) then differs from every day's ratio,
    # so a daily driver that used per-day S_i would miss the daily hand oracle.
    topo = topo * (0.75 + 0.5 * split.random((365, r, c)))
    diffuse = topo * (0.15 + 0.2 * split.random((365, r, c)))
    beam = topo - diffuse
    reflected = 0.2 * 0.1 * flat * (1.0 + split.random((365, r, c)))
    src.solar_daily = {
        "beam": beam,
        "diffuse": diffuse,
        "total": beam + diffuse + reflected,
        "flat": flat,
        "hours": np.full((365, r, c), 15.0),
    }
    for k, v in over.items():
        setattr(src, k, v)
    return src


def _set_topo(src: DR.MemorySource, topo: np.ndarray) -> None:
    """Make S_topo (beam + diffuse) equal ``topo`` exactly: all of it as beam."""
    src.solar_daily["beam"] = np.array(topo, dtype=np.float64)
    src.solar_daily["diffuse"] = np.zeros_like(src.solar_daily["beam"])


def _probe_inputs(
    src: DR.MemorySource, year: int, month: int, r: int, c: int, st: dict[str, Any]
) -> dict[str, float]:
    cal = 2 if year % 4 == 0 else 0
    first, last = (int(v) for v in month_ranges(cal, month))
    n = float(month_days(cal, month))
    days = slice(first - 1, last)
    d = src.daily
    lat = float(src.latitude_values[r, c])
    h = sum(day_length_by_hand(lat, j) for j in range(first, last + 1)) / n
    sd = src.solar_daily
    s_topo = float(np.sum(sd["beam"][days, r, c] + sd["diffuse"][days, r, c]))
    s_flat = float(np.sum(src.solar_daily["flat"][days, r, c]))
    z = src.dem_values
    w = z[r - 1 : r + 2, c - 1 : c + 2]
    p = ((w[0, 2] + 2 * w[1, 2] + w[2, 2]) - (w[0, 0] + 2 * w[1, 0] + w[2, 0])) / 80.0
    q = ((w[0, 0] + 2 * w[0, 1] + w[0, 2]) - (w[2, 0] + 2 * w[2, 1] + w[2, 2])) / 80.0
    twi = src.twi_values
    valid = np.isfinite(z) & (z > 0) & np.isfinite(twi)
    return dict(
        n_days=n,
        h=h,
        z=float(z[r, c]),
        zref=float(src.zref_values[r, c]),
        tmin=float(np.mean(d["tmin"][days, r, c])),
        tmax=float(np.mean(d["tmax"][days, r, c])),
        prcp=float(np.sum(d["prcp"][days, r, c])),
        vp_pa=float(np.mean(d["vp"][days, r, c])),
        s_topo_wh=s_topo,
        s_i=s_topo / s_flat,
        northness_n=-q / math.sqrt(1.0 + p * p + q * q),
        alpha=max(0.0, twi[r, c]) / float(np.mean(np.maximum(0.0, twi[valid]))),
    )


# --------------------------------------------------------------------------- tests


@pytest.mark.parametrize("probe", [(1, 1), (1, 5), (4, 2), (3, 3)])
@pytest.mark.parametrize("month", [2, 7])
def test_monthly_matches_hand_oracle(probe: tuple[int, int], month: int) -> None:
    src = _source()
    st = DR.CANONICAL.prepare(src, DR.Params())
    got = DR.monthly_arrays(src, 2020, month, static=st)
    want = hand_period(**_probe_inputs(src, 2020, month, *probe, st))
    r, c = probe
    for k, v in want.items():
        assert got[k][r, c] == pytest.approx(v, rel=1e-9, abs=1e-9), (k, probe, month)
    assert set(DR.PRODUCTS) == set(got)


def test_daily_matches_hand_oracle_summed() -> None:
    """Daily basis (SDR-015 C): each day composed by hand with n = 1, its own H,
    the month's S_i (SDR-009 A), then summed (means for temperatures)."""
    src = _source()
    st = DR.CANONICAL.prepare(src, DR.Params())
    ((m, got),) = DR.daily_arrays(src, 2020, months=[4], static=st)
    assert m == 4
    r, c = 2, 4
    monthly_in = _probe_inputs(src, 2020, 4, r, c, st)
    acc: dict[str, float] = {}
    for j in range(92, 122):  # April 2020 (Daymet leap calendar: Jan..Mar = 91 days)
        d = src.daily
        one = hand_period(
            n_days=1.0,
            h=day_length_by_hand(float(src.latitude_values[r, c]), j),
            z=monthly_in["z"],
            zref=monthly_in["zref"],
            tmin=float(d["tmin"][j - 1, r, c]),
            tmax=float(d["tmax"][j - 1, r, c]),
            prcp=float(d["prcp"][j - 1, r, c]),
            vp_pa=float(d["vp"][j - 1, r, c]),
            s_topo_wh=float(
                src.solar_daily["beam"][j - 1, r, c]
                + src.solar_daily["diffuse"][j - 1, r, c]
            ),
            s_i=monthly_in["s_i"],
            northness_n=monthly_in["northness_n"],
            alpha=monthly_in["alpha"],
        )
        for k, v in one.items():
            acc[k] = acc.get(k, 0.0) + v
    for k in ("T_mean_loc", "T_mean_topo"):
        acc[k] /= 30.0
    for k, v in acc.items():
        assert got[k][r, c] == pytest.approx(v, rel=1e-9, abs=1e-9), k


def test_month_fold_equals_core_aggregation() -> None:
    rng = np.random.default_rng(2)
    x = rng.normal(size=(365, 3, 4))
    for m in (1, 2, 12):
        f = DR._MonthFold({"mean"})
        cal = 2
        first, last = (int(v) for v in month_ranges(cal, m))
        for d in range(first, last + 1):
            f.add({"sum": x[d - 1], "mean": x[d - 1]})
        res = f.result(int(month_days(cal, m)))
        np.testing.assert_array_equal(res["sum"], monthly_sum(cal, x, m))
        np.testing.assert_array_equal(res["mean"], monthly_mean(cal, x, m))


# ---- regression tests of the findings (canonical behaviour; legacy witnesses) ----


def test_hamon_without_factor_ten() -> None:
    """F-C-137, F-C-181, F-C-230, F-B-006 (SDR-007 B): PET_H in mm per period is
    subtracted as is: E_PPT_Trad = c_w max(0, P - PET_H) max(0, T)."""
    src = _source()
    got = DR.monthly_arrays(src, 2020, 7)
    exp = j_to_mj(E.e_ppt_trad(got["PPT"], got["PET_Hamon"], got["T_mean_loc"]))
    np.testing.assert_allclose(got["E_PPT_Trad"], exp, rtol=1e-12)
    wet = got["PPT"] > got["PET_Hamon"]
    assert wet.any() and np.all(got["E_PPT_Trad"][wet] > 0)
    # legacy witness: smoke monthly mode at 15 C, 60 mm, 360 h of insolation
    est = legacy_smoke()
    one = {
        k: np.full((1, 1), v)
        for k, v in dict(
            dem=2000.0,
            dem_1km=2000.0,
            tmin=10.0,
            tmax=20.0,
            vp=1000.0,
            prcp=60.0,
            total_sun=180000.0,
            hours_sun=360.0,
            flat_sun_mean=180000.0,
            slope_rad=0.0,
            aspect_rad=0.0,
            twi=5.0,
        ).items()
    }
    with np.errstate(all="ignore"):
        r = est.compute_eemt_month(*one.values(), np.ones((1, 1), bool))
    assert r["E_ppt_trad"][0, 0] == 0.0  # 10 x PET swallowed all precipitation


def test_hamon_daylength_is_astronomical() -> None:
    """F-C-157, F-C-222, F-C-262 (SDR-028 A): H is the astronomical day length of the
    month and latitude, not r.sun insolation time: changing the insolation-hours input
    changes nothing; changing latitude changes PET_H."""
    a = DR.monthly_arrays(_source(), 2020, 6)
    src = _source()
    src.solar_daily["hours"][:] = 0.0
    b = DR.monthly_arrays(src, 2020, 6)
    np.testing.assert_array_equal(a["PET_Hamon"], b["PET_Hamon"])
    src2 = _source()
    src2.latitude_values = src2.latitude_values + 10.0
    c = DR.monthly_arrays(src2, 2020, 6)
    assert np.all(c["PET_Hamon"] > a["PET_Hamon"])


def test_svp_unguarded_on_freeze_thaw_days() -> None:
    """F-C-156, F-C-182, F-C-261, F-B-040 (SDR-044 A): e_s = (e0(Tmax) + e0(Tmin))/2
    also when Tmin <= 0 < Tmax; PET_H = 0 only when T_mean <= 0 (SDR-068 A)."""
    v = hand_period(
        n_days=1,
        h=10.0,
        z=2000,
        zref=2000,
        tmin=-6.0,
        tmax=10.0,
        prcp=0.0,
        vp_pa=500.0,
        s_topo_wh=4000.0,
        s_i=1.0,
        northness_n=0.0,
        alpha=1.0,
    )
    es = (
        0.6108 * math.exp(17.27 * 10 / 247.3) + 0.6108 * math.exp(17.27 * -6 / 231.3)
    ) / 2
    assert v["PET_Hamon"] == pytest.approx(2.1 * 100 * es / (2.0 + 273.2))
    src = _source()
    src.daily["tmin"][:] = -6.0
    src.daily["tmax"][:] = 10.0
    got = DR.monthly_arrays(src, 2020, 1)
    assert np.all(got["PET_Hamon"] > 0)
    src.daily["tmax"][:] = 5.0  # T_mean = -0.5
    src.zref_values = src.dem_values.copy()  # no lapse shift
    assert np.all(DR.monthly_arrays(src, 2020, 1)["PET_Hamon"] == 0.0)


def test_penman_is_physical() -> None:
    """F-C-133, F-C-183, F-C-135, F-C-185, F-C-173, F-B-007, F-B-008, F-B-012,
    F-B-013, F-B-014, F-B-041 (SDR-008 A, -008a S, -008e A, -008f A, -008g A,
    -008h S, SDR-045 S): PET_Penman of a summer month is tens to hundreds of mm, not
    ~1e-4 mm (the missing /(epsilon lambda) made it 1.5e6 times too small)."""
    got = DR.monthly_arrays(_source(), 2020, 7)
    pet = got["PET_Penman"][1:-1, 1:-1]
    assert np.all(pet > 30.0) and np.all(pet < 400.0)
    # legacy witness: the legacy 'g_psy' at 2000 m is 1.5e6 times gamma
    g_psy = 1013.0 * (101.3 * ((293.0 - 0.00649 * 2000.0) / 293.0) ** 5.26)
    assert g_psy / float(E.psychrometric_constant(E.atmospheric_pressure(2000.0))) > 1e6


def test_air_density_no_singularity() -> None:
    """F-C-134, F-C-184, F-C-186, F-B-011, F-B-039 (SDR-008d A): rho_a = 3.486 P /
    (1.01 (T + 273)); T_mean,topo -> 0+ gives a finite EEMT_Topo (legacy: NaN)."""
    src = _source()
    src.daily["tmin"][:] = -3.0
    src.daily["tmax"][:] = 3.00001
    src.daily["vp"][:] = 300.0  # below e0(-3 degC) = 490 Pa
    _set_topo(src, src.solar_daily["flat"])  # S_i = 1
    src.zref_values = src.dem_values.copy()
    got = DR.monthly_arrays(src, 2020, 5)
    assert np.isfinite(got["EEMT_Topo"][1:-1, 1:-1]).all()
    assert float(E.air_density(75.0, 5.0)) == pytest.approx(
        3.486 * 75.0 / (1.01 * 278.0)
    )


def test_daymet_vp_is_used() -> None:
    """F-C-136 (SDR-008i A): e_a = Daymet vp / 1000 enters the Penman deficit."""
    a = DR.monthly_arrays(_source(), 2020, 7)
    src = _source()
    src.daily["vp"] *= 0.5
    b = DR.monthly_arrays(src, 2020, 7)
    assert np.all(b["PET_Penman"][1:-1, 1:-1] > a["PET_Penman"][1:-1, 1:-1])


def test_monthly_biomass_is_a_monthly_share() -> None:
    """F-C-138, F-B-002 (SDR-002 A): monthly mode adds days/365 of the annual NPP,
    not the whole annual value every month; twelve months of E_BIO_Topo sum to the
    annual NPP_topo times 22 kJ/g."""
    src = _source()
    months = [DR.monthly_arrays(src, 2020, m) for m in range(1, 13)]
    annual = sum(m["E_BIO_Topo"] for m in months)
    gp, gq = horn_gradient(src.dem_values, 10.0, 10.0)
    npp = E.npp_topo(src.dem_values, northness(gp, gq).n)
    np.testing.assert_allclose(
        annual[1:-1, 1:-1], (npp / 1000 * 22e6 / 1e6)[1:-1, 1:-1], rtol=1e-12
    )


def test_solar_index_uses_flat_surface_per_pixel() -> None:
    """F-C-145, F-C-146, F-C-189, F-C-233, F-B-015 (SDR-009 A): S_i = S_topo/S_flat
    per pixel, no clip, NaN where S_flat = 0; T_max,topo = T_max,loc + (S_i - 1/S_i)."""
    src = _source()
    got = DR.monthly_arrays(src, 2020, 3)
    st = DR.CANONICAL.prepare(src, DR.Params())
    r, c = 2, 3
    inp = _probe_inputs(src, 2020, 3, r, c, st)
    assert got["T_mean_topo"][r, c] - got["T_mean_loc"][r, c] == pytest.approx(
        (inp["s_i"] - 1.0 / inp["s_i"]) / 2.0, rel=1e-9
    )
    src.solar_daily["flat"][60:91, 1, 1] = 0.0  # March 2020: flat sum 0 at one cell
    got2 = DR.monthly_arrays(src, 2020, 3)
    assert np.isnan(got2["EEMT_Topo"][1, 1])
    assert np.isfinite(got2["EEMT_Topo"][2, 2])


def test_solar_nan_stays_local() -> None:
    """F-C-139, F-C-179, F-C-180, F-C-225: a NaN solar cell is NaN in EEMT_Topo there
    only; it does not turn S_i into 1 for the whole grid."""
    src = _source()
    a = DR.monthly_arrays(src, 2020, 8)
    src.solar_daily["beam"][220, 2, 2] = np.nan
    b = DR.monthly_arrays(src, 2020, 8)
    assert np.isnan(b["EEMT_Topo"][2, 2])
    other = np.isfinite(a["EEMT_Topo"])
    other[2, 2] = False
    np.testing.assert_array_equal(a["EEMT_Topo"][other], b["EEMT_Topo"][other])


def test_northness_flat_cell_is_zero() -> None:
    """F-C-143, F-C-187, F-B-018 (SDR-012 A): northness = -q/sqrt(1+p^2+q^2): 0 on a
    flat cell (legacy cos(slope) cos(aspect) gave the maximum, 1)."""
    src = _source()
    src.dem_values = np.full(src.shape, 2500.0)
    got = DR.monthly_arrays(src, 2020, 1)
    np.testing.assert_allclose(
        got["NPP_Topo"][1:-1, 1:-1], (0.39 * 2500 - 187.0) * 31 / 365, rtol=1e-12
    )


def test_npp_topo_floor() -> None:
    """F-C-144, F-C-188, F-C-234, F-B-019 (SDR-013 A): NPP_topo >= 100 g m-2 yr-1,
    so E_BIO_Topo and EEMT_Topo are never negative (legacy: -6.41 MJ at 580 m)."""
    src = _source()
    src.dem_values = src.dem_values - 1700.0  # 100..400 m, south-facing pieces
    src.zref_values = src.zref_values - 1700.0
    for m in (1, 7):
        got = DR.monthly_arrays(src, 2020, m)
        inner = got["NPP_Topo"][1:-1, 1:-1]
        assert np.all(inner >= 100.0 * int(month_days(2, m)) / 365 - 1e-9)
        assert np.all(got["EEMT_Topo"][1:-1, 1:-1] >= 0.0)


def test_leap_year_calendar() -> None:
    """F-C-147, F-C-191, F-C-231, F-B-023 (SDR-018 A): in 2020 February is Daymet
    bands 32..60 (29 days) and the daily loop folds day 60 into February."""
    src = _source()
    st = DR.CANONICAL.prepare(src, DR.Params())
    inp = _probe_inputs(src, 2020, 2, 2, 2, st)
    assert inp["n_days"] == 29.0
    feb = DR.monthly_arrays(src, 2020, 2, static=st)
    assert feb["PPT"][2, 2] == pytest.approx(
        float(np.sum(src.daily["prcp"][31:60, 2, 2]))
    )
    ((_, d),) = DR.daily_arrays(src, 2020, months=[2], static=st)
    assert d["PPT"][2, 2] == pytest.approx(feb["PPT"][2, 2], rel=1e-12)


def test_no_precipitation_branch_in_npp() -> None:
    """F-C-174, F-C-219, F-C-220, F-C-232, F-B-044, F-B-001 (SDR-055 A, SDR-001 A,
    SDR-002 A): NPP_Trad is the Lieth temperature NPP times days/365 in periods with
    P > PET; annual precipitation does not cap it (all pipelines alike)."""
    src = _source()
    a = DR.monthly_arrays(src, 2020, 7)
    wet = a["PPT"] > a["PET_Hamon"]
    np.testing.assert_allclose(
        a["NPP_Trad"][wet],
        (E.npp_lieth_temp(a["T_mean_loc"]) * 31 / 365)[wet],
        rtol=1e-12,
    )
    assert np.all(a["NPP_Trad"][~wet & np.isfinite(a["PPT"])] == 0.0)
    src.daily["prcp"][:150] = 0.0  # a dry first half-year changes no July value
    b = DR.monthly_arrays(src, 2020, 7)
    np.testing.assert_array_equal(a["NPP_Trad"], b["NPP_Trad"])


def test_energy_units_and_constants() -> None:
    """F-B-003, F-B-004, F-B-005, F-B-036, F-B-038, F-C-149, F-C-153, F-C-197
    (SDR-003 A, SDR-005 A, SDR-006 A, SDR-038 A, SDR-040 A): E_BIO = NPP/1000 * 22e6,
    c_w = 4180, E_PPT >= 0, components in MJ, EEMT = E_PPT + E_BIO exactly."""
    got = DR.monthly_arrays(_source(), 2020, 6)
    np.testing.assert_allclose(
        got["E_BIO_Trad"], got["NPP_Trad"] * 22e3 / 1e6, rtol=1e-12
    )
    np.testing.assert_allclose(
        got["EEMT_Trad"], got["E_PPT_Trad"] + got["E_BIO_Trad"], rtol=1e-12
    )
    np.testing.assert_allclose(
        got["EEMT_Topo"], got["E_PPT_Topo"] + got["E_BIO_Topo"], rtol=1e-12
    )
    assert np.nanmin(got["E_PPT_Trad"]) >= 0.0 and np.nanmin(got["E_PPT_Topo"]) >= 0.0
    assert E.C_WATER == 4180.0


def test_mcwi_alpha_mean_over_valid_domain() -> None:
    """F-B-017 (SDR-011 A): alpha_i = max(0, lambda_i)/mean(max(0, lambda)) over the
    valid cells (not the median); F = alpha P_eff."""
    src = _source()
    st = DR.CANONICAL.prepare(src, DR.Params())
    assert float(np.nanmean(st["alpha"])) == pytest.approx(1.0, rel=1e-12)
    lam = src.twi_values
    assert st["alpha"][3, 3] == pytest.approx(lam[3, 3] / lam.mean(), rel=1e-12)


def test_budyko_frozen_and_dry_months() -> None:
    """F-B-020, F-B-042 (SDR-014 A, SDR-052 A): AET = 0 for P <= 0 and for
    PET = 0 (T <= 0); 0 <= AET <= min(P, PET)."""
    src = _source()
    src.daily["prcp"][:, 1, 1] = 0.0
    got = DR.monthly_arrays(src, 2020, 7)
    assert got["AET"][1, 1] == 0.0
    ok = np.isfinite(got["AET"])
    assert np.all(
        got["AET"][ok] <= np.minimum(got["PPT"], got["PET_Penman"])[ok] + 1e-9
    )
    src.daily["tmax"][:] = -1.0
    src.daily["tmin"][:] = -9.0
    cold = DR.monthly_arrays(src, 2020, 1)
    inner = (slice(1, -1), slice(1, -1))
    assert np.all(cold["PET_Penman"][inner] == 0.0) and np.all(cold["AET"][inner] == 0)


def test_dem_validity_rule_kept() -> None:
    """dem <= 0 and non-finite DEM cells are nodata (legacy rule kept, SDR-070
    pending); every other NaN comes from an input."""
    src = _source()
    src.dem_values[2, 3] = 0.0
    src.dem_values[3, 4] = np.nan
    got = DR.monthly_arrays(src, 2020, 5)
    for k in ("EEMT_Trad", "T_mean_loc"):
        assert np.isnan(got[k][2, 3]) and np.isnan(got[k][3, 4])
        assert np.isfinite(got[k][1, 1])


def test_topo_needs_twi() -> None:
    src = _source()
    src.twi_values = None
    got = DR.monthly_arrays(src, 2020, 5)
    assert "EEMT_Trad" in got and "EEMT_Topo" not in got


def test_layout_paths() -> None:
    """The drivers build every path from eemt_workflow.layout (one table)."""
    s = Path("/s")
    assert DR._solar_month_file(s, "total", 2019, 5) == Path(
        "/s/global/monthly/total_sun_may_sum.tif"
    )
    assert DR._solar_month_file(s, "flat", 2020, 2) == Path(
        "/s/flat/monthly_leap/flat_total_sun_feb_sum.tif"
    )
    assert DR._solar_day_file(s, "total", 151) == Path(
        "/s/global/daily/total_sun_day_151.tif"
    )
    assert DR._daymet_file(Path("/d"), "vp", 2020) == Path("/d/vp_2020.nc")
    assert DR._product_file(Path("/o"), "EEMT_Topo", 2020, 12) == Path(
        "/o/EEMT_Topo_dec_2020.tif"
    )
    assert DR._solar_month_file(s, "beam", 2020, 7) == Path(
        "/s/global/monthly_leap/beam_sun_jul_sum.tif"
    )
    assert DR._solar_day_file(s, "diffuse", 9) == Path(
        "/s/global/daily/diff_sun_day_9.tif"
    )
    with pytest.raises(ValueError):
        DR._solar_day_file(s, "total", 366)
    for gone in ("solar_month_path", "solar_day_path", "daymet_path", "output_path"):
        assert not hasattr(DR, gone)
    assert not hasattr(DR, "MONTHS") and not hasattr(DR, "_SOLAR_MONTH")
    assert tuple(DR.PRODUCTS) == layout.PRODUCTS


def test_s_topo_is_beam_plus_diffuse_not_glob_rad() -> None:
    """SDR-009 A: S_topo = r.sun beam_rad + diff_rad (shadows on). The layout's
    total_sun is glob_rad, which also holds the ground-reflected part; supplying it
    as S_topo puts reflected radiation in the numerator of S_i only. The drivers form
    S_topo from beam_sun and diff_sun and never read total_sun."""
    src = _source()
    got = DR.monthly_arrays(src, 2020, 7)
    r, c = 2, 3
    st = DR.CANONICAL.prepare(src, DR.Params())
    inp = _probe_inputs(src, 2020, 7, r, c, st)
    assert got["T_mean_topo"][r, c] - got["T_mean_loc"][r, c] == pytest.approx(
        (inp["s_i"] - 1.0 / inp["s_i"]) / 2.0, rel=1e-9
    )
    # glob_rad as S_topo: what the merged pipeline tree would give if total_sun were
    # read; the driver result must differ from it.
    days = slice(182, 213)  # July 2020, Daymet leap calendar
    sd = src.solar_daily
    s_i_glob = float(np.sum(sd["total"][days, r, c]) / np.sum(sd["flat"][days, r, c]))
    assert s_i_glob > inp["s_i"] * 1.01
    assert got["T_mean_topo"][r, c] - got["T_mean_loc"][r, c] != pytest.approx(
        (s_i_glob - 1.0 / s_i_glob) / 2.0, rel=1e-6
    )
    # total_sun is not read at all: poisoning it changes nothing
    sd["total"][:] = np.nan
    again = DR.monthly_arrays(src, 2020, 7)
    for k in got:
        np.testing.assert_array_equal(got[k], again[k])


def test_daily_s_i_is_the_months_ratio() -> None:
    """SDR-009 A (with SDR-015 C daily basis): the daily driver uses the month's
    S_i = sum S_topo / sum S_flat for every day of the month, not each day's own
    ratio. In the synthetic source the daily ratio varies, so the two differ."""
    src = _source()
    r, c = 2, 4
    days = slice(91, 121)  # April 2020
    sd = src.solar_daily
    per_day = (sd["beam"] + sd["diffuse"])[days, r, c] / sd["flat"][days, r, c]
    st = DR.CANONICAL.prepare(src, DR.Params())
    month_si = _probe_inputs(src, 2020, 4, r, c, st)["s_i"]
    assert np.ptp(per_day) > 0.1
    assert np.min(np.abs(per_day - month_si)) > 1e-6
    ((_, got),) = DR.daily_arrays(src, 2020, months=[4], static=st)
    # T_mean,topo - T_mean,loc of every day is (S_i - 1/S_i)/2 with the month's S_i,
    # so the monthly mean of the difference is the same constant.
    assert got["T_mean_topo"][r, c] - got["T_mean_loc"][r, c] == pytest.approx(
        (month_si - 1.0 / month_si) / 2.0, rel=1e-9
    )


def test_penman_freezing_gate_uses_topo_temperature() -> None:
    """SDR-068 A: PET_pm = 0 when the mean temperature the Penman step uses (T_mean,topo
    for EEMT_TOPO) is <= 0 degC. A shaded cell (S_i = 0.3) in a month with
    T_mean,loc = +0.5 degC has T_mean,topo < 0: Penman PET is 0 there, although a gate
    on T_mean,loc would let a positive Penman value through. Hamon (EEMT_TRAD) uses
    T_mean,loc and stays positive."""
    src = _source()
    r, c = 2, 3
    days = slice(0, 31)  # January
    src.zref_values = src.dem_values.copy()  # no lapse term: T_loc = T_Daymet
    src.daily["tmin"][days, r, c] = -2.0
    src.daily["tmax"][days, r, c] = 3.0
    src.daily["vp"][days, r, c] = 200.0  # well below e0(-2 degC) = 517 Pa
    topo = src.solar_daily["flat"].copy()
    topo[days, r, c] *= 0.3
    _set_topo(src, topo)
    st = DR.CANONICAL.prepare(src, DR.Params())
    got = DR.monthly_arrays(src, 2020, 1, static=st)
    inp = _probe_inputs(src, 2020, 1, r, c, st)
    assert inp["s_i"] == pytest.approx(0.3)
    assert got["T_mean_loc"][r, c] == pytest.approx(0.5)
    assert got["T_mean_topo"][r, c] < 0.0
    assert got["PET_Penman"][r, c] == 0.0
    assert got["PET_Hamon"][r, c] > 0.0
    want = hand_period(**inp)
    for k, v in want.items():
        assert got[k][r, c] == pytest.approx(v, rel=1e-9, abs=1e-9), k
    # the same Penman step gated on T_mean,loc instead would be positive
    tmax_topo = 3.0 + (0.3 - 1.0 / 0.3)
    tmean_topo = (-2.0 + tmax_topo) / 2.0
    p_atm = float(E.atmospheric_pressure(inp["z"]))
    e0 = (
        float(E.saturation_vapour_pressure(tmax_topo))
        + float(E.saturation_vapour_pressure(-2.0))
    ) / 2.0
    loc_gated = float(
        E.pet_topo_period(
            31.0,
            float(wh_to_mj(inp["s_topo_wh"])),
            0.2,
            float(celsius_to_kelvin(tmax_topo)),
            float(celsius_to_kelvin(-2.0)),
            0.2,
            1.0,
            0.5,  # T_mean,loc: the wrong gate temperature
            float(E.svp_slope_exp_fit(tmean_topo)),
            float(E.psychrometric_constant(p_atm)),
            float(E.air_density(p_atm, tmean_topo)),
            e0 - 0.2,
            float(E.aero_resistance_open_water(2.0, 0.00137, 5.0)),
        )
    )
    assert loc_gated > 1.0


def test_negative_vapour_pressure_deficit_is_nan_pending_decision() -> None:
    """Open point reported to the owner (not a decided rule): where the Daymet vapour
    pressure exceeds the lapse-cooled saturation (e_a > e_s, VPD < 0) and the radiation
    term is small, the Penman PET is negative; the Budyko kernel requires PET >= 0
    (SDR-014 A), so AET and EEMT_TOPO are NaN there. No clip is applied (none is
    approved)."""
    src = _source()
    src.daily["tmin"][:] = -3.0
    src.daily["tmax"][:] = 3.00001
    src.daily["vp"][:] = 1000.0  # RH far above 100 % at these temperatures
    _set_topo(src, src.solar_daily["flat"])
    src.zref_values = src.dem_values.copy()
    got = DR.monthly_arrays(src, 2020, 5)
    assert np.all(got["PET_Penman"][1:-1, 1:-1] < 0.0)
    assert np.isnan(got["EEMT_Topo"][1:-1, 1:-1]).all()
    assert np.isfinite(got["EEMT_Trad"][1:-1, 1:-1]).all()


def test_no_warnings_on_nodata_cells() -> None:
    """F-C-176: nodata cells (NaN, dem <= 0) produce no overflow or invalid-value
    warnings that would bury real ones."""
    import warnings

    src = _source()
    src.dem_values[0, :] = np.nan
    src.dem_values[1, 1] = -32768.0
    src.daily["tmin"][:, 2, 2] = np.nan
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        DR.monthly_arrays(src, 2020, 7)
        list(DR.daily_arrays(src, 2020, months=[1]))


def test_daily_driver_holds_one_month() -> None:
    """F-C-162, F-C-193, F-C-241: the daily driver keeps one month's accumulators and
    the current day's fields, not 365-day stacks or 72 full-grid accumulators; the
    formulas run in row blocks. Peak NumPy allocation during a year of a 200 x 300
    grid stays under 60 grid-sized float64 arrays (measured: about 40, most of them
    the static fields and the 14 monthly accumulators; the legacy daily mode held
    4 x 365 float32 grids, 730 float64-grid equivalents)."""
    import tracemalloc

    src = _source(shape=(200, 300))
    grid_bytes = 200 * 300 * 8
    tracemalloc.start()
    for _ in DR.daily_arrays(src, 2020, block_cells=6000):
        pass
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    assert peak < 60 * grid_bytes, peak / grid_bytes


def test_row_blocks_give_identical_results() -> None:
    """Every canonical step is elementwise: any row partition gives the same bits."""
    src = _source(shape=(9, 7))
    a = DR.monthly_arrays(src, 2020, 4)
    b = DR.monthly_arrays(src, 2020, 4, block_cells=10)  # 1-row blocks
    for k in a:
        np.testing.assert_array_equal(a[k], b[k])
    ((_, c),) = DR.daily_arrays(src, 2020, months=[4])
    ((_, d),) = DR.daily_arrays(src, 2020, months=[4], block_cells=15)
    for k in c:
        np.testing.assert_array_equal(c[k], d[k])


def test_s_topo_is_the_core_function() -> None:
    """SDR-009 A: S_topo = beam + diffuse comes from eemt_core (row climate.s_topo);
    the drivers keep no formula of their own."""
    from eemt_core import equations as eq

    assert DR.s_topo is eq.s_topo
    assert not hasattr(DR, "s_topo") or "s_topo" not in DR.__all__


def test_csv_std_is_the_sample_sd() -> None:
    """SDR-063 A: every reported spread is the sample SD (ddof = 1). The monthly
    CSV's eemt_*_std_MJ_m2 is the SD over the finite cells: for 1, 2, 3, 4 it is
    sqrt(5/3) = 1.2910 (ddof 0 gave sqrt(5/4) = 1.1180); one cell gives NaN."""
    mn, mx, mean, sd = DR._stats(np.array([[1.0, 2.0], [3.0, np.nan], [4.0, np.nan]]))
    assert (mn, mx, mean) == (1.0, 4.0, 2.5)
    assert sd == pytest.approx(math.sqrt(5.0 / 3.0), rel=1e-15)
    assert math.isnan(DR._stats(np.array([7.0]))[3])
    assert all(math.isnan(v) for v in DR._stats(np.array([np.nan])))
