# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Characterisation: the driver layer reproduces each legacy script when it is given
that script's own formulas.

tests/legacy_oracles/outputs.json holds what the frozen legacy loops computed on seeded
synthetic inputs (tests/legacy_oracles/capture.py). Here the same inputs go through
``eemt_workflow.drivers`` (``MemorySource``, the month loop of :func:`monthly_arrays`,
the day loop, Daymet-calendar day/month pairing and monthly fold of
:func:`daily_arrays`, the validity mask) with a *legacy formula table* defined in this
file only:

* smoke-test monthly mode: the table calls the frozen ``compute_eemt_month`` itself;
* smoke-test daily mode and the SEAZ streaming script (identical loop bodies), and the
  Pinaleno multiband script: the loop body of each script transcribed per day below.

The three scripts implement different formulas, so each is checked against its own
oracle. Monthly mode compares float64 at rel 1e-12. The daily loops of the legacy code
cast their monthly results to float32 before returning them, so those are compared
after the same cast (at most one float32 ulp apart). Cells outside the legacy
``dem > 0`` mask hold -9999 (or 0) in the legacy results and NaN in the driver's.

This layer contains no science: the science changes are the switch of the scripts to
``drivers.CANONICAL`` (the scripts' replacement commits).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from eemt_workflow import drivers as DR

REPO = Path(__file__).resolve().parents[2]
ORACLES = REPO / "tests" / "legacy_oracles"
sys.path.insert(0, str(ORACLES))
try:
    import oracles as O  # noqa: E402
finally:
    sys.path.pop(0)

RECORDED = json.loads((ORACLES / "outputs.json").read_text())
KEYS = O.RESULT_KEYS


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d = O.synthetic(RECORDED["seed"], tuple(RECORDED["shape"]))
    assert d["year"] == RECORDED["year"] == 2019
    return d


def _source(data: dict[str, Any]) -> DR.MemorySource:
    s = data["static"]
    solar_monthly = {}
    for kind in ("total_sun", "hours_sun"):
        sums = O.solar_monthly_sums(data, kind)
        name = {"total_sun": "total", "hours_sun": "hours"}[kind]
        for m in range(1, 13):
            solar_monthly[(name, m)] = sums[m - 1]
    return DR.MemorySource(
        dem_values=s["dem"],
        zref_values=s["dem_1km"],
        latitude_values=np.full(s["dem"].shape, 32.5),
        daily=data["daily"],
        solar_daily={
            "total": data["solar_daily"]["total_sun"],
            "hours": data["solar_daily"]["hours_sun"],
            "flat": data["solar_daily"]["flat_total_sun"],
        },
        twi_values=s["twi"],
        solar_monthly=solar_monthly,
    )


# ------------------------------------------------------------- legacy formula tables


class LegacySmokeMonthly:
    """eemt_smoke_test.py monthly mode: its own compute_eemt_month."""

    name = "legacy-smoke-monthly"
    daily_means: frozenset[str] = frozenset()

    def __init__(self, static: dict[str, np.ndarray]) -> None:
        self.est = O.load_smoke()
        self.s = static

    def prepare(self, src: Any, p: Any) -> dict[str, Any]:
        return {"valid": src.dem() > 0}

    def month(
        self, src: Any, st: dict[str, Any], year: int, month: int, p: Any
    ) -> dict[str, np.ndarray]:
        valid = st["valid"]
        total = src.solar_month("total", year, month)
        with np.errstate(all="ignore"):
            r = self.est.compute_eemt_month(
                src.dem(),
                src.zref(),
                src.daymet_month("tmin", year, month),
                src.daymet_month("tmax", year, month),
                src.daymet_month("vp", year, month),
                src.daymet_month("prcp", year, month),
                total,
                src.solar_month("hours", year, month),
                np.mean(total[valid]),
                self.s["slope_rad"],
                self.s["aspect_rad"],
                src.twi(),
                valid,
            )
        return {k: r[k] for k in KEYS}

    def day(self, *a: Any) -> dict[str, np.ndarray]:
        raise NotImplementedError


class LegacyStreaming:
    """Loop body of compute_eemt_daily_to_monthly (eemt_smoke_test.py) and
    compute_eemt_streaming (seaz_eemt_streaming.py), transcribed per day; with
    ``pinaleno=True`` the body of compute_eemt_multiband (eemt_pinaleno_year.py)."""

    daily_means = frozenset({"NPP_trad", "tmean_loc"})
    LAPSE_RATE = 0.00649
    NPP_MAX = 3000.0
    H_BIO = 22e6
    C_WATER = 4185.5
    eps = 1e-10

    def __init__(self, static: dict[str, np.ndarray], *, pinaleno: bool) -> None:
        self.s = static
        self.pinaleno = pinaleno
        self.name = "legacy-pinaleno" if pinaleno else "legacy-streaming"

    def prepare(self, src: Any, p: Any) -> dict[str, Any]:
        dem = src.dem()
        valid = dem > 0
        twi = src.twi()
        twi_valid = twi.copy()
        twi_valid[~valid] = np.nan
        twi_median = np.nanmedian(twi_valid)
        if twi_median == 0:
            twi_median = 1.0
        n = np.cos(self.s["slope_rad"]) * np.cos(self.s["aspect_rad"])
        npp_topo = 0.39 * dem + 346.0 * n - 187.0
        flat = {}
        for mi in range(12):
            t = src.solar_month("total", 2019, mi + 1)
            flat[mi] = np.mean(t[valid])
        return {
            "valid": valid,
            "a_i": twi / twi_median,
            "g_psy": 1013.0
            * (101.3 * ((293.0 - self.LAPSE_RATE * dem) / 293.0) ** 5.26),
            "ra": (4.72 * (np.log(2.0 / 0.00137)) ** 2) / (1.0 + 0.536 * 5.0),
            "E_bio_topo_const": npp_topo * self.H_BIO / 1000.0,
            "flat": flat,
            "day_to_month": [
                mi for mi, nd in enumerate(O.LEGACY_MONTH_DAYS) for _ in range(nd)
            ],
        }

    def _npp_p_annual(self, src: Any, st: dict[str, Any], year: int) -> np.ndarray:
        if "NPP_P_annual" not in st:
            prcp_annual = np.zeros(src.dem().shape, dtype=np.float32)
            for d in range(365):
                pp = src.daymet_day("prcp", year, d + 1)
                pp = np.where(pp <= -100, 0, pp)
                prcp_annual += pp
            st["NPP_P_annual"] = self.NPP_MAX * (1.0 - np.exp(-0.000664 * prcp_annual))
        return st["NPP_P_annual"]

    def month(self, *a: Any) -> dict[str, np.ndarray]:
        raise NotImplementedError

    def day(
        self, src: Any, st: dict[str, Any], year: int, yday: int, p: Any
    ) -> dict[str, np.ndarray]:
        LAPSE_RATE, NPP_MAX, H_BIO, C_WATER, eps = (
            self.LAPSE_RATE,
            self.NPP_MAX,
            self.H_BIO,
            self.C_WATER,
            self.eps,
        )
        dem, dem_1km, valid = src.dem(), src.zref(), st["valid"]
        a_i, g_psy, ra = st["a_i"], st["g_psy"], st["ra"]
        mi = st["day_to_month"][yday - 1]
        total_sun = src.solar_day("total", yday)
        hours_sun = src.solar_day("hours", yday)
        flat_sun_mean = st["flat"][mi] / O.LEGACY_MONTH_DAYS[mi]
        tmin = src.daymet_day("tmin", year, yday)
        tmax = src.daymet_day("tmax", year, yday)
        prcp = src.daymet_day("prcp", year, yday)
        with np.errstate(all="ignore"):
            tmin_loc = tmin - LAPSE_RATE * (dem - dem_1km)
            tmax_loc = tmax - LAPSE_RATE * (dem - dem_1km)
            tmean_loc = (tmax_loc + tmin_loc) / 2.0
            es_tmin = np.where(
                tmin_loc > 0, 0.6108 * np.exp(17.27 * tmin_loc / (tmin_loc + 237.3)), 0
            )
            es_tmax = np.where(
                tmax_loc > 0, 0.6108 * np.exp(17.27 * tmax_loc / (tmax_loc + 237.3)), 0
            )
            e_s = np.where(tmean_loc > 0, (es_tmax + es_tmin) / 2.0, 0)
            PET_Trad = np.where(
                e_s > 0, (29.8 * hours_sun * e_s) / (tmean_loc + 273.2), 0
            )
            S_i = np.where(flat_sun_mean > eps, total_sun / flat_sun_mean, 1.0)
            S_i = np.clip(S_i, 0.01, 100.0)
            tmax_topo = tmax_loc + (S_i - 1.0 / S_i)
            tmean_topo = (tmax_loc + tmin_loc) / 2.0 + (S_i - 1.0 / S_i) / 2.0
            m_vp = 0.04145 * np.exp(0.06088 * tmean_topo)
            vp_loc = 6.11 * (10.0 ** (7.5 * tmin_loc / (237.3 + tmin_loc + eps)))
            prcp_safe = np.maximum(prcp, eps)
            if self.pinaleno:
                pet_ratio = np.where(
                    prcp > 0, np.where(tmean_topo > 0, 1.0, 0) / prcp_safe, 0
                )
            else:
                f_tmin = np.where(
                    tmin_loc > 0,
                    6.108 * np.exp(17.27 * tmin_loc / (tmin_loc + 237.3)),
                    0,
                )
                f_tmax = np.where(
                    tmax_topo > 0,
                    6.108 * np.exp(17.27 * tmax_topo / (tmax_topo + 237.3)),
                    0,
                )
                vp_s = np.where(tmean_topo > 0, (f_tmax + f_tmin) / 2.0, 0)
                tmean_topo_safe = np.where(np.abs(tmean_topo) < eps, eps, tmean_topo)
                p_a = (
                    101325.0
                    * np.exp(-9.80665 * 0.289644 * dem / (8.31447 * 288.15))
                    / (287.35 * tmean_topo_safe * 273.125)
                )
                total_sun_j = total_sun * 3600.0
                denom_pm = 2450000.0 * (m_vp + g_psy)
                denom_pm = np.where(np.abs(denom_pm) < eps, eps, denom_pm)
                PET_topo = np.where(
                    tmean_topo > 0,
                    (m_vp * total_sun_j + p_a * 1013.0 * ((vp_s - vp_loc) / ra))
                    / denom_pm,
                    0,
                )
                pet_ratio = np.where(prcp > 0, PET_topo / prcp_safe, 0)
            AET_zb = np.where(
                tmean_topo > 0,
                prcp * (1.0 + pet_ratio - (1.0 + pet_ratio**2.63) ** (1.0 / 2.63)),
                0,
            )
            P_eff = prcp - AET_zb
            F = np.where(prcp > 0, a_i * P_eff, 0)
            E_ppt_trad = np.where(
                (prcp > 0) & (tmean_loc > 0),
                np.maximum(0, prcp - PET_Trad * 10.0) * C_WATER * tmean_loc,
                0,
            )
            if self.pinaleno:
                NPP_T = np.where(
                    tmean_loc > 0,
                    NPP_MAX / (1.0 + np.exp(1.315 - 0.119 * tmean_loc)),
                    0,
                )
                NPP_trad = np.where(
                    tmean_loc > 0,
                    np.minimum(NPP_T, self._npp_p_annual(src, st, year)),
                    0,
                )
            else:
                NPP_trad = np.where(
                    tmean_loc > 0,
                    NPP_MAX / (1.0 + np.exp(1.315 - 0.119 * tmean_loc)),
                    0,
                )
            E_bio_trad = np.where(tmean_loc > 0, NPP_trad * H_BIO / 1000.0 / 365.0, 0)
            EEMT_Trad = (E_ppt_trad + E_bio_trad) / 1e6
            E_ppt_topo = np.where(
                (prcp > 0) & (tmean_topo > 0), F * C_WATER * tmean_topo, 0
            )
            EEMT_Topo = (E_ppt_topo + st["E_bio_topo_const"] / 365.0) / 1e6
        if self.pinaleno:
            daymet_nd = (tmin <= -100) | (tmax <= -100) | (prcp <= -100)
            bad = (
                ~valid
                | daymet_nd
                | np.isnan(EEMT_Trad)
                | np.isnan(EEMT_Topo)
                | np.isnan(NPP_trad)
                | np.isnan(E_ppt_trad)
                | np.isnan(E_bio_trad)
                | np.isnan(tmean_loc)
            )
        else:
            bad = ~valid
        out = {
            "EEMT_Trad": EEMT_Trad,
            "EEMT_Topo": EEMT_Topo,
            "NPP_trad": NPP_trad,
            "E_ppt_trad": E_ppt_trad / 1e6,
            "E_bio_trad": E_bio_trad / 1e6,
            "tmean_loc": tmean_loc,
        }
        for v in out.values():
            v[bad] = 0
        return out


# ------------------------------------------------------------------------- checks


def _recorded(runner: str, key: str, month: int, shape: tuple[int, int]) -> np.ndarray:
    return np.array(RECORDED["results"][runner][key][month - 1]).reshape(shape)


def test_oracle_capture_is_reproducible(data: dict[str, Any]) -> None:
    """The frozen kernels still produce outputs.json on this NumPy."""
    for name, run in O.RUNNERS.items():
        assert run(data) == RECORDED["results"][name], name


def test_smoke_monthly_reproduced(data: dict[str, Any]) -> None:
    src = _source(data)
    table = LegacySmokeMonthly(data["static"])
    valid = data["static"]["dem"] > 0
    st = table.prepare(src, None)
    for m in range(1, 13):
        got = DR.monthly_arrays(src, 2019, m, formulas=table, static=st)
        for k in KEYS:
            want = _recorded("smoke_monthly", k, m, src.shape)
            np.testing.assert_allclose(
                got[k][valid], want[valid], rtol=1e-12, atol=0, err_msg=f"{k} month {m}"
            )
            assert np.isnan(got[k][~valid]).all()


@pytest.mark.parametrize(
    "runner,pinaleno",
    [("smoke_daily", False), ("seaz_daily", False), ("pinaleno_daily", True)],
)
def test_daily_loops_reproduced(
    data: dict[str, Any], runner: str, pinaleno: bool
) -> None:
    src = _source(data)
    table = LegacyStreaming(data["static"], pinaleno=pinaleno)
    valid = data["static"]["dem"] > 0
    months = dict(DR.daily_arrays(src, 2019, formulas=table))
    assert sorted(months) == list(range(1, 13))
    for m, got in months.items():
        for k in KEYS:
            want = _recorded(runner, k, m, src.shape)[valid].astype(np.float32)
            g32 = got[k][valid].astype(np.float32)
            ulp = np.spacing(np.abs(want))
            assert np.all(np.abs(g32 - want) <= ulp), (runner, k, m)
            assert np.isnan(got[k][~valid]).all()


def test_characterisation_is_sensitive(data: dict[str, Any]) -> None:
    """Self-check: a one-day shift of the day/month pairing (the defect class of a
    wrong calendar) is detected by the comparison above."""
    src = _source(data)
    table = LegacyStreaming(data["static"], pinaleno=False)
    shifted = dict(src.daily)
    shifted = {k: np.roll(v, 1, axis=0) for k, v in shifted.items()}
    src2 = DR.MemorySource(
        src.dem_values,
        src.zref_values,
        src.latitude_values,
        shifted,
        src.solar_daily,
        src.twi_values,
        solar_monthly=src.solar_monthly,
    )
    got = dict(DR.daily_arrays(src2, 2019, months=[3], formulas=table))[3]
    valid = data["static"]["dem"] > 0
    want = _recorded("seaz_daily", "EEMT_Trad", 3, src.shape)[valid]
    assert not np.allclose(got["EEMT_Trad"][valid], want, rtol=1e-6)
