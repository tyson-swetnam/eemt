# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: NPP and EEMT equations (see equations/registry.toml, family ``npp_eemt``).

Every function is the NumPy transcription of one Lean kernel in
``lean4-verification/EEMTKernel/NppEemt.lean`` and takes its arguments in that kernel's
order (the order of the reference-vector inputs in ``equations/refvec/npp_eemt.json``).
Units follow the pipelines: NPP in g m-2 (per year or per period), energies in J m-2 per
period, EEMT in MJ m-2 per period, temperatures in degC, water in kg m-2 (= mm).

Kernels over a list of period records (``npp_trad_annual``, ``eemt_annual``) take the
records as positional arguments grouped by quantity: all values of the first quantity,
then all of the second, and so on (the order of the vector inputs, e.g. ``T_degC_01 ..
T_degC_12, PPT_mm_01 ..``). Any number of periods is accepted (months by default,
days when the driver works daily, SDR-015 C); with a stacked array ``x`` of shape
``(n_periods, ...)`` call ``f(*x_T, *x_PPT, ...)``.

NaN is the only nodata value: a NaN in any input gives NaN in that element of the
result, also through ``max``/``min`` and the branches (where the Lean ``Float`` kernels
substitute the floor, 0 or the other branch; see the module note in NppEemt.lean).
This follows the core-function contract (CONTRACT.md); the reference vectors contain
no NaN.
"""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike

from eemt_core._arrays import any_nan as _any_nan
from eemt_core._arrays import floats as _floats
from eemt_core._arrays import out as _out
from eemt_core._registry import equation

__all__ = [
    "C_WATER",
    "EEMT_REGIME_THRESHOLD",
    "H_BIO",
    "NPP_TOPO_FLOOR",
    "delta_t",
    "e_bio",
    "e_ppt",
    "e_ppt_trad",
    "eemt",
    "eemt_annual",
    "eemt_annual_from_monthly_totals",
    "eemt_regime",
    "npp_lieth_precip",
    "npp_lieth_temp",
    "npp_miami",
    "npp_topo",
    "npp_trad_annual",
]

#: Specific heat of liquid water, J kg-1 K-1 (SDR-005 A).
C_WATER = 4180.0
#: Specific biomass enthalpy, J kg-1 (VZJ 2015 Eq. 5; SDR-004 A).
H_BIO = 22.0e6
#: Lower bound of the topographic NPP regression, g m-2 yr-1 (VZJ 2015 p. 8; SDR-013 A).
NPP_TOPO_FLOOR = 100.0
#: EEMT regime break point, MJ m-2 yr-1 (Rasmussen et al. 2011 p. 22, Fig. 2b).
EEMT_REGIME_THRESHOLD = 70.0


def _groups(args: tuple[ArrayLike, ...], k: int, name: str) -> list[list[Any]]:
    if not args or len(args) % k:
        raise TypeError(
            f"{name} takes {k} groups of period values ({k} x n_periods positional "
            f"arguments, n_periods >= 1); got {len(args)}"
        )
    xs = _floats(*args)
    n = len(xs) // k
    return [xs[i * n : (i + 1) * n] for i in range(k)]


# ------------------------------------------------------------------------------ NPP


@equation("npp_eemt.lieth_temp")
def npp_lieth_temp(t: ArrayLike) -> Any:
    """Lieth (Miami) temperature-limited NPP, ``3000 / (1 + exp(1.315 - 0.119 T))``
    (g m-2 yr-1 dry matter), T in degC.

    Strictly increasing, ``0 < NPP_T < 3000``. Fitted to annual mean temperature.

    Source: Lieth 1975, restated in doi:10.5194/hess-16-725-2012 p. 729 and
    doi:10.1016/j.ecolmodel.2004.03.014 Eq. A.1.2 (secondary-read); SDR-001 A.
    """
    (tt,) = _floats(t)
    return _out(3000.0 / (1.0 + np.exp(1.315 - 0.119 * tt)))


@equation("npp_eemt.lieth_precip")
def npp_lieth_precip(p: ArrayLike) -> Any:
    """Lieth (Miami) precipitation-limited NPP, ``3000 (1 - exp(-0.000664 P))``
    (g m-2 yr-1), P the annual precipitation total in mm (P >= 0; nodata must be NaN,
    a negative P gives a negative value).

    Source: Lieth 1975, restated in doi:10.1016/j.ecolmodel.2004.03.014 Eq. A.1.3 with
    Table B.3 (secondary-read).
    """
    (pp,) = _floats(p)
    return _out(3000.0 * (1.0 - np.exp(-(0.000664 * pp))))


@equation("npp_eemt.lieth_miami_min")
def npp_miami(t: ArrayLike, p: ArrayLike) -> Any:
    """Miami model ``min(NPP_T(T), NPP_P(P))`` (g m-2 yr-1) on the annual mean
    temperature (degC) and the annual precipitation total (mm).

    Source: Lieth 1975, restated in doi:10.1016/j.ecolmodel.2004.03.014 Eq. A.1.1
    (secondary-read). Not used by any pipeline (SDR-055 A).
    """
    tt, pp = _floats(t, p)
    return _out(np.minimum(npp_lieth_temp(tt), npp_lieth_precip(pp)))


@equation("npp_eemt.npp_trad_annual")
def npp_trad_annual(*records: ArrayLike) -> Any:
    """EEMT_TRAD annual NPP (g m-2): ``sum_i 1[PPT_i > PET_i] NPP_T(T_i) d_i / 365``.

    Positional arguments: ``T_1..T_n`` (degC), ``PPT_1..PPT_n``, ``PET_1..PET_n``
    (mm per period, same unit), ``d_1..d_n`` (days in each period), n >= 1 (12 months by
    default). Only periods with PPT > PET count; there is no temperature guard
    (SDR-002 A). The periods are summed left to right from 0.

    Source: Rasmussen et al. 2005, doi:10.2136/sssaj2003.0283 pp. 1268-1269 (Eq. 3) and
    Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 p. 8 (primary-read).
    """
    ts, ppts, pets, ds = _groups(records, 4, "npp_trad_annual")
    acc: Any = 0.0
    nan = None
    for t, ppt, pet, d in zip(ts, ppts, pets, ds, strict=True):
        month = np.where(pet < ppt, npp_lieth_temp(t) * (d / 365.0), 0.0)
        acc = acc + month
        m = _any_nan(t, ppt, pet, d)
        nan = m if nan is None else nan | m
    dt = ts[0].dtype
    return _out(np.where(nan, np.nan, acc).astype(dt, copy=False))


@equation("npp_eemt.npp_topo")
def npp_topo(z: ArrayLike, northness: ArrayLike) -> Any:
    """Topographic NPP regression ``max(100, 0.39 z + 346 n - 187)`` (g m-2 yr-1
    aboveground), z elevation in m, n northness (SDR-012 A,
    :func:`eemt_core.terrain.northness`).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 11 p. 8 with the
    100 g m-2 yr-1 floor stated there (primary-read); SDR-013 A.
    """
    zz, n = _floats(z, northness)
    return _out(np.maximum(NPP_TOPO_FLOOR, 0.39 * zz + 346.0 * n - 187.0))


# --------------------------------------------------------------------------- energy


@equation("npp_eemt.e_bio")
def e_bio(npp_g_m2: ArrayLike) -> Any:
    """Biological energy, period form: ``NPP / 1000 * 22e6`` (J m-2 per period) from NPP
    in g m-2 per period (h_BIO = 22 MJ kg-1 dry matter).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 5 p. 3
    (primary-read); SDR-003 A, SDR-004 A.
    """
    (n,) = _floats(npp_g_m2)
    return _out(n / 1000.0 * H_BIO)


@equation("npp_eemt.delta_t")
def delta_t(t: ArrayLike) -> Any:
    """Temperature of effective precipitation above the reference,
    ``max(0, T)`` in K from T in degC (T_ref = 273.15 K; frozen water carries no
    energy).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 p. 3 below Eq. 4; the
    clamp: Rasmussen et al. 2011, doi:10.1007/s10533-010-9476-8 p. 20 (primary-read);
    SDR-006 A.
    """
    (tt,) = _floats(t)
    return _out(np.maximum(0.0, tt))


@equation("npp_eemt.e_ppt")
def e_ppt(f_kg_m2: ArrayLike, d_t: ArrayLike) -> Any:
    """Energy of effective precipitation ``E_PPT = F c_w dT`` (J m-2 per period), F in
    kg m-2 (= mm of water) per period, dT in K, c_w = 4180 J kg-1 K-1.

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 4 p. 3
    (primary-read); SDR-005 A.
    """
    f, dt = _floats(f_kg_m2, d_t)
    return _out(f * C_WATER * dt)


@equation("npp_eemt.e_ppt_trad_month")
def e_ppt_trad(ppt: ArrayLike, pet: ArrayLike, t: ArrayLike) -> Any:
    """EEMT_TRAD precipitation energy of one period,
    ``c_w max(0, PPT - PET) max(0, T)`` (J m-2 per period); PPT, PET in mm per period,
    T in degC.

    Source: Rasmussen et al. 2005, doi:10.2136/sssaj2003.0283 Eq. 2 p. 1268 with the
    0 degC adjustment (primary-read); SDR-006 A.
    """
    p, e, tt = _floats(ppt, pet, t)
    return _out(np.maximum(0.0, p - e) * C_WATER * np.maximum(0.0, tt))


@equation("npp_eemt.eemt_sum")
def eemt(e_ppt_j_m2: ArrayLike, e_bio_j_m2: ArrayLike) -> Any:
    """EEMT of one period, ``(E_PPT + E_BIO) / 1e6`` in MJ m-2 per period from both
    terms in J m-2 over the same period.

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 3 p. 3
    (primary-read); SDR-023 A.
    """
    a, b = _floats(e_ppt_j_m2, e_bio_j_m2)
    return _out((a + b) / 1000000.0)


@equation("npp_eemt.eemt_annual")
def eemt_annual(*records: ArrayLike) -> Any:
    """Annual EEMT ``sum_i (E_PPT,i + E_BIO,i)`` (J m-2 per year).

    Positional arguments: ``E_PPT_1..E_PPT_n`` then ``E_BIO_1..E_BIO_n`` (J m-2 per
    period), n >= 1; summed left to right from 0.

    Source: Rasmussen et al. 2005, doi:10.2136/sssaj2003.0283 pp. 1268-1269 and
    doi:10.5194/hess-17-3389-2013 p. 3391 (primary-read); SDR-023 A.
    """
    ppts, bios = _groups(records, 2, "eemt_annual")
    acc: Any = 0.0
    for a, b in zip(ppts, bios, strict=True):
        acc = acc + (a + b)
    return _out(np.asarray(acc, dtype=ppts[0].dtype))


@equation("npp_eemt.eemt_annual_from_monthly_totals")
def eemt_annual_from_monthly_totals(*monthly_mj_m2: ArrayLike) -> Any:
    """Annual EEMT from the twelve monthly totals, ``EEMT_yr = sum_{m=1}^{12} EEMT_m``
    [MJ m-2 yr-1].

    Positional arguments: the twelve monthly EEMT totals ``EEMT_1 .. EEMT_12``
    [MJ m-2 per month], January first (e.g. the monthly spatial means a run reports),
    summed left to right from 0. Arrays broadcast (one value per cell or per record).
    Exactly twelve months are required (SDR-063 A); a NaN month gives NaN.

    Monthly totals in MJ m-2 sum to the annual total in MJ m-2 yr-1 (SDR-023 A: report
    MJ m-2 per period; every Daymet year has 365 days). This is the same quantity as
    ``eemt_annual`` when each monthly total is ``E_PPT,m + E_BIO,m`` in MJ m-2.

    Source: SDR-023 A (unit and period convention); Rasmussen et al. 2005,
    doi:10.2136/sssaj2003.0283 pp. 1268-1269 (annual EEMT as the sum of the monthly
    values). Lean: none yet (registry row npp_eemt.eemt_annual_from_monthly_totals).
    """
    if len(monthly_mj_m2) != 12:
        raise TypeError(
            "eemt_annual_from_monthly_totals takes exactly 12 monthly totals, got "
            f"{len(monthly_mj_m2)}"
        )
    xs = _floats(*monthly_mj_m2)
    acc: Any = 0.0
    for x in xs:
        acc = acc + x
    return _out(np.asarray(acc, dtype=xs[0].dtype))


@equation("npp_eemt.regime_threshold")
def eemt_regime(eemt_mj_m2_yr: ArrayLike) -> Any:
    """Indicator of the low-EEMT class: 1.0 when annual EEMT < 70 MJ m-2 yr-1
    (E_BIO-dominated, water-limited), else 0.0; NaN for NaN.

    The value 70 is an empirical break point. Source: Rasmussen et al. 2011,
    doi:10.1007/s10533-010-9476-8 p. 22, Fig. 2b.
    """
    (x,) = _floats(eemt_mj_m2_yr)
    low = np.where(x < EEMT_REGIME_THRESHOLD, 1.0, 0.0)
    return _out(np.where(np.isnan(x), np.nan, low).astype(x.dtype, copy=False))
