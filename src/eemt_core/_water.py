# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: water equations (see equations/registry.toml, family ``water``).

Every function is the NumPy transcription of one Lean kernel in
``lean4-verification/EEMTKernel/Water.lean`` and takes its arguments in that kernel's
order (the order of the reference-vector inputs in ``equations/refvec/water.json``).

Conventions shared by every function here:

* inputs are depths of water over one period (mm = kg m-2; SDR-015 C, SDR-042 B), the
  same period for every input; the driver chooses the period;
* arguments broadcast against each other; the result has the floating dtype NumPy
  derives from the inputs (float32 stays float32, integers become float64);
* NaN is the only nodata value: a NaN in any input gives NaN in that element of the
  result, including on the branches (``PPT <= 0``, ``T <= 0``) where the Lean ``Float``
  kernel would substitute a constant (CONTRACT.md core-function contract; the registry
  vectors contain no NaN);
* nothing is clipped, floored or zero-filled beyond what the Lean kernel does.
"""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._registry import equation

__all__ = [
    "OMEGA_FU",
    "aet_budyko",
    "aet_gated",
    "aridity_index",
    "budyko_fu_ratio",
    "mcwi_alpha",
    "mcwi_alpha_field",
    "peff_budyko",
    "peff_trad",
    "redistributed_flux",
    "specific_catchment_area",
    "twi",
    "twi_floored",
]

#: Fu/Zhang Budyko shape parameter (VZJ 2015 Eq. 8, "here set equal to 2.63 following
#: Zhang et al. (2004)"; SDR-014 A).
OMEGA_FU = 2.63

#: Floor on tan(beta) for flat cells (water.twi_slope_floor; unsourced code constant).
TWI_TAN_FLOOR = 0.001


def _floats(*xs: ArrayLike) -> list[NDArray[np.floating[Any]]]:
    """The inputs as arrays of one common floating dtype (never copies a float input
    of that dtype, never modifies one)."""
    for x in xs:
        # A multi-output result (Slope, Northness, WelchResult, ...) is a NamedTuple;
        # NumPy would broadcast all of its outputs as an extra leading axis without
        # any error. Callers must pass one field (e.g. ``northness(p, q).n``).
        if isinstance(x, tuple) and hasattr(x, "_fields"):
            raise TypeError(
                f"got a {type(x).__name__} result with fields {x._fields}; "
                "pass one of its fields, not the whole result"
            )
    # Python scalars stay weak (a float32 array with a Python float stays float32);
    # lists and other sequences become arrays first: np.result_type would read a list
    # as a structured-dtype description.
    ys = [
        x if isinstance(x, (int, float, np.ndarray, np.generic)) else np.asarray(x)
        for x in xs
    ]
    dt = np.result_type(*ys)
    if not np.issubdtype(dt, np.floating):
        dt = np.dtype(np.float64)
    return [np.asarray(y, dtype=dt) for y in ys]


def _out(a: Any) -> Any:
    """A 0-d result as a NumPy scalar, anything else unchanged."""
    a = np.asarray(a)
    return a[()] if a.ndim == 0 else a


def _any_nan(*xs: NDArray[np.floating[Any]]) -> NDArray[np.bool_]:
    m = np.isnan(xs[0])
    for x in xs[1:]:
        m = m | np.isnan(x)
    return m


# --------------------------------------------------------------------------- Budyko


@equation("water.aridity_index")
def aridity_index(pet: ArrayLike, ppt: ArrayLike) -> Any:
    """Aridity (dryness) index ``phi = PET / PPT`` (dimensionless).

    Argument order PET first, as the Lean kernel ``EEMT.aridity``. Domain: PPT > 0 and
    PET >= 0 in the same unit over the same period; PPT = 0 is outside it (the result is
    inf or NaN, with NumPy's divide warning).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 p. 7 ("the aridity
    index (ratio of annual PET to annual rainfall)") and p. 9, Table 1 (primary-read).
    """
    e, p = _floats(pet, ppt)
    return _out(e / p)


def _budyko_le1(r: NDArray[np.floating[Any]], omega: Any) -> NDArray[np.floating[Any]]:
    # F(r) for 0 <= r <= 1 without cancellation:
    # (1 + r^w)^(1/w) - 1 = expm1(log1p(r^w)/w), so F(r) = r - expm1(log1p(r^w)/w).
    # Identical to the Lean form over the reals.
    return r - np.expm1(np.log1p(np.power(r, omega)) / omega)


def _budyko(phi: NDArray[np.floating[Any]], omega: Any) -> NDArray[np.floating[Any]]:
    """``1 + phi - (1 + phi^w)^(1/w)`` (Lean ``EEMT.budykoRatio``) in a form that
    neither overflows for large phi nor cancels for small phi: for phi <= 1 as above,
    for phi > 1 with r = 1/phi as ``1 - phi expm1(log1p(r^w)/w)``."""
    small = ~(phi > 1.0)
    r = np.where(small, phi, 1.0 / np.where(small, 1.0, phi))
    u = np.expm1(np.log1p(np.power(r, omega)) / omega)
    return np.where(small, phi - u, 1.0 - phi * u)


@equation("water.budyko_fu_ratio")
def budyko_fu_ratio(phi: ArrayLike, omega: ArrayLike = OMEGA_FU) -> Any:
    """Fu/Zhang Budyko curve ``F(phi) = 1 + phi - (1 + phi**omega)**(1/omega)``
    (AET/PPT, dimensionless).

    Domain: phi >= 0 and omega >= 1 (canonical omega = 2.63). Then
    ``0 <= F <= min(1, phi)``. phi < 0 is outside the domain (NaN). Evaluated in a form
    that is equal over the reals but neither overflows nor cancels (see ``_budyko``).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 8 p. 7
    (primary-read); SDR-014 A.
    """
    f, w = _floats(phi, omega)
    return _out(_budyko(f, w))


@equation("water.aet_budyko")
def aet_budyko(ppt: ArrayLike, pet: ArrayLike) -> Any:
    """Zhang-Budyko actual evapotranspiration (mm per period).

    ``AET = PPT * F(PET / PPT)`` with omega = 2.63 for PPT > 0, and ``AET = 0`` for
    PPT <= 0 (SDR-014 A). PPT and PET are depths over the same period (SDR-015 C,
    SDR-042 B); PET >= 0 is a precondition. On the domain ``0 <= AET <= min(PPT, PET)``.
    Evaluated as ``max(P, E) F(min(P, E) / max(P, E))``, equal over the reals (the curve
    is symmetric in P and E) and free of overflow for tiny PPT.

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 8 p. 7
    (primary-read).
    """
    p, e = _floats(ppt, pet)
    wet = p > 0.0
    # P F(E/P) = M F(m/M) with M = max(P, E), m = min(P, E) for P, E > 0 (the curve is
    # symmetric, Lean EEMT.aetBudykoW_symm); with m/M <= 1 nothing overflows when P is
    # tiny and E is not (the literal E/P form gives inf - inf = NaN there).
    big = np.maximum(p, e)
    small = np.minimum(p, e)
    ratio = small / np.where(wet, big, 1.0)
    aet = np.where(wet, big * _budyko_le1(np.where(wet, ratio, 0.0), OMEGA_FU), 0.0)
    return _out(np.where(_any_nan(p, e), np.nan, aet).astype(p.dtype, copy=False))


@equation("water.aet_frozen_guard")
def aet_gated(t_topo: ArrayLike, aet: ArrayLike) -> Any:
    """Temperature gate on AET: ``AET`` where ``T_topo > 0 degC``, else ``0`` (mm).

    With PET = 0 for T <= 0 (SDR-068) the gate is redundant.

    Source: none; an implementation rule kept by SDR-052 A (eemt/eemt/reemt.sh:194).
    No such gate is printed in VZJ 2015 or its Supplemental Material (registry
    verification "unsourced").
    """
    t, a = _floats(t_topo, aet)
    return _out(
        np.where(_any_nan(t, a), np.nan, np.where(t > 0.0, a, 0.0)).astype(t.dtype)
    )


# ------------------------------------------------------- effective precipitation


@equation("water.peff_budyko")
def peff_budyko(ppt: ArrayLike, pet: ArrayLike) -> Any:
    """Effective precipitation of EEMT_TOPO, ``P_eff = PPT - AET_ZB`` (mm per period).

    On the domain (PPT, PET >= 0) ``0 <= P_eff <= PPT``.

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 p. 7 ("P_eff is
    the effective precipitation, equivalent to PPT - AET") with AET from Eq. 8
    (primary-read); SDR-052 A.
    """
    p, e = _floats(ppt, pet)
    return _out(p - np.asarray(aet_budyko(p, e)))


@equation("water.peff_trad")
def peff_trad(ppt: ArrayLike, pet: ArrayLike) -> Any:
    """Effective precipitation of EEMT_TRAD, ``P_eff = max(0, PPT - PET)`` (mm per
    period, monthly in every paper).

    Source: Rasmussen et al. 2005, doi:10.2136/sssaj2003.0283 p. 1268 (primary-read);
    SDR-006 A.
    """
    p, e = _floats(ppt, pet)
    return _out(np.maximum(0.0, p - e))


# ------------------------------------------------------------------- wetness index


@equation("water.specific_catchment_area")
def specific_catchment_area(
    n_cells: ArrayLike, cx: ArrayLike, cy: ArrayLike, w: ArrayLike
) -> Any:
    """Specific catchment area ``a = n * cx * cy / w`` (m).

    ``n`` is the flow-accumulation count (the cell itself included, n >= 1), ``cx``,
    ``cy`` the cell sizes (m) and ``w`` the contour width (m); square cells with w = c
    give ``a = n c``.

    Source: GRASS 8.5.0 raster/r.watershed/ram/do_cum.c :205, :499 (primary-read);
    SDR-016 A.
    """
    n, x, y, ww = _floats(n_cells, cx, cy, w)
    return _out(n * x * y / ww)


@equation("water.twi")
def twi(a: ArrayLike, beta: ArrayLike) -> Any:
    """Topographic wetness index ``lambda = ln(a / tan(beta))``.

    ``a`` is the specific catchment area in metres, ``beta`` the slope in RADIANS,
    0 < beta < pi/2 (beta = 0 is outside the domain: use :func:`twi_floored`). The value
    depends on the length unit of ``a`` (ln k is added when ``a`` is scaled by k).

    Source: Beven and Kirkby 1979, restated in Rasmussen et al. 2015, VZJ
    doi:10.2136/vzj2014.07.0102 p. 8 (secondary-read); SDR-016 A.
    """
    aa, b = _floats(a, beta)
    return _out(np.log(aa / np.tan(b)))


@equation("water.twi_slope_floor")
def twi_floored(a: ArrayLike, beta: ArrayLike, t_min: ArrayLike = TWI_TAN_FLOOR) -> Any:
    """Wetness index with a floor on the slope gradient,
    ``lambda_f = ln(a / max(tan(beta), t_min))``.

    ``a`` in metres, ``beta`` in radians (0 <= beta < pi/2), ``t_min > 0`` (default
    0.001). Equal to :func:`twi` wherever ``tan(beta) >= t_min``.

    Source: none (scripts/eemt_smoke_test.py:299-302,
    pinaleno/scripts/precompute_twi.sh:36; registry verification "unsourced");
    flat-cell rule of SDR-016 A.
    """
    aa, b, t = _floats(a, beta, t_min)
    return _out(np.log(aa / np.maximum(np.tan(b), t)))


def _right_sum(xs: list[NDArray[np.floating[Any]]]) -> NDArray[np.floating[Any]]:
    # Lean Water.listSum: x1 + (x2 + (... + (xN + 0.0))).
    acc: Any = 0.0
    for x in reversed(xs):
        acc = x + acc
    return np.asarray(acc)


@equation("water.mcwi_alpha")
def mcwi_alpha(*lambdas: ArrayLike) -> tuple[Any, ...]:
    """Mass-conservative wetness weights of the N cells of one normalisation domain:
    ``alpha_i = max(0, lambda_i) / mean_j max(0, lambda_j)`` (dimensionless).

    The positional arguments are the wetness indices ``lambda_1 .. lambda_N`` of the
    domain (the Lean kernel's list); arrays broadcast, so each element position is an
    independent domain. Returns a tuple of N weights with ``sum alpha_i = N``. Requires
    at least one ``lambda_j > 0`` (otherwise 0/0). A NaN in any argument makes every
    weight of that domain NaN. For a whole raster use :func:`mcwi_alpha_field`.

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 9 p. 8
    (primary-read), with the approved rule for lambda <= 0 (SDR-011 A).
    """
    if not lambdas:
        raise TypeError("mcwi_alpha needs at least one wetness index")
    lam = _floats(*lambdas)
    pos = [np.maximum(0.0, x) for x in lam]
    mean = _right_sum(pos) / float(len(pos))
    return tuple(_out(x / mean) for x in pos)


def mcwi_alpha_field(lam: ArrayLike) -> Any:
    """:func:`mcwi_alpha` over every valid cell of one raster.

    The normalisation domain is all non-NaN cells of ``lam`` (SDR-011 A: "over the valid
    cells of the normalisation domain"; the whole valid DEM domain, never per tile).
    NaN cells stay NaN and do not enter the mean. Requires at least one cell with
    ``lambda > 0``; otherwise every valid weight is NaN.
    """
    (x,) = _floats(lam)
    pos = np.maximum(0.0, x)
    valid = ~np.isnan(pos)
    n = int(np.count_nonzero(valid))
    if n == 0:
        return _out(np.full_like(pos, np.nan))
    mean = pos[valid].sum(dtype=pos.dtype) / pos.dtype.type(n)
    if not mean > 0.0:
        return _out(np.where(valid, np.nan, pos))
    return _out(pos / mean)


@equation("water.redistributed_flux")
def redistributed_flux(alpha: ArrayLike, p_eff: ArrayLike) -> Any:
    """Topographically redistributed effective precipitation ``F_i = alpha_i * P_eff,i``
    (mm per period; the unit of ``p_eff``).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 Eq. 10 p. 8
    (primary-read); SDR-011 A.
    """
    a, p = _floats(alpha, p_eff)
    return _out(a * p)
