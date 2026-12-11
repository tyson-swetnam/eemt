# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: aboveground biomass and its energy from a LiDAR tree census (family
``biomass`` of equations/registry.toml).

The landscape energetics of notebooks/energetics.ipynb, as shared core functions
(SDR-060 A asks for them in the core):

* tree tops: variable-window local maxima of the smoothed canopy height model, one top
  per connected plateau of equal maxima, none in the edge strip or on filled cells
  (:func:`treetop_local_maxima`, SDR-060 (1), owner Q8);
* crown diameter modelled from height, ``CD = 1.2 H^0.6``
  (:func:`crown_diameter_from_height`, an unsourced assumption kept and documented as
  such, SDR-058 A);
* Jucker et al. (2017) aboveground biomass of a gymnosperm with the source's
  back-transformation correction ``exp(0.204^2 / 2)`` (:func:`jucker_agb`,
  :func:`backtransform_correction`, SDR-057 A);
* tree energy ``AGB x HHV`` (:func:`tree_energy`), the landscape sum
  (:func:`landscape_energy_sum`) and the energy density over the searched area
  (:func:`energy_density`, :func:`energy_density_mj_per_ha`, SDR-060 A (2): A is the
  detection extent, :func:`search_mask`);
* the map coordinates of a tree top, the centre of its cell (:func:`pixel_centre`).

The scalar kernels are the Lean kernels of ``lean4-verification/EEMTKernel/
BiomassSupport.lean`` (namespace ``EEMT.Biomass``), written with the same operations in
the same order so that they agree with ``equations/refvec/biomass-support.json``. Pure
NumPy: the tree-top detector implements its maximum filter (SciPy ``maximum_filter``
with the default ``mode='reflect'``) and the 8-connected plateau labelling itself.
Units: heights and crown diameters m, biomass kg, energy MJ, areas m2.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import floats, out, reject_multi_output
from eemt_core._registry import equation

__all__ = [
    "EDGE_PX",
    "HEIGHT_WINDOWS",
    "JUCKER_EXPONENT",
    "JUCKER_RSE",
    "JUCKER_SCALE",
    "backtransform_correction",
    "crown_diameter_from_height",
    "energy_density",
    "energy_density_mj_per_ha",
    "jucker_agb",
    "landscape_energy_sum",
    "pixel_centre",
    "search_mask",
    "tree_energy",
    "treetop_local_maxima",
]

Float = float | NDArray[np.floating]

#: Jucker et al. 2017 Eq. 7 (gymnosperms): back-transformed scaling constant
#: ``exp(alpha)`` [kg m^-3.58], exponent of ``H CD`` and residual standard error of the
#: log-log fit.
JUCKER_SCALE = 0.109
JUCKER_EXPONENT = 1.79
JUCKER_RSE = 0.204
#: Height classes of the variable-window local-maximum detector: (min height m, max
#: height m, square window in pixels at 0.5 m), notebooks/energetics.ipynb.
HEIGHT_WINDOWS: tuple[tuple[float, float, int], ...] = (
    (3.0, 6.0, 6),
    (6.0, 10.0, 10),
    (10.0, 15.0, 14),
    (15.0, 20.0, 18),
    (20.0, 35.0, 22),
)
#: Cells at each edge where no tree top is accepted (2 m at 0.5 m).
EDGE_PX = 4


# --- allometry ------------------------------------------------------------------------


@equation("biomass.backtransform_correction")
def backtransform_correction(sigma: ArrayLike) -> Float:
    """Correction factor for the bias of back-transforming a log-log regression,
    ``CF = exp(sigma^2 / 2)`` [1].

    Args:
        sigma: residual standard error of the log-scale fit (natural logarithm) [1].

    Returns:
        ``CF >= 1``; 1.021026 for the Jucker et al. (2017) gymnosperm fit
        (``sigma = 0.204``), not the 1.02 of the legacy notebook (SDR-057 A).

    Source: Jucker et al. 2017, Glob. Change Biol. 23:177-190, doi:10.1111/gcb.13388,
    before Eq. 4 and Eq. 7, citing Baskerville 1972 (registry row
    biomass.backtransform_correction). Lean: ``EEMT.Biomass.backtransformCF``.
    """
    (s,) = floats(sigma)
    return out(np.exp(s * s / 2.0))


@equation("biomass.crown_diameter_from_height")
def crown_diameter_from_height(height_m: ArrayLike) -> Float:
    """Crown diameter modelled from tree height, ``CD = 1.2 H^0.6`` [m].

    An assumption of this workflow, not a measurement: no source is known for the
    allometry (SDR-058 A keeps it and documents it as a model). With it the Jucker model
    becomes a function of height alone, ``AGB = 0.109 * 1.2^1.79 * 1.021026 * H^2.864``
    = ``0.1542 H^2.864`` kg.

    Args:
        height_m: tree height ``H >= 0`` [m].

    Returns:
        ``CD`` [m].

    Source: notebooks/energetics.ipynb (legacy cell 11 line 46); unsourced (SDR-058 A).
    Lean: ``EEMT.Biomass.crownDiameterFromHeight``.
    """
    (h,) = floats(height_m)
    return out(1.2 * np.power(h, 0.6))


@equation("biomass.jucker_agb")
def jucker_agb(height_m: ArrayLike, crown_diameter_m: ArrayLike) -> Float:
    """Aboveground biomass of a gymnosperm tree,
    ``AGB = 0.109 (H CD)^1.79 exp(0.204^2 / 2)`` [kg].

    ``0.109`` is the back-transformed scaling constant ``exp(alpha)`` of the log-log fit
    and ``exp(0.204^2/2) = 1.021026`` its back-transformation correction
    (:func:`backtransform_correction`, SDR-057 A).

    Args:
        height_m: tree height ``H > 0`` [m].
        crown_diameter_m: crown diameter ``CD > 0`` [m] (measured, or modelled by
            :func:`crown_diameter_from_height`).

    Returns:
        ``AGB`` [kg].

    Source: Jucker et al. 2017, Glob. Change Biol. 23:177-190, doi:10.1111/gcb.13388,
    Eq. 7 (gymnosperms); SDR-057 A. Lean: ``EEMT.Biomass.juckerAgb``.
    """
    h, cd = floats(height_m, crown_diameter_m)
    cf = float(backtransform_correction(JUCKER_RSE))  # a Python float keeps float32
    return out(JUCKER_SCALE * np.power(h * cd, JUCKER_EXPONENT) * cf)


# --- energy ---------------------------------------------------------------------------


@equation("biomass.tree_energy")
def tree_energy(agb_kg: ArrayLike, hhv_mj_per_kg: ArrayLike) -> Float:
    """Energy content of a tree's aboveground biomass, ``E_i = AGB_i * HHV`` [MJ].

    Args:
        agb_kg: aboveground biomass [kg] (:func:`jucker_agb`).
        hhv_mj_per_kg: higher heating value of the wood [MJ kg-1] (the notebook uses the
            mean of the nine documented Pinus values, SDR-059).

    Returns:
        ``E_i`` [MJ].

    Source: definition (kg x MJ kg-1 = MJ); docs/energetics.md. Lean:
    ``EEMT.Biomass.treeEnergy``.
    """
    a, h = floats(agb_kg, hhv_mj_per_kg)
    return out(a * h)


@equation("biomass.landscape_energy_sum")
def landscape_energy_sum(*tree_energies_mj: ArrayLike) -> Float:
    """Landscape aboveground energy ``E_total = sum_i E_i`` [MJ].

    Positional arguments: the tree energies ``E_1 .. E_n`` [MJ], summed left to right
    from 0 (the order of the Lean ``listSum``); each argument may be an array (one
    landscape per element, broadcast). For a census held in one 1-D array ``E``, call
    ``landscape_energy_sum(*E)``. No argument gives 0.

    Returns:
        ``E_total`` [MJ].

    Source: definition (SDR-060 A; docs/energetics.md:118). Lean:
    ``EEMT.Support.listSum``.
    """
    if not tree_energies_mj:
        return np.float64(0.0)
    xs = floats(*tree_energies_mj)
    acc: Any = 0.0
    for x in xs:
        acc = acc + x
    return out(np.asarray(acc, dtype=xs[0].dtype))


@equation("biomass.energy_density")
def energy_density(e_total_mj: ArrayLike, area_m2: ArrayLike) -> Float:
    """Energy density ``e = E_total / A`` [MJ m-2].

    ``A`` is the area over which the trees were searched (SDR-060 A (2): the detection
    extent, :func:`search_mask` times the cell area), not an unrelated catchment area.

    Args:
        e_total_mj: landscape energy [MJ] (:func:`landscape_energy_sum`).
        area_m2: area ``A > 0`` [m2].

    Returns:
        ``e`` [MJ m-2].

    Source: definition (SDR-060 A). Lean: ``EEMT.Biomass.energyDensity``.
    """
    e, a = floats(e_total_mj, area_m2)
    return out(e / a)


@equation("biomass.density_rasterisation")
def energy_density_mj_per_ha(e_total_mj: ArrayLike, area_m2: ArrayLike) -> Float:
    """Energy density in MJ per hectare, ``e = E / (A / 10000)`` [MJ ha-1].

    The unit conversion of SDR-060 A: used for the density of one grid cell (summed tree
    energy over the cell area) and for a whole census over its searched area.

    Args:
        e_total_mj: summed tree energy [MJ].
        area_m2: area ``A > 0`` [m2] (1 ha = 10000 m2).

    Returns:
        ``e`` [MJ ha-1].

    Source: definition (SDR-060 A (4)). Lean: ``EEMT.Biomass.cellEnergyDensityHa``.
    """
    e, a = floats(e_total_mj, area_m2)
    return out(e / (a / 10000.0))


@equation("biomass.pixel_centre_georef")
def pixel_centre(origin_m: ArrayLike, size_m: ArrayLike, idx: ArrayLike) -> Float:
    """Map coordinate of the centre of a raster cell, ``x = c + (col + 1/2) a`` [m].

    One axis of a north-up affine geotransform (GDAL order ``(c, a, b, f, d, e)``
    with ``b = d = 0``): call it with ``(c, a, col)`` for the easting and with
    ``(f, e, row)`` for the northing of a tree top (``e < 0``).

    Args:
        origin_m: coordinate of the raster's outer edge, ``c`` or ``f`` [m].
        size_m: signed cell size, ``a`` (> 0) or ``e`` (< 0 for north-up) [m].
        idx: zero-based column or row index of the cell [1].

    Returns:
        Coordinate of the cell centre [m].

    Source: GDAL affine geotransform convention, AREA_OR_POINT = Area (recalled;
    registry row biomass.pixel_centre_georef, checked on the published census).
    Lean: ``EEMT.Biomass.pixelCentre``.
    """
    o, a, i = floats(origin_m, size_m, idx)
    return out(o + (i + 0.5) * a)


# --- tree-top detection ---------------------------------------------------------------


def search_mask(
    shape: tuple[int, int],
    edge_px: int = EDGE_PX,
    exclude: ArrayLike | None = None,
) -> NDArray[np.bool_]:
    """Cells where a tree top may be detected: not in the ``edge_px`` strip at each
    edge of the raster and not ``exclude``d (filled LiDAR bins, owner Q8). The area of
    the census is ``count(mask) * cell area`` (SDR-060 A (2)). Not an equation (no
    registry row): the extent shared by :func:`treetop_local_maxima` and the area."""
    if exclude is None:
        ok = np.ones(shape, dtype=bool)
    else:
        ex = np.asarray(exclude, dtype=bool)
        if ex.shape != tuple(shape):
            raise ValueError(f"exclude has shape {ex.shape}, expected {tuple(shape)}")
        ok = ~ex
    e = int(edge_px)
    if e < 0:
        raise ValueError("edge_px must be >= 0")
    if e:
        ok[:e, :] = False
        ok[-e:, :] = False
        ok[:, :e] = False
        ok[:, -e:] = False
    return ok


def _max_filter_1d(a: NDArray[np.float64], size: int, axis: int) -> NDArray[np.float64]:
    """Running maximum over ``size`` cells along ``axis``: output ``i`` is the maximum
    of input ``i - size//2 .. i - size//2 + size - 1`` with half-sample symmetric
    extension at the ends (SciPy ``maximum_filter1d(mode='reflect', origin=0)``).
    Van Herk / Gil-Werman: two cumulative maxima per block of ``size`` cells."""
    x = np.moveaxis(a, axis, -1)
    n = x.shape[-1]
    before = size // 2
    after = size - 1 - before
    pad = [(0, 0)] * (x.ndim - 1) + [(before, after)]
    p = np.pad(x, pad, mode="symmetric")
    length = p.shape[-1]
    blocks = -(-length // size)
    tail = blocks * size - length
    if tail:
        p = np.pad(p, [(0, 0)] * (x.ndim - 1) + [(0, tail)], constant_values=-np.inf)
    shp = (*p.shape[:-1], blocks, size)
    g = np.maximum.accumulate(p.reshape(shp), axis=-1).reshape(p.shape)
    h = np.maximum.accumulate(p.reshape(shp)[..., ::-1], axis=-1)[..., ::-1]
    h = h.reshape(p.shape)
    res = np.maximum(h[..., :n], g[..., size - 1 : size - 1 + n])
    return np.moveaxis(res, -1, axis)


def _max_filter(a: NDArray[np.float64], size: int) -> NDArray[np.float64]:
    """``size x size`` running maximum (separable: rows, then columns)."""
    return _max_filter_1d(_max_filter_1d(a, size, 0), size, 1)


def _one_per_plateau(tops: NDArray[np.bool_]) -> NDArray[np.bool_]:
    """Keep one cell of every 8-connected group of ``tops``: the member nearest the
    group's centroid, the first in row-major order on a tie."""
    nrow, ncol = tops.shape
    idx = np.flatnonzero(tops)  # row-major order
    n = idx.size
    res = np.zeros_like(tops)
    if n == 0:
        return res
    r, c = np.divmod(idx, ncol)
    src, dst = [], []
    for dr, dc in ((0, 1), (1, -1), (1, 0), (1, 1)):  # each 8-neighbour pair once
        rr, cc = r + dr, c + dc
        ok = (rr < nrow) & (cc >= 0) & (cc < ncol)
        nb = rr * ncol + cc
        pos = np.minimum(np.searchsorted(idx, nb), n - 1)
        hit = ok & (idx[pos] == nb)
        src.append(np.flatnonzero(hit))
        dst.append(pos[hit])
    a = np.concatenate(src)
    b = np.concatenate(dst)
    # connected components: minimum-label propagation with pointer jumping
    lab = np.arange(n)
    while True:
        new = lab.copy()
        np.minimum.at(new, a, lab[b])
        np.minimum.at(new, b, lab[a])
        while True:
            jumped = new[new]
            if np.array_equal(jumped, new):
                break
            new = jumped
        if np.array_equal(new, lab):
            break
        lab = new
    count = np.bincount(lab, minlength=n)
    with np.errstate(invalid="ignore", divide="ignore"):
        mr = np.bincount(lab, weights=r, minlength=n) / count
        mc = np.bincount(lab, weights=c, minlength=n) / count
    d2 = (r - mr[lab]) ** 2 + (c - mc[lab]) ** 2
    order = np.lexsort((np.arange(n), d2, lab))
    first = order[np.r_[True, lab[order][1:] != lab[order][:-1]]]
    res.flat[idx[first]] = True
    return res


@equation("biomass.treetop_local_maxima")
def treetop_local_maxima(
    chm_smooth_m: ArrayLike,
    windows: Sequence[tuple[float, float, int]] = HEIGHT_WINDOWS,
    edge_px: int = EDGE_PX,
    exclude: ArrayLike | None = None,
) -> NDArray[np.bool_]:
    """Tree tops of a smoothed canopy height model: variable-window local maxima, one
    per connected plateau (boolean raster).

    A cell is a candidate when it equals the maximum of the ``w x w`` window around it
    and its height lies in ``[h_min, h_max)`` of a class ``(h_min, h_max, w)`` of
    ``windows`` (the window grows with height). Candidates in the ``edge_px`` strip or
    where ``exclude`` is true (filled LiDAR bins) are dropped (:func:`search_mask`).
    Every 8-connected group of the remaining candidates (a flat plateau of the smoothed
    CHM gives one per cell) keeps one cell, the member nearest the group's centroid
    (SDR-060 A (1)); the legacy rule kept all of them (47 % of the published census).

    Args:
        chm_smooth_m: smoothed canopy height model [m], 2-D, finite (the notebook uses
            a Gaussian filter, sigma 2 px, of the 0.5 m CHM with nodata set to 0).
        windows: height classes ``(h_min m, h_max m, window px)``.
        edge_px: width of the excluded edge strip [cells].
        exclude: boolean raster of cells where no top may be (same shape) or None.

    Returns:
        Boolean raster, True at the tree tops.

    Raises:
        ValueError: the CHM is not 2-D or holds a non-finite value.

    Source: variable-window local maxima after Swetnam and Falk 2014 (For. Ecol. Manage.
    323:158-167; not read: the window table and 3 m floor are unverified, registry
    verification 'unsourced'); plateau and fill handling SDR-060 A (1), owner Q8. The
    window of size ``w`` covers offsets ``-floor(w/2) .. w-1-floor(w/2)`` with
    half-sample symmetric extension at the raster edge, as SciPy's ``maximum_filter``.
    Lean: no kernel (an image filter); plateau theorems in
    ``EEMTVerify.BiomassSupport.TreeTops``.
    """
    reject_multi_output(chm_smooth_m, exclude)
    chm = np.asarray(chm_smooth_m, dtype=np.float64)
    if chm.ndim != 2:
        raise ValueError(f"the CHM must be 2-D, got shape {chm.shape}")
    if not np.all(np.isfinite(chm)):
        raise ValueError("the CHM holds non-finite values; set nodata to 0 first")
    tops = np.zeros(chm.shape, dtype=bool)
    filtered: dict[int, NDArray[np.float64]] = {}
    for h_min, h_max, win in windows:
        w = int(win)
        if w < 1:
            raise ValueError(f"window size must be >= 1, got {win}")
        if w not in filtered:
            filtered[w] = _max_filter(chm, w)
        tops |= (filtered[w] == chm) & (chm >= h_min) & (chm < h_max)
    tops &= search_mask(chm.shape, edge_px, exclude)
    return _one_per_plateau(tops)
