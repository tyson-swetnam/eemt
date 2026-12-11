# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: terrain equations (see equations/registry.toml, family ``terrain``).

NumPy transcriptions of the Lean kernels in
``lean4-verification/EEMTKernel/TerrainHorizon.lean``; arguments in the kernel order
(the order of the reference-vector inputs in ``equations/refvec/terrain-horizon.json``).

Frames (SDR-021 A):

* gradient ``p = dz/dx`` (x east), ``q = dz/dy`` (y north), as Horn (1981) p. 16;
* compass aspect ``c``: azimuth of the downslope direction, clockwise from north,
  radians in ``[0, 2 pi)`` (0 north, pi/2 east, pi south, 3 pi/2 west);
* GRASS counter-clockwise-from-east aspect ``theta``: degrees in ``(0, 360]`` (90 north,
  180 west, 270 south, 360 east), ``0`` reserved for flat cells; the frame r.sun reads.

Arrays broadcast; the floating dtype of the inputs is kept (integers become float64);
a NaN in any input gives NaN in that element of every result.
"""

from __future__ import annotations

from typing import Any, NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._registry import equation

__all__ = [
    "Northness",
    "Slope",
    "aspect_ccw_east",
    "aspect_compass",
    "horn_dzdx",
    "horn_dzdy",
    "horn_gradient",
    "northness",
    "slope_from_gradient",
    "swap_angle_frame",
]

#: binary64 value nearest to pi (the Lean ``Elem.pi`` of the Float instance).
_PI = 3.141592653589793


def _floats(*xs: ArrayLike) -> list[NDArray[np.floating[Any]]]:
    """The inputs as arrays of one common floating dtype (never modifies an input)."""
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


class Slope(NamedTuple):
    """Slope angle (radians) and percent slope of the same gradient."""

    beta_rad: Any
    slope_percent: Any


class Northness(NamedTuple):
    """Northness from the gradient (``n``, the canonical value) and the documented
    angle form ``cos(c) sin(beta)`` evaluated through the aspect and slope kernels
    (``n_from_angles``; equal to ``n`` within a few ulp on sloping cells)."""

    n: Any
    n_from_angles: Any


# ------------------------------------------------------------------------ gradient


@equation("terrain.horn_dzdx")
def horn_dzdx(
    z_nw: ArrayLike,
    z_w: ArrayLike,
    z_sw: ArrayLike,
    z_ne: ArrayLike,
    z_e: ArrayLike,
    z_se: ArrayLike,
    dx: ArrayLike,
) -> Any:
    """Horn's west-to-east gradient
    ``p = ((z_NE + 2 z_E + z_SE) - (z_NW + 2 z_W + z_SW)) / (8 dx)`` (dimensionless).

    ``dx`` > 0 is the east-west cell size in the length unit of z. GRASS r.slope.aspect
    and gdaldem hold ``-p`` (west minus east); the sign here is Horn's.

    Source: Horn 1981, doi:10.1109/PROC.1981.11918 p. 18 Sec. IX (primary-read);
    SDR-034 A, SDR-035 A.
    """
    nw, w, sw, ne, e, se, d = _floats(z_nw, z_w, z_sw, z_ne, z_e, z_se, dx)
    return _out(((ne + 2.0 * e + se) - (nw + 2.0 * w + sw)) / (8.0 * d))


@equation("terrain.horn_dzdy")
def horn_dzdy(
    z_nw: ArrayLike,
    z_n: ArrayLike,
    z_ne: ArrayLike,
    z_sw: ArrayLike,
    z_s: ArrayLike,
    z_se: ArrayLike,
    dy: ArrayLike,
) -> Any:
    """Horn's south-to-north gradient
    ``q = ((z_NW + 2 z_N + z_NE) - (z_SW + 2 z_S + z_SE)) / (8 dy)`` (dimensionless).

    Source: Horn 1981, doi:10.1109/PROC.1981.11918 p. 18 Sec. IX (primary-read);
    SDR-034 A, SDR-035 A.
    """
    nw, n, ne, sw, s, se, d = _floats(z_nw, z_n, z_ne, z_sw, z_s, z_se, dy)
    return _out(((nw + 2.0 * n + ne) - (sw + 2.0 * s + se)) / (8.0 * d))


def horn_gradient(dem: ArrayLike, dx: float, dy: float) -> tuple[Any, Any]:
    """Horn gradients ``(p, q)`` of a north-up raster (row 0 is the northern edge,
    column 0 the western edge), cell sizes ``dx``, ``dy`` > 0 in the unit of z.

    Applies :func:`horn_dzdx` and :func:`horn_dzdy` to every interior cell. The outer
    ring has no complete 3x3 window and is NaN, as is every cell whose window holds a
    NaN.
    """
    (z,) = _floats(dem)
    if z.ndim != 2:
        raise ValueError(f"dem must be 2-D, got shape {z.shape}")
    p = np.full(z.shape, np.nan, dtype=z.dtype)
    q = np.full(z.shape, np.nan, dtype=z.dtype)
    if z.shape[0] >= 3 and z.shape[1] >= 3:
        nw, n, ne = z[:-2, :-2], z[:-2, 1:-1], z[:-2, 2:]
        w, e = z[1:-1, :-2], z[1:-1, 2:]
        sw, s, se = z[2:, :-2], z[2:, 1:-1], z[2:, 2:]
        p[1:-1, 1:-1] = horn_dzdx(nw, w, sw, ne, e, se, z.dtype.type(dx))
        q[1:-1, 1:-1] = horn_dzdy(nw, n, ne, sw, s, se, z.dtype.type(dy))
    return p, q


@equation("terrain.slope_from_gradient")
def slope_from_gradient(p: ArrayLike, q: ArrayLike) -> Slope:
    """Slope from the gradient: ``beta = atan(sqrt(p^2 + q^2))`` in radians, in
    ``[0, pi/2)``, and the percent slope ``100 sqrt(p^2 + q^2)`` (GRASS format=percent).

    Source: GRASS 8.5.0 raster/r.slope.aspect/main.c:815-817 (primary-read).
    """
    pp, qq = _floats(p, q)
    g = np.sqrt(pp * pp + qq * qq)
    return Slope(_out(np.arctan(g)), _out(100.0 * g))


# -------------------------------------------------------------------------- aspect


@equation("terrain.aspect_compass")
def aspect_compass(p: ArrayLike, q: ArrayLike) -> Any:
    """Compass aspect of the downslope direction, ``c = atan2(-p, -q) mod 2 pi``,
    radians in ``[0, 2 pi)`` (0 north, pi/2 east, pi south, 3 pi/2 west).

    Undefined on flat cells (``p = q = 0``, where this returns pi from
    ``atan2(-0, -0)``): gate on slope > 0. A value that rounds to exactly 2 pi after
    the wrap is returned as 0, as in the Lean kernel.

    Source: GRASS 8.5.0 raster/r.slope.aspect/main.c:811-812, :878-895 (primary-read);
    SDR-021 A.
    """
    pp, qq = _floats(p, q)
    a = np.arctan2(-pp, -qq)
    two_pi = 2.0 * _PI
    wrapped = a + two_pi
    neg = np.where(wrapped < two_pi, wrapped, 0.0)
    return _out(np.where(a < 0.0, neg, a).astype(pp.dtype, copy=False))


@equation("terrain.aspect_ccw_east")
def aspect_ccw_east(p: ArrayLike, q: ArrayLike) -> Any:
    """GRASS r.slope.aspect default aspect: ``theta = atan2(-q, -p)`` in degrees,
    counter-clockwise from east, ``theta <= 0 -> theta + 360``, so ``(0, 360]`` (90
    north, 180 west, 270 south, 360 east); ``0`` on flat cells (``p^2 + q^2 = 0``).

    Source: GRASS 8.5.0 raster/r.slope.aspect/main.c:875-890 (primary-read).
    """
    pp, qq = _floats(p, q)
    a = np.arctan2(-qq, -pp) * (180.0 / _PI)
    a = np.where(a <= 0.0, a + 360.0, a)
    flat = pp * pp + qq * qq <= 0.0
    return _out(np.where(flat, 0.0, a).astype(pp.dtype, copy=False))


@equation("terrain.aspect_frame_conversion")
def swap_angle_frame(angle_deg: ArrayLike) -> Any:
    """Convert an angle between the counter-clockwise-from-east and the
    clockwise-from-north frames: ``(450 - a) mod 360``, degrees in ``[0, 360)``.

    The map is its own inverse, so the same call converts in both directions (east
    0 <-> 90, north 90 <-> 0, west 180 <-> 270, south 270 <-> 180). It does not keep
    the GRASS flat sentinel: GRASS's piecewise form maps 0 -> 0 and north to 360; mask
    flat cells before converting. A result that rounds to 360 is returned as 0.

    Source: GRASS 8.5.0 r.slope.aspect manual r.slope.aspect.md:198
    (``(450 - a) % 360``) and main.c:66-80 (primary-read).
    """
    (a,) = _floats(angle_deg)
    r = np.mod(450.0 - a, 360.0)
    return _out(np.where(r >= 360.0, 0.0, r).astype(a.dtype, copy=False))


# ----------------------------------------------------------------------- northness


@equation("terrain.northness")
def northness(p: ArrayLike, q: ArrayLike) -> Northness:
    """Northness, the north component of the unit surface normal (dimensionless):
    ``n = -q / sqrt(1 + p^2 + q^2)``, in ``(-1, 1)``, 0 on flat cells.

    This equals the documented ``cos(c) sin(beta)`` (c compass aspect, beta slope) on
    every sloping cell and needs no aspect raster, frame or flat sentinel (SDR-012 A).
    Returns :class:`Northness` ``(n, n_from_angles)``: use ``.n``; ``n_from_angles`` is
    the documented form evaluated through :func:`aspect_compass` and
    :func:`slope_from_gradient` (a cross-check; ``-0.0`` on flat cells).

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102 p. 8 ("the product of
    the cosine of aspect and the sine of slope", primary-read); SDR-012 A.
    """
    pp, qq = _floats(p, q)
    n = -qq / np.sqrt(1.0 + pp * pp + qq * qq)
    c = aspect_compass(pp, qq)
    beta = slope_from_gradient(pp, qq).beta_rad
    return Northness(_out(n), _out(np.cos(c) * np.sin(beta)))
