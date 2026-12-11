# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: Daymet grid indexing and access.

The Daymet V4 North America mosaic is a 1 km grid in a Lambert Conformal Conic
projection (``+proj=lcc +lat_1=25 +lat_2=60 +lat_0=42.5 +lon_0=-100 +x_0=0 +y_0=0
+datum=WGS84``).
Cell ``(col, row)`` has its centre at ``x = X0 + 1000 col``, ``y = Y0 - 1000 row`` with
``X0 = -4560250 m``, ``Y0 = 4984000 m``; cols 0..7813, rows 0..8074 (SDR-064 A).

Verified by execution in S1 (single-pixel service): the 1000 m spacing and the centre
offset (+480 m returns the same cell, +520 m the neighbour; cell col 3985, row 5672 has
its centre at (-575250, -688000)). The absolute origin and grid size come from the
OPeNDAP metadata constants the old scripts carried (registry row
support.daymet_grid_index).
"""

from __future__ import annotations

import math
from typing import Any, NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._registry import equation

__all__ = [
    "LCC",
    "NCOLS",
    "NROWS",
    "STEP_M",
    "X0_M",
    "Y0_M",
    "GridIndex",
    "Window",
    "bbox_window",
    "cell_centres",
    "grid_index",
    "lcc_forward",
]

#: Centre of cell (0, 0), Daymet LCC metres.
X0_M = -4560250.0
Y0_M = 4984000.0
#: Cell size, metres (the legacy scripts derived 999.872 m from a wrong x_last,
#: F-C-250).
STEP_M = 1000.0
#: Grid size: cols 0..NCOLS-1, rows 0..NROWS-1 (last centre x = 3252750 m).
NCOLS = 7814
NROWS = 8075

#: Daymet Lambert Conformal Conic parameters (degrees, metres) on the WGS84 ellipsoid.
LCC = {
    "lat_1": 25.0,
    "lat_2": 60.0,
    "lat_0": 42.5,
    "lon_0": -100.0,
    "a": 6378137.0,
    "inv_f": 298.257223563,
}


class GridIndex(NamedTuple):
    """Column and row of the Daymet cell whose centre is nearest."""

    col: Any
    row: Any


class Window(NamedTuple):
    """Inclusive row and column bounds of a block of Daymet cells."""

    row_min: int
    row_max: int
    col_min: int
    col_max: int


def _lcc_constants() -> tuple[float, float, float, float]:
    a = LCC["a"]
    f = 1.0 / LCC["inv_f"]
    e = math.sqrt(2.0 * f - f * f)

    def m(phi: float) -> float:
        s = math.sin(phi)
        return math.cos(phi) / math.sqrt(1.0 - e * e * s * s)

    def t(phi: float) -> float:
        s = math.sin(phi)
        return math.tan(math.pi / 4.0 - phi / 2.0) / (
            (1.0 - e * s) / (1.0 + e * s)
        ) ** (e / 2.0)

    p1, p2, p0 = (math.radians(LCC[k]) for k in ("lat_1", "lat_2", "lat_0"))
    n = (math.log(m(p1)) - math.log(m(p2))) / (math.log(t(p1)) - math.log(t(p2)))
    big_f = m(p1) / (n * t(p1) ** n)
    rho0 = a * big_f * t(p0) ** n
    return e, n, a * big_f, rho0


_E, _N, _AF, _RHO0 = _lcc_constants()


def lcc_forward(lon_deg: ArrayLike, lat_deg: ArrayLike) -> tuple[Any, Any]:
    """Project longitude/latitude (degrees, WGS84) to Daymet LCC ``(x, y)`` metres.

    Ellipsoidal Lambert Conformal Conic, two standard parallels (Snyder 1987, USGS
    Professional Paper 1395, Eqs. 15-1 to 15-11, recalled): ``x = rho sin(theta)``,
    ``y = rho_0 - rho cos(theta)``, ``rho = a F t^n``, ``theta = n (lon - lon_0)``.
    Agrees with PROJ 9.8.1 to a few centimetres at the S1 probe points.
    """
    lon = np.asarray(lon_deg, dtype=np.float64)
    lat = np.asarray(lat_deg, dtype=np.float64)
    phi = np.radians(lat)
    s = np.sin(phi)
    t = np.tan(np.pi / 4.0 - phi / 2.0) / ((1.0 - _E * s) / (1.0 + _E * s)) ** (
        _E / 2.0
    )
    rho = _AF * t**_N
    theta = _N * np.radians(lon - LCC["lon_0"])
    x = rho * np.sin(theta)
    y = _RHO0 - rho * np.cos(theta)
    return (x[()] if x.ndim == 0 else x), (y[()] if y.ndim == 0 else y)


def _index(
    x: NDArray[np.float64], y: NDArray[np.float64]
) -> tuple[NDArray[Any], NDArray[Any]]:
    col = np.floor((x - X0_M) / STEP_M + 0.5).astype(np.int64)
    row = np.floor((Y0_M - y) / STEP_M + 0.5).astype(np.int64)
    return col, row


@equation("support.daymet_grid_index")
def grid_index(x: ArrayLike, y: ArrayLike, *, strict: bool = True) -> GridIndex:
    """Daymet cell of a projected coordinate by nearest centre:
    ``col = floor((x - X0)/1000 + 1/2)``, ``row = floor((Y0 - y)/1000 + 1/2)``.

    ``x``, ``y`` in Daymet LCC metres (finite). With ``strict`` (default) a point whose
    cell lies outside cols 0..7813 / rows 0..8074 raises ``ValueError``; otherwise the
    raw indices are returned. Results are int64 (scalars for scalar input).

    Source: SDR-064 A (fixed 1000 m step from the grid origin, nearest centre instead of
    truncation); S1 execution evidence (registry row support.daymet_grid_index).
    """
    xa = np.asarray(x, dtype=np.float64)
    ya = np.asarray(y, dtype=np.float64)
    if not (np.all(np.isfinite(xa)) and np.all(np.isfinite(ya))):
        raise ValueError("grid_index needs finite coordinates")
    col, row = _index(xa, ya)
    if strict and (
        np.any(col < 0)
        or np.any(col >= NCOLS)
        or np.any(row < 0)
        or np.any(row >= NROWS)
    ):
        raise ValueError(
            "coordinate outside the Daymet grid (cols 0..7813, rows 0..8074)"
        )
    return GridIndex(
        col[()] if col.ndim == 0 else col, row[()] if row.ndim == 0 else row
    )


def _boundary(
    west: float, south: float, east: float, north: float, n: int
) -> tuple[Any, Any]:
    lons = np.linspace(west, east, n + 1)
    lats = np.linspace(south, north, n + 1)
    lon = np.concatenate(
        [lons, lons, np.full_like(lats, west), np.full_like(lats, east)]
    )
    lat = np.concatenate(
        [np.full_like(lons, south), np.full_like(lons, north), lats, lats]
    )
    lon0 = LCC["lon_0"]
    if west < lon0 < east:
        # The southern parallel's lowest y and the northern one's lowest y lie on the
        # central meridian (parallels are arcs centred on the cone apex).
        lon = np.append(lon, [lon0, lon0])
        lat = np.append(lat, [south, north])
    return lon, lat


@equation("support.daymet_bbox_window")
def bbox_window(
    west: float,
    south: float,
    east: float,
    north: float,
    buffer: int = 1,
    *,
    densify: int = 32,
) -> Window:
    """Daymet cell window covering a longitude/latitude box, clamped to the grid.

    The box boundary (all four corners, ``densify`` segments per edge, and the
    central-meridian points when the box straddles -100 degrees) is projected with
    :func:`lcc_forward`; the window is the hull of the nearest-centre indices of those
    points, widened by ``buffer`` cells on every side (default 1: bilinear resampling to
    the DEM grid needs the cell centres just outside the box), then clamped to cols
    0..7813 and rows 0..8074.

    Source: SDR-064 A (hull over all four corners plus the central-meridian point, plus
    the buffer; the legacy scripts used only the SW and NE corners, F-C-228); registry
    row support.daymet_bbox_window (derived, "unsourced").
    """
    vals = (west, south, east, north)
    if not all(math.isfinite(v) for v in vals):
        raise ValueError("bbox_window needs finite bounds")
    if not (west < east and south < north):
        raise ValueError(f"need west < east and south < north, got {vals}")
    if not (-90.0 < south and north <= 90.0):
        raise ValueError("latitudes must lie in (-90, 90]")
    if buffer < 0 or densify < 1:
        raise ValueError("buffer must be >= 0 and densify >= 1")
    lon, lat = _boundary(west, south, east, north, densify)
    x, y = lcc_forward(lon, lat)
    col, row = _index(np.asarray(x), np.asarray(y))
    c0, c1 = int(col.min()) - buffer, int(col.max()) + buffer
    r0, r1 = int(row.min()) - buffer, int(row.max()) + buffer
    if c1 < 0 or c0 >= NCOLS or r1 < 0 or r0 >= NROWS:
        raise ValueError(f"box {vals} does not intersect the Daymet grid")
    return Window(max(r0, 0), min(r1, NROWS - 1), max(c0, 0), min(c1, NCOLS - 1))


def cell_centres(window: Window) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """The x (west to east) and y (north to south) cell-centre coordinates of a window,
    to compare with the coordinate arrays a download returns (SDR-064 A)."""
    cols = np.arange(window.col_min, window.col_max + 1, dtype=np.float64)
    rows = np.arange(window.row_min, window.row_max + 1, dtype=np.float64)
    return X0_M + STEP_M * cols, Y0_M - STEP_M * rows
