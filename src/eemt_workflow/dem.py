# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: inputs derived from the DEM grid.

* :func:`reference_elevation`: the reference elevation ``z_ref`` of the lapse-rate
  adjustment on the DEM grid. SDR-046 A (approved): the elevation Daymet assigns to each
  1 km cell (``elevation.nc``), resampled to the DEM grid with the same method and
  weights as the temperatures (bilinear, :func:`eemt_workflow.daymet.to_grid`). Where
  no Daymet elevation file exists (the Earthdata OPeNDAP granules carry none) the caller
  may ask explicitly for ``source="dem-block-mean"``: the fine DEM block-averaged onto
  the exact Daymet subset grid (:func:`block_average`), resampled the same way. That is
  a fallback, not the approved option, and is never chosen silently.
* :func:`block_average` / :func:`dem_1km`: the 1 km reference DEM, the mean of the fine
  DEM cells whose centres fall in each Daymet cell of a given window (cells the DEM does
  not reach are NaN; edge cells average the covered part, F-C-141 - which is why it is
  only the fallback).
* :func:`pixel_latitude`, :func:`monthly_daylight_hours`, :func:`daylight_hours`: the
  astronomical day length that is the Hamon ``H`` (SDR-028 A), from the latitude of each
  DEM cell centre and the solar declination of each Daymet day (r.sun day = Daymet yday,
  SDR-018 A). The day angle and declination (registry rows ``solar.day_angle`` and
  ``solar.declination``, SDR-020 A) have no ``eemt_core`` implementation (the registry
  lists them as computed by r.sun only); they are implemented here, with ``@equation``
  and the Lean reference vectors as their test, until they move to ``eemt_core._solar``.
"""

from __future__ import annotations

import math
import os
from pathlib import Path
from typing import Any

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._registry import equation
from eemt_core.aggregate import monthly_mean
from eemt_core.calendar import daymet_calendar
from eemt_core.equations import day_length
from eemt_workflow import daymet as D
from eemt_workflow import raster

__all__ = [
    "block_average",
    "day_angle",
    "daylight_hours",
    "declination",
    "dem_1km",
    "monthly_daylight_hours",
    "pixel_latitude",
    "reference_elevation",
]


# ------------------------------------------------------------------ solar geometry


@equation("solar.day_angle")
def day_angle(j: ArrayLike) -> Any:
    """Day angle ``j' = 2 pi j / 365.25`` [rad] of day number ``j`` (1..366).

    Source: Hofierka and Suri 2002, p. 4, Eq. (3) (registry row solar.day_angle,
    primary-read). Lean: ``EEMT.Solar.dayAngle``.
    """
    return 2.0 * math.pi * np.asarray(j, dtype=np.float64)[()] / 365.25


@equation("solar.declination")
def declination(day_angle_rad: ArrayLike) -> Any:
    """Solar declination (astronomical sign, positive in June) [rad]:
    ``delta = asin(0.3978 sin(j' - 1.4 + 0.0355 sin(j' - 0.0489)))``.

    The r.sun/ESRA form (SDR-020 A); GRASS uses ``-delta`` internally.

    Source: Hofierka and Suri 2002, p. 5, Eq. (15) (registry row solar.declination,
    primary-read; attributed there to Gruter 1984). Lean: ``EEMT.Solar.declination``.
    """
    jp = np.asarray(day_angle_rad, dtype=np.float64)
    return np.arcsin(0.3978 * np.sin(jp - 1.4 + 0.0355 * np.sin(jp - 0.0489)))[()]


def pixel_latitude(grid: raster.Grid) -> NDArray[np.float64]:
    """Geodetic latitude [degrees] of every cell centre of a projected grid."""
    from osgeo import osr

    raster.require_gdal()
    src = osr.SpatialReference(wkt=grid.crs_wkt)
    if src.IsGeographic():
        _, y = grid.centres()
        return np.repeat(y[:, None], grid.cols, axis=1)
    dst = src.CloneGeogCS()
    for s in (src, dst):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    ct = osr.CoordinateTransformation(src, dst)
    x, y = grid.centres()
    xx, yy = np.meshgrid(x, y)
    pts = np.asarray(
        ct.TransformPoints(np.column_stack([xx.ravel(), yy.ravel()]).tolist())
    )
    return pts[:, 1].reshape(grid.shape)


def daylight_hours(lat_deg: ArrayLike, yday: int) -> NDArray[np.float64]:
    """Astronomical day length [h] on Daymet day ``yday`` (1..365) at ``lat_deg``:
    ``eemt_core`` ``day_length`` with the declination of r.sun day ``yday``
    (SDR-028 A, SDR-018 A)."""
    if not 1 <= int(yday) <= 365:
        raise ValueError("yday must be in 1..365 (Daymet calendar)")
    lat = np.radians(np.asarray(lat_deg, dtype=np.float64))
    return np.asarray(day_length(lat, declination(day_angle(int(yday)))))


def monthly_daylight_hours(
    lat_deg: ArrayLike, year: int, month: int, *, max_bytes: int = 256 * 2**20
) -> NDArray[np.float64]:
    """``H_m``: the mean astronomical day length [h per day] over the days of
    ``month`` of ``year`` on the Daymet calendar (SDR-028 A: the monthly mean of
    ``N^c(phi, delta_j)``; ``eemt_core.aggregate.monthly_mean``).

    Computed in row blocks of at most ``max_bytes`` for the 365-day series."""
    lat = np.asarray(lat_deg, dtype=np.float64)
    cal = int(daymet_calendar(int(year)))
    decl = declination(day_angle(np.arange(1, 366, dtype=np.float64)))
    flat = lat.reshape(-1)
    out = np.empty_like(flat)
    step = max(1, int(max_bytes // (365 * 8)))
    for i in range(0, flat.size, step):
        blk = np.radians(flat[i : i + step])
        daily = day_length(blk[None, :], decl[:, None])
        out[i : i + step] = monthly_mean(cal, daily, int(month))
    return out.reshape(lat.shape)


# --------------------------------------------------------------- reference elevation


def _to_lcc(grid: raster.Grid, rows: slice) -> tuple[NDArray[np.float64], Any]:
    from osgeo import osr

    src = osr.SpatialReference(wkt=grid.crs_wkt)
    dst = osr.SpatialReference(wkt=D.lcc_wkt())
    for s in (src, dst):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    ct = osr.CoordinateTransformation(src, dst)
    x, y = grid.centres()
    xx, yy = np.meshgrid(x, y[rows])
    pts = np.asarray(
        ct.TransformPoints(np.column_stack([xx.ravel(), yy.ravel()]).tolist())
    )
    return pts[:, 0], pts[:, 1]


def block_average(
    dem: NDArray[np.float64],
    grid: raster.Grid,
    window: D.Window,
    *,
    block_rows: int = 512,
) -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """The DEM averaged over each Daymet cell footprint of ``window``: the mean of the
    finite DEM cells whose centre, transformed to the Daymet LCC, lies in the 1 km cell
    (nearest Daymet centre, ``eemt_workflow.daymet.grid_index``). A cell the DEM covers
    only in part averages the covered part; a cell with no DEM centre is NaN.

    Returns ``(values (ny, nx), x, y)`` with the Daymet cell centres."""
    raster.require_gdal()
    z = np.asarray(dem, dtype=np.float64)
    if z.shape != grid.shape:
        raise ValueError(f"dem shape {z.shape} != grid shape {grid.shape}")
    ny = window.row_max - window.row_min + 1
    nx = window.col_max - window.col_min + 1
    total = np.zeros(ny * nx)
    count = np.zeros(ny * nx)
    for r0 in range(0, grid.rows, block_rows):
        rows = slice(r0, min(r0 + block_rows, grid.rows))
        lx, ly = _to_lcc(grid, rows)
        col, row = D.grid_index(lx, ly, strict=False)
        v = z[rows].ravel()
        i = np.asarray(col) - window.col_min
        j = np.asarray(row) - window.row_min
        keep = np.isfinite(v) & (i >= 0) & (i < nx) & (j >= 0) & (j < ny)
        flat = j[keep] * nx + i[keep]
        total += np.bincount(flat, weights=v[keep], minlength=ny * nx)
        count += np.bincount(flat, minlength=ny * nx)
    with np.errstate(invalid="ignore", divide="ignore"):
        mean = np.where(count > 0, total / count, np.nan)
    x, y = D.cell_centres(window)
    return mean.reshape(ny, nx), x, y


def dem_1km(
    dem: str | os.PathLike[str],
    like: str | os.PathLike[str],
    out: str | os.PathLike[str],
) -> Path:
    """Write the 1 km reference DEM: ``dem`` block-averaged onto the Daymet subset grid
    of the NetCDF file ``like`` (any ``{var}_{year}.nc`` or ``elevation.nc``), as a
    GeoTIFF in the Daymet LCC."""
    import netCDF4

    z, g = raster.read(dem)
    with netCDF4.Dataset(like) as nc:
        x = np.asarray(nc.variables["x"][:], dtype=np.float64)
        y = np.asarray(nc.variables["y"][:], dtype=np.float64)
    y = np.sort(y)[::-1]
    dst = D.native_grid(x, y)
    vals, _, _ = block_average(z, g, _window_of(x, y))
    return raster.write(out, vals, dst)


def _window_of(x: NDArray[np.float64], y: NDArray[np.float64]) -> D.Window:
    """The window of contiguous Daymet cell centres ``x`` and ``y`` (north first)."""
    D.native_grid(x, y)
    return D.Window(
        int(round((D.Y0_M - y[0]) / D.STEP_M)),
        int(round((D.Y0_M - y[-1]) / D.STEP_M)),
        int(round((x[0] - D.X0_M) / D.STEP_M)),
        int(round((x[-1] - D.X0_M) / D.STEP_M)),
    )


def reference_elevation(
    daymet_dir: str | os.PathLike[str],
    grid: raster.Grid,
    *,
    source: str = "daymet",
    dem: NDArray[np.float64] | None = None,
) -> NDArray[np.float64]:
    """``z_ref`` on the DEM grid [m] (see the module docstring).

    Args:
        daymet_dir: directory with ``elevation.nc`` (``source="daymet"``) or any
            ``{var}_{year}.nc`` defining the Daymet window (``"dem-block-mean"``).
        grid: the DEM grid.
        source: ``"daymet"`` (SDR-046 A, default) or ``"dem-block-mean"`` (explicit
            fallback; needs ``dem``).
        dem: the DEM values on ``grid`` (``dem-block-mean`` only).
    """
    if source == "daymet":
        e, x, y = D.read_elevation(daymet_dir)
        return D.to_grid(e, x, y, grid)
    if source == "dem-block-mean":
        if dem is None:
            raise ValueError("source='dem-block-mean' needs the DEM values")
        files = sorted(Path(daymet_dir).glob("*_[0-9][0-9][0-9][0-9].nc"))
        if not files:
            raise FileNotFoundError(f"no Daymet {{var}}_{{year}}.nc in {daymet_dir}")
        d = D.read(files[0])
        z1, x, y = block_average(dem, grid, _window_of(d.x, d.y))
        return D.to_grid(z1, x, y, grid)
    raise ValueError(f"unknown reference elevation source {source!r}")
