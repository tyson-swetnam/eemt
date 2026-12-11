# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: Daymet grid indexing, download, NetCDF files and resampling.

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

Files (the layout the drivers read, CONTRACT-W2): ``{var}_{year}.nc`` holds one Daymet
variable for one year, Daymet V4 R1 style: dimensions ``(time, y, x)``, 365 time steps
(in a leap year 31 December is dropped), float32 values with ``_FillValue = -9999``,
coordinate variables ``x``/``y`` in LCC metres (cell centres; ``y`` north to south),
``time`` in days since 1950-01-01 (noon), ``yearday`` 1..365 and the
``lambert_conformal_conic`` grid mapping. ``elevation.nc`` in the same directory holds
the elevation Daymet assigns to each cell (the reference elevation of the lapse-rate
adjustment, SDR-046 A), when the source reports it (the single-pixel service does).

Download (:func:`fetch`): the ``single-pixel`` backend queries the public Daymet
single-pixel service cell by cell (no credentials: its session never reads a netrc
file, :func:`_session`; at most 121 cells) and checks each
response's LCC coordinates against the requested cell; the ``earthdata`` backend reads
an OPeNDAP subset of the NASA Earthdata Cloud granule with a bearer token
(``EARTHDATA_TOKEN``) or, without one, whatever netrc entry the ``requests`` library
finds (this module never opens a netrc file itself). Both write the layout above and
verify the returned x/y coordinates against the requested window (SDR-064 A).

Monthly values (:func:`monthly`) are aggregated on the native LCC grid with
``eemt_core.aggregate`` on the Daymet calendar (SDR-018 A, SDR-041 A): precipitation is
the sum of the daily values (mm per month), temperatures and vapour pressure are means.
:func:`to_grid` resamples a native-grid field onto a DEM grid (bilinear, Daymet fill
value as source nodata).
"""

from __future__ import annotations

import csv
import io
import math
import os
import time as _time
from collections.abc import Sequence
from datetime import date
from pathlib import Path
from typing import Any, NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import reject_multi_output
from eemt_core._registry import equation
from eemt_core.aggregate import monthly_mean, monthly_sum
from eemt_core.calendar import daymet_calendar
from eemt_workflow import layout

__all__ = [
    "AGGREGATION",
    "ELEVATION_BACKENDS",
    "FILL_VALUE",
    "LCC",
    "LCC_PROJ4",
    "MAX_SINGLE_PIXEL_CELLS",
    "NCOLS",
    "NROWS",
    "STEP_M",
    "X0_M",
    "Y0_M",
    "GridIndex",
    "VARIABLES",
    "DaymetData",
    "Window",
    "bbox_window",
    "cell_centres",
    "download",
    "download_main",
    "elevation_problem",
    "fetch",
    "fetch_plan",
    "grid_index",
    "lcc_forward",
    "lcc_inverse",
    "lcc_wkt",
    "monthly",
    "native_grid",
    "read",
    "read_elevation",
    "to_grid",
    "window_for_bbox_lcc",
    "window_cells",
    "window_for_grid",
    "write_elevation",
    "write_netcdf",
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


def _lcc_transform(a: ArrayLike, b: ArrayLike, *, inverse: bool) -> tuple[Any, Any]:
    """Transform coordinate pairs between WGS84 longitude/latitude (degrees) and the
    Daymet LCC (:data:`LCC_PROJ4`, metres) with PROJ through the GDAL bindings
    (``osgeo.osr``); no projection formula is written in this module. ``inverse``:
    LCC to longitude/latitude."""
    from osgeo import osr

    osr.UseExceptions()
    lcc = osr.SpatialReference()
    lcc.SetFromUserInput(LCC_PROJ4)
    geo = lcc.CloneGeogCS()
    for sr in (lcc, geo):
        sr.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    ct = (
        osr.CoordinateTransformation(lcc, geo)
        if inverse
        else (osr.CoordinateTransformation(geo, lcc))
    )
    aa, bb = np.broadcast_arrays(
        np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
    )
    if aa.size == 0:
        return aa.copy(), bb.copy()
    pts = np.column_stack([aa.ravel(), bb.ravel()])
    res = np.asarray(ct.TransformPoints(pts), dtype=np.float64).reshape(-1, 3)
    u = res[:, 0].reshape(aa.shape)
    v = res[:, 1].reshape(aa.shape)
    return (u[()] if u.ndim == 0 else u), (v[()] if v.ndim == 0 else v)


def lcc_forward(lon_deg: ArrayLike, lat_deg: ArrayLike) -> tuple[Any, Any]:
    """Project longitude/latitude (degrees, WGS84) to Daymet LCC ``(x, y)`` metres, by
    PROJ through the GDAL bindings (``osgeo.osr``), like :func:`lcc_inverse`.

    Until wave 3 this was a hand-written ellipsoidal LCC (Snyder 1987, Eqs. 15-1 to
    15-11, recalled), which agreed with PROJ to a few centimetres; PROJ is now the
    only projection code (round trip with :func:`lcc_inverse` tested).
    """
    return _lcc_transform(lon_deg, lat_deg, inverse=False)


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
    reject_multi_output(x, y)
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


# ----------------------------------------------------------------- inverse projection


def lcc_inverse(x: ArrayLike, y: ArrayLike) -> tuple[Any, Any]:
    """Inverse of :func:`lcc_forward`: Daymet LCC ``(x, y)`` metres to longitude and
    latitude (degrees, WGS84), by PROJ through the GDAL bindings (no projection
    formula is written here). Round trip with :func:`lcc_forward` to better than 1 mm
    over the Daymet domain (tested).
    """
    return _lcc_transform(x, y, inverse=True)


# ------------------------------------------------------------------- files and grids

#: Variables the EEMT drivers use, with their units in Daymet V4 R1.
VARIABLES = {"tmin": "degrees C", "tmax": "degrees C", "prcp": "mm/day", "vp": "Pa"}
#: Monthly aggregation per variable (SDR-041 A): totals for precipitation, means for
#: state variables.
AGGREGATION = {"prcp": "sum", "tmin": "mean", "tmax": "mean", "vp": "mean"}
#: Daymet fill value.
FILL_VALUE = -9999.0
#: The Daymet LCC as a PROJ string.
LCC_PROJ4 = (
    "+proj=lcc +lat_1=25 +lat_2=60 +lat_0=42.5 +lon_0=-100 +x_0=0 +y_0=0 "
    "+datum=WGS84 +units=m +no_defs"
)
#: Most cells the single-pixel backend fetches in one call (11 x 11).
MAX_SINGLE_PIXEL_CELLS = 121

_SINGLE_PIXEL_URL = "https://daymet.ornl.gov/single-pixel/api/data"
_OPENDAP_URL = (
    "https://opendap.earthdata.nasa.gov/collections/C2532426483-ORNL_CLOUD/granules/"
    "Daymet_Daily_V4R1.daymet_v4_daily_na_{var}_{year}.nc"
)
# A generic client name only: no person, account, e-mail, URL or local path goes into
# outbound requests (INTERFACES.md safety rules; CONTRACT-W2 Data).
_USER_AGENT = "eemt-workflow/3.0.0"
_SP_COLUMNS = {
    "tmin": "tmin (deg c)",
    "tmax": "tmax (deg c)",
    "prcp": "prcp (mm/day)",
    "vp": "vp (Pa)",
}
_CITATION = (
    "Thornton, M.M., R. Shrestha, Y. Wei, P.E. Thornton, and S-C. Kao. "
    "2022. Daymet: Daily Surface Weather Data on a 1-km Grid for North America, "
    "Version 4 R1. ORNL DAAC, Oak Ridge, Tennessee, USA. "
    "https://doi.org/10.3334/ORNLDAAC/2129"
)


class DaymetData(NamedTuple):
    """One Daymet variable for one year on a block of the native grid."""

    var: str
    year: int
    #: ``(days, ny, nx)`` float64, NaN where Daymet has its fill value.
    values: NDArray[np.float64]
    #: Cell-centre x (west to east) and y (north to south), LCC metres.
    x: NDArray[np.float64]
    y: NDArray[np.float64]
    #: Day of year of each time step (1..365).
    yday: NDArray[np.int64]


def lcc_wkt() -> str:
    """WKT of the Daymet LCC (needs the GDAL bindings)."""
    from eemt_workflow import raster

    return raster.crs_wkt(LCC_PROJ4)


def _check_axis(c: NDArray[np.float64], origin: float, sign: float, name: str) -> None:
    idx = (c - origin) / (sign * STEP_M)
    if c.size == 0 or not np.allclose(idx, np.round(idx), rtol=0.0, atol=1e-6):
        raise ValueError(f"{name} coordinates are not Daymet cell centres: {c[:3]}")
    if c.size > 1 and not np.allclose(np.diff(idx), 1.0, rtol=0.0, atol=1e-9):
        raise ValueError(f"{name} coordinates are not contiguous 1000 m steps")


def native_grid(x: ArrayLike, y: ArrayLike) -> Any:
    """The :class:`eemt_workflow.raster.Grid` of a block of Daymet cells, from its
    cell-centre coordinates (``x`` west to east, ``y`` north to south)."""
    from eemt_workflow import raster

    xa = np.asarray(x, dtype=np.float64)
    ya = np.asarray(y, dtype=np.float64)
    _check_axis(xa, X0_M, 1.0, "x")
    _check_axis(ya, Y0_M, -1.0, "y")
    half = STEP_M / 2.0
    gt = (float(xa[0]) - half, STEP_M, 0.0, float(ya[0]) + half, 0.0, -STEP_M)
    return raster.Grid(gt, (ya.size, xa.size), lcc_wkt())


def window_for_bbox_lcc(bbox_lcc: tuple[float, float, float, float]) -> Window:
    """Daymet cells whose 1 km footprint intersects an LCC box ``(xmin, ymin, xmax,
    ymax)`` (metres). The box is axis-aligned in LCC, so its corners bound it exactly;
    add any resampling buffer to the box before calling (see :func:`window_for_grid`).
    """
    xmin, ymin, xmax, ymax = (float(v) for v in bbox_lcc)
    if not all(math.isfinite(v) for v in (xmin, ymin, xmax, ymax)):
        raise ValueError("bbox_lcc must be finite")
    if not (xmin < xmax and ymin < ymax):
        raise ValueError(f"need xmin < xmax and ymin < ymax, got {bbox_lcc}")
    half = STEP_M / 2.0
    # cell c covers [X0 + 1000 c - 500, X0 + 1000 c + 500]; keep the cells that overlap
    # the box with positive length (a footprint that only touches an edge is not needed)
    c0 = math.floor((xmin - half - X0_M) / STEP_M) + 1
    c1 = math.ceil((xmax + half - X0_M) / STEP_M) - 1
    r0 = math.floor((Y0_M - half - ymax) / STEP_M) + 1
    r1 = math.ceil((Y0_M + half - ymin) / STEP_M) - 1
    win = Window(max(r0, 0), min(r1, NROWS - 1), max(c0, 0), min(c1, NCOLS - 1))
    if win.row_min > win.row_max or win.col_min > win.col_max:
        raise ValueError(f"box {bbox_lcc} does not intersect the Daymet grid")
    return win


def window_for_grid(grid: Any, buffer: int = 2, *, densify: int = 32) -> Window:
    """Daymet cells needed to resample onto a raster grid: the hull of the grid's
    boundary transformed to LCC (``densify`` points per edge, so curved edges are
    covered; SDR-064 A), plus ``buffer`` cells on every side (bilinear resampling needs
    the centres just outside; the default 2 matches the S1 fixture)."""
    from osgeo import osr

    from eemt_workflow import raster

    raster.require_gdal()
    xmin, ymin, xmax, ymax = grid.bounds()
    t = np.linspace(0.0, 1.0, densify + 1)
    xs = np.concatenate(
        [
            xmin + (xmax - xmin) * t,
            xmin + (xmax - xmin) * t,
            np.full_like(t, xmin),
            np.full_like(t, xmax),
        ]
    )
    ys = np.concatenate(
        [
            np.full_like(t, ymin),
            np.full_like(t, ymax),
            ymin + (ymax - ymin) * t,
            ymin + (ymax - ymin) * t,
        ]
    )
    src = osr.SpatialReference(wkt=grid.crs_wkt)
    dst = osr.SpatialReference(wkt=lcc_wkt())
    for s in (src, dst):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    ct = osr.CoordinateTransformation(src, dst)
    pts = np.asarray(ct.TransformPoints(np.column_stack([xs, ys]).tolist()))
    lx, ly = pts[:, 0], pts[:, 1]
    win = window_for_bbox_lcc((lx.min(), ly.min(), lx.max(), ly.max()))
    return Window(
        max(win.row_min - buffer, 0),
        min(win.row_max + buffer, NROWS - 1),
        max(win.col_min - buffer, 0),
        min(win.col_max + buffer, NCOLS - 1),
    )


def _time_values(year: int, n: int) -> tuple[NDArray[np.float64], NDArray[np.int64]]:
    base = date(1950, 1, 1).toordinal()
    first = date(int(year), 1, 1).toordinal()
    yday = np.arange(1, n + 1, dtype=np.int64)
    return (first - base + (yday - 1)).astype(np.float64) + 0.5, yday


def _grid_mapping(nc: Any) -> None:
    gm = nc.createVariable("lambert_conformal_conic", "i2")
    gm.grid_mapping_name = "lambert_conformal_conic"
    gm.longitude_of_central_meridian = LCC["lon_0"]
    gm.latitude_of_projection_origin = LCC["lat_0"]
    gm.false_easting = 0.0
    gm.false_northing = 0.0
    gm.standard_parallel = np.array([LCC["lat_1"], LCC["lat_2"]])
    gm.semi_major_axis = LCC["a"]
    gm.inverse_flattening = LCC["inv_f"]


def _xy(nc: Any, x: NDArray[np.float64], y: NDArray[np.float64]) -> None:
    nc.createDimension("x", x.size)
    nc.createDimension("y", y.size)
    vx = nc.createVariable("x", "f8", ("x",))
    vx.units = "m"
    vx.standard_name = "projection_x_coordinate"
    vx.long_name = "x coordinate of projection"
    vx[:] = x
    vy = nc.createVariable("y", "f8", ("y",))
    vy.units = "m"
    vy.standard_name = "projection_y_coordinate"
    vy.long_name = "y coordinate of projection"
    vy[:] = y
    _grid_mapping(nc)


def write_netcdf(
    path: str | os.PathLike[str],
    var: str,
    year: int,
    x: ArrayLike,
    y: ArrayLike,
    values: ArrayLike,
    *,
    source: str,
) -> Path:
    """Write one variable-year in the Daymet V4 R1 layout described in the module
    docstring. ``values`` is ``(365, ny, nx)``; NaN is written as the fill value."""
    import netCDF4

    if var not in VARIABLES:
        raise ValueError(f"unknown Daymet variable {var!r}")
    xa = np.asarray(x, dtype=np.float64)
    ya = np.asarray(y, dtype=np.float64)
    v = np.asarray(values, dtype=np.float64)
    if v.shape != (365, ya.size, xa.size):
        raise ValueError(f"values shape {v.shape} != (365, {ya.size}, {xa.size})")
    native_grid(xa, ya)  # validates the coordinates
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    with netCDF4.Dataset(tmp, "w", format="NETCDF4") as nc:
        nc.Conventions = "CF-1.6"
        nc.source = source
        nc.citation = _CITATION
        nc.start_year = int(year)
        _xy(nc, xa, ya)
        nc.createDimension("time", 365)
        tv, yd = _time_values(year, 365)
        vt = nc.createVariable("time", "f8", ("time",))
        vt.units = "days since 1950-01-01 00:00:00"
        vt.calendar = "standard"
        vt.standard_name = "time"
        vt[:] = tv
        vyd = nc.createVariable("yearday", "i2", ("time",))
        vyd.long_name = "day of year (DOY) starting with day 1 on January 1st"
        vyd[:] = yd
        vv = nc.createVariable(
            var,
            "f4",
            ("time", "y", "x"),
            zlib=True,
            complevel=6,
            fill_value=np.float32(FILL_VALUE),
        )
        vv.units = VARIABLES[var]
        vv.missing_value = np.float32(FILL_VALUE)
        vv.grid_mapping = "lambert_conformal_conic"
        vv[:] = np.where(np.isfinite(v), v, FILL_VALUE).astype(np.float32)
    os.replace(tmp, path)
    return path


def write_elevation(
    path: str | os.PathLike[str],
    x: ArrayLike,
    y: ArrayLike,
    elev_m: ArrayLike,
    *,
    source: str,
) -> Path:
    """Write the Daymet cell elevations (``(ny, nx)``, metres) as ``elevation.nc``."""
    import netCDF4

    xa = np.asarray(x, dtype=np.float64)
    ya = np.asarray(y, dtype=np.float64)
    e = np.asarray(elev_m, dtype=np.float64)
    if e.shape != (ya.size, xa.size):
        raise ValueError(f"elevation shape {e.shape} != ({ya.size}, {xa.size})")
    native_grid(xa, ya)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    with netCDF4.Dataset(tmp, "w", format="NETCDF4") as nc:
        nc.Conventions = "CF-1.6"
        nc.source = source
        nc.citation = _CITATION
        _xy(nc, xa, ya)
        ve = nc.createVariable(
            "elevation", "f4", ("y", "x"), fill_value=np.float32(FILL_VALUE)
        )
        ve.units = "m"
        ve.long_name = "elevation Daymet assigns to the 1 km cell"
        ve.grid_mapping = "lambert_conformal_conic"
        ve[:] = np.where(np.isfinite(e), e, FILL_VALUE).astype(np.float32)
    os.replace(tmp, path)
    return path


def _masked_float(a: Any) -> NDArray[np.float64]:
    out = np.ma.filled(np.ma.asarray(a).astype(np.float64), np.nan)
    out[out == FILL_VALUE] = np.nan
    return np.asarray(out)


def read(path: str | os.PathLike[str], var: str | None = None) -> DaymetData:
    """Read a ``{var}_{year}.nc`` file (or an OPeNDAP subset with the same variables).

    Checks that ``x``/``y`` are contiguous Daymet cell centres and that there are 365
    time steps; ``y`` is returned north to south (flipped if stored south to north,
    with the values). Fill values become NaN.
    """
    import netCDF4

    path = Path(path)
    with netCDF4.Dataset(path) as nc:
        if var is None:
            names = [n for n in VARIABLES if n in nc.variables]
            if len(names) != 1:
                raise ValueError(f"{path}: expected one Daymet variable, found {names}")
            var = names[0]
        v = nc.variables[var]
        v.set_auto_maskandscale(True)
        values = _masked_float(v[:])
        x = np.asarray(nc.variables["x"][:], dtype=np.float64)
        y = np.asarray(nc.variables["y"][:], dtype=np.float64)
        if "yearday" in nc.variables:
            yday = np.asarray(nc.variables["yearday"][:], dtype=np.int64)
        else:
            yday = np.arange(1, values.shape[0] + 1, dtype=np.int64)
        year = int(getattr(nc, "start_year", 0)) or _year_from_time(nc)
    if values.shape != (365, y.size, x.size):
        raise ValueError(f"{path}: {var} has shape {values.shape}, need 365 days")
    if not np.array_equal(yday, np.arange(1, 366)):
        raise ValueError(f"{path}: yearday is not 1..365")
    if y.size > 1 and y[1] > y[0]:
        y = y[::-1]
        values = values[:, ::-1, :]
    native_grid(x, y)
    return DaymetData(var, year, values, x, y, yday)


def _year_from_time(nc: Any) -> int:
    import netCDF4

    t = nc.variables["time"]
    d = netCDF4.num2date(t[0], t.units, getattr(t, "calendar", "standard"))
    return int(d.year)


def read_elevation(
    daymet_dir: str | os.PathLike[str],
) -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """``(elevation, x, y)`` from ``<daymet_dir>/elevation.nc`` (y north to south)."""
    import netCDF4

    path = Path(daymet_dir) / layout.DAYMET_ELEVATION_NAME
    if not path.exists():
        raise FileNotFoundError(
            f"{path} not found: the reference elevation of the lapse adjustment is the "
            "Daymet cell elevation (SDR-046 A). Only the single-pixel backend writes "
            f"elevation.nc (windows of at most {MAX_SINGLE_PIXEL_CELLS} cells; the "
            "Earthdata files carry none): stage an elevation.nc covering the DEM, or "
            "run the year scripts with --zref-source dem-block-mean (SDR-046 option B, "
            "an explicit fallback; F-C-545)"
        )
    with netCDF4.Dataset(path) as nc:
        e = _masked_float(nc.variables["elevation"][:])
        x = np.asarray(nc.variables["x"][:], dtype=np.float64)
        y = np.asarray(nc.variables["y"][:], dtype=np.float64)
    if y.size > 1 and y[1] > y[0]:
        y, e = y[::-1], e[::-1, :]
    native_grid(x, y)
    return e, x, y


# -------------------------------------------------------------- monthly and resampling


def monthly(data: DaymetData, month: int) -> NDArray[np.float64]:
    """Monthly value of one variable on its native grid, on the Daymet calendar of the
    year (SDR-018 A): the sum of the daily values for ``prcp`` (mm per month), the mean
    for ``tmin``, ``tmax`` and ``vp`` (SDR-041 A; NaN if any day is missing)."""
    cal = int(daymet_calendar(data.year))
    how = AGGREGATION[data.var]
    fn = monthly_sum if how == "sum" else monthly_mean
    return np.asarray(fn(cal, data.values, int(month)), dtype=np.float64)


def to_grid(
    field: ArrayLike, x: ArrayLike, y: ArrayLike, dst: Any
) -> NDArray[np.float64]:
    """Bilinear resampling of a native-grid field (``(ny, nx)``, cell centres ``x``,
    ``y``) onto the raster grid ``dst`` (e.g. the DEM grid), with the Daymet fill
    value and NaN as source nodata."""
    from eemt_workflow import raster

    return raster.warp(
        field, native_grid(x, y), dst, resampling="bilinear", src_nodata=FILL_VALUE
    )


# ---------------------------------------------------------------------------- fetch


class _CellRecord(NamedTuple):
    elevation_m: float
    values: dict[str, NDArray[np.float64]]


def _session(session: Any, *, public: bool = False) -> Any:
    """``session``, or a new ``requests.Session`` with the module's User-Agent.

    ``public=True`` (the single-pixel service, which needs no credentials): the new
    session does not trust the environment, so ``requests`` never looks up a netrc
    entry. With ``trust_env`` left on, a netrc ``default`` entry (or one for
    ``daymet.ornl.gov``) is sent as HTTP Basic credentials with every request and
    every redirect. The proxy settings and CA bundle the environment would have
    given are applied explicitly instead. The Earthdata backend keeps the default
    (``public=False``): it authenticates with ``EARTHDATA_TOKEN`` or the netrc entry
    ``requests`` finds. A caller's ``session`` is used as given.
    """
    if session is not None:
        return session
    import requests

    s = requests.Session()
    s.headers["User-Agent"] = _USER_AGENT
    if public:
        s.trust_env = False
        s.proxies.update(requests.utils.get_environ_proxies(_SINGLE_PIXEL_URL))
        bundle = os.environ.get("REQUESTS_CA_BUNDLE") or os.environ.get(
            "CURL_CA_BUNDLE"
        )
        if bundle:
            s.verify = bundle
    return s


def _get(
    session: Any,
    url: str,
    *,
    params: Any = None,
    headers: Any = None,
    timeout: float,
    retries: int,
) -> Any:
    last: Exception | None = None
    for attempt in range(retries):
        try:
            r = session.get(url, params=params, headers=headers, timeout=timeout)
            if r.status_code == 200:
                return r
            last = RuntimeError(f"HTTP {r.status_code} from {url}")
            if r.status_code in (401, 403, 404):
                break
        except Exception as exc:  # noqa: BLE001 - network errors are retried
            last = exc
        _time.sleep(min(2.0**attempt, 10.0))
    raise RuntimeError(f"Daymet request failed after {retries} attempt(s): {last}")


def parse_single_pixel(text: str, col: int, row: int) -> _CellRecord:
    """Parse one single-pixel CSV response for cell ``(col, row)``; raise if the
    service answered for another cell or the data are not 365 days."""
    lines = text.splitlines()
    try:
        start = next(i for i, ln in enumerate(lines) if ln.startswith("year,yday"))
    except StopIteration:
        raise ValueError(
            "single-pixel response has no 'year,yday' data header"
        ) from None
    header = lines[:start]
    xy = next((ln for ln in header if ln.startswith("X & Y on Lambert")), None)
    elev = next((ln for ln in header if ln.startswith("Elevation:")), None)
    if xy is None or elev is None:
        raise ValueError("single-pixel response lacks the LCC X & Y or Elevation line")
    sx, sy = (float(v) for v in xy.split(":", 1)[1].split())
    got = grid_index(sx, sy)
    if (int(got.col), int(got.row)) != (col, row):
        raise ValueError(
            f"service returned cell ({got.col}, {got.row}) for ({col}, {row})"
        )
    elevation = float(elev.split(":", 1)[1].split()[0])
    reader = csv.DictReader(io.StringIO("\n".join(lines[start:])))
    rows = [r for r in reader if r.get("year")]
    if len(rows) != 365:
        raise ValueError(f"single-pixel response has {len(rows)} data rows, not 365")
    if [int(r["yday"]) for r in rows] != list(range(1, 366)):
        raise ValueError("single-pixel yday column is not 1..365")
    values = {}
    for var, column in _SP_COLUMNS.items():
        if column in rows[0]:
            values[var] = np.array([float(r[column]) for r in rows], dtype=np.float64)
    return _CellRecord(elevation, values)


def _single_pixel(
    var: str,
    year: int,
    win: Window,
    out_path: Path,
    *,
    session: Any,
    cache_dir: Path,
    timeout: float,
    retries: int,
) -> Path:
    ncell = window_cells(win)
    if ncell > MAX_SINGLE_PIXEL_CELLS:
        raise ValueError(
            f"{ncell} cells exceed the single-pixel limit of {MAX_SINGLE_PIXEL_CELLS}; "
            "use backend='earthdata'"
        )
    x, y = cell_centres(win)
    cache_dir.mkdir(parents=True, exist_ok=True)
    data = np.empty((365, y.size, x.size))
    elev = np.empty((y.size, x.size))
    s = None
    for j, row in enumerate(range(win.row_min, win.row_max + 1)):
        for i, col in enumerate(range(win.col_min, win.col_max + 1)):
            cached = cache_dir / f"daymet_{year}_c{col}_r{row}.csv"
            if cached.exists():
                text = cached.read_text()
            else:
                s = s or _session(session, public=True)
                lon, lat = lcc_inverse(x[i], y[j])
                params = {
                    "lat": f"{lat:.6f}",
                    "lon": f"{lon:.6f}",
                    "vars": "tmax,tmin,prcp,vp",
                    "years": str(int(year)),
                }
                text = _get(
                    s,
                    _SINGLE_PIXEL_URL,
                    params=params,
                    timeout=timeout,
                    retries=retries,
                ).text
            rec = parse_single_pixel(text, col, row)
            if not cached.exists():
                tmp = cached.with_name(f".{cached.name}.tmp")
                tmp.write_text(text)
                os.replace(tmp, cached)
            data[:, j, i] = rec.values[var]
            elev[j, i] = rec.elevation_m
    src = f"Daymet V4 R1 single-pixel service ({_SINGLE_PIXEL_URL})"
    write_netcdf(out_path, var, year, x, y, data, source=src)
    write_elevation(
        out_path.parent / layout.DAYMET_ELEVATION_NAME, x, y, elev, source=src
    )
    return out_path


def _earthdata(
    var: str,
    year: int,
    win: Window,
    out_path: Path,
    *,
    session: Any,
    timeout: float,
    retries: int,
) -> Path:
    import tempfile

    r = f"{win.row_min}:1:{win.row_max}"
    c = f"{win.col_min}:1:{win.col_max}"
    url = _OPENDAP_URL.format(var=var, year=int(year)) + ".nc4"
    query = f"{var}[0:1:364][{r}][{c}],y[{r}],x[{c}],time[0:1:364]"
    headers = {}
    token = os.environ.get("EARTHDATA_TOKEN")
    if token:
        headers["Authorization"] = f"Bearer {token}"
    s = _session(session)
    resp = _get(s, f"{url}?{query}", headers=headers, timeout=timeout, retries=retries)
    with tempfile.TemporaryDirectory(dir=out_path.parent) as td:
        raw = Path(td) / "subset.nc"
        raw.write_bytes(resp.content)
        got = read(raw, var)
    want_x, want_y = cell_centres(win)
    if not (np.array_equal(got.x, want_x) and np.array_equal(got.y, want_y)):
        raise ValueError("OPeNDAP subset coordinates differ from the requested window")
    base = _OPENDAP_URL.split("/granules")[0]
    src = f"Daymet V4 R1 via NASA Earthdata OPeNDAP ({base})"
    return write_netcdf(out_path, var, year, got.x, got.y, got.values, source=src)


def _buffered(win: Window, n: int) -> Window:
    """``win`` grown by ``n`` cells on each side, clipped to the Daymet grid."""
    return Window(
        max(win.row_min - n, 0),
        min(win.row_max + n, NROWS - 1),
        max(win.col_min - n, 0),
        min(win.col_max + n, NCOLS - 1),
    )


#: Backends whose downloads include the Daymet cell elevations (``elevation.nc``,
#: the reference elevation of SDR-046 A). The Earthdata OPeNDAP granules carry none.
ELEVATION_BACKENDS = frozenset({"single-pixel"})


def fetch_plan(
    bbox_lcc: tuple[float, float, float, float],
    *,
    backend: str = "auto",
    buffer_cells: int = 2,
) -> tuple[Window, str]:
    """The window and the backend :func:`fetch` uses for ``bbox_lcc``: the cells whose
    footprint intersects the box plus ``buffer_cells`` on each side, and
    ``single-pixel`` (at most :data:`MAX_SINGLE_PIXEL_CELLS` cells) or ``earthdata``
    when ``backend`` is ``auto``. Needs no network."""
    if int(buffer_cells) < 0:
        raise ValueError("buffer_cells must be >= 0")
    if backend not in ("auto", "single-pixel", "earthdata"):
        raise ValueError(f"unknown backend {backend!r}")
    win = _buffered(window_for_bbox_lcc(bbox_lcc), int(buffer_cells))
    if backend == "auto":
        backend = (
            "single-pixel"
            if window_cells(win) <= MAX_SINGLE_PIXEL_CELLS
            else "earthdata"
        )
    return win, backend


def window_cells(win: Window) -> int:
    """Number of Daymet cells in ``win``."""
    return (win.row_max - win.row_min + 1) * (win.col_max - win.col_min + 1)


def elevation_problem(
    bbox_lcc: tuple[float, float, float, float],
    *,
    backend: str = "auto",
    buffer_cells: int = 2,
) -> str | None:
    """Why :func:`fetch` would write no ``elevation.nc`` for ``bbox_lcc`` (``None``
    when it does). The EEMT driver needs it (SDR-046 A: the reference elevation is the
    elevation Daymet assigns to each 1 km cell); only the single-pixel service reports
    it, for at most :data:`MAX_SINGLE_PIXEL_CELLS` cells per window."""
    win, chosen = fetch_plan(bbox_lcc, backend=backend, buffer_cells=buffer_cells)
    if chosen in ELEVATION_BACKENDS:
        return None
    return (
        f"the Daymet window of this DEM has {window_cells(win)} cells (rows "
        f"{win.row_min}..{win.row_max}, cols {win.col_min}..{win.col_max}); more than "
        f"{MAX_SINGLE_PIXEL_CELLS} go to the NASA Earthdata backend, whose files carry "
        "no cell elevations, but the EEMT driver needs elevation.nc, the Daymet cell "
        "elevation used as the reference elevation of the lapse-rate adjustment "
        "(SDR-046 A). Stage {var}_{year}.nc and elevation.nc for this window and pass "
        "--daymet-dir"
    )


def fetch(
    var: str,
    year: int,
    bbox_lcc: tuple[float, float, float, float],
    out_path: str | os.PathLike[str],
    *,
    backend: str = "auto",
    buffer_cells: int = 2,
    session: Any = None,
    cache_dir: str | os.PathLike[str] | None = None,
    timeout: float = 60.0,
    retries: int = 3,
) -> Path:
    """Download one Daymet variable for one year over the cells covering ``bbox_lcc``
    plus a resampling buffer.

    Args:
        var: ``tmin``, ``tmax``, ``prcp`` or ``vp``.
        year: calendar year (Daymet: 365 days, 31 December dropped in leap years).
        bbox_lcc: ``(xmin, ymin, xmax, ymax)`` in Daymet LCC metres, e.g. the DEM's
            bounds; every cell whose footprint intersects it is fetched
            (:func:`window_for_bbox_lcc`), plus ``buffer_cells`` more on each side.
        buffer_cells: cells added on each side of that window (clipped to the Daymet
            grid). The default 2 is the buffer of :func:`window_for_grid`: the bilinear
            resampling to the DEM grid needs the cell centres beyond the DEM edge, and
            without them the edge of the DEM is NaN (:func:`to_grid`). Pass 0 when
            ``bbox_lcc`` already names the exact window (:func:`download`).
        out_path: the ``{var}_{year}.nc`` file to write (layout in the module
            docstring). The single-pixel backend also writes ``elevation.nc`` next to
            it; the earthdata backend cannot (:func:`elevation_problem` says so before
            anything is downloaded).
        backend: ``single-pixel`` (no credentials, at most 121 cells), ``earthdata``
            (``EARTHDATA_TOKEN`` bearer token, else the netrc entry ``requests`` finds),
            or ``auto``: single-pixel when the window has at most 121 cells, else
            earthdata.
        session: a ``requests.Session``-like object (tests inject a fake).
        cache_dir: single-pixel responses are kept here per year and cell (default
            ``<out_path parent>/.single-pixel``), so the other variables reuse them.

    Returns:
        ``out_path``.
    """
    if var not in VARIABLES:
        raise ValueError(f"unknown Daymet variable {var!r}")
    win, backend = fetch_plan(bbox_lcc, backend=backend, buffer_cells=buffer_cells)
    out = Path(out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    if backend == "single-pixel":
        cdir = (
            Path(cache_dir) if cache_dir is not None else out.parent / ".single-pixel"
        )
        return _single_pixel(
            var,
            year,
            win,
            out,
            session=session,
            cache_dir=cdir,
            timeout=timeout,
            retries=retries,
        )
    if backend == "earthdata":
        return _earthdata(
            var, year, win, out, session=session, timeout=timeout, retries=retries
        )
    raise ValueError(f"unknown backend {backend!r}")


# ------------------------------------------------------------------ download command


def _bbox_of(win: Window) -> tuple[float, float, float, float]:
    """An LCC box whose intersecting footprints are exactly the cells of ``win``."""
    x, y = cell_centres(win)
    inset = STEP_M / 2.0 - 1.0
    return (x[0] - inset, y[-1] - inset, x[-1] + inset, y[0] + inset)


def download(
    *,
    out_dir: str | os.PathLike[str],
    years: Sequence[int],
    variables: Sequence[str] = tuple(VARIABLES),
    window: Window,
    backend: str = "auto",
    session: Any = None,
    log: Any = print,
) -> list[str]:
    """Fetch every ``{var}_{year}.nc`` of ``window`` into ``out_dir``; return the
    failures (``"var year: reason"``).

    An existing file is kept only when it reads back as a complete Daymet file on
    exactly this window; a partial, corrupt or other-window file is fetched again
    (F-C-249). A failure is recorded and the remaining files are still fetched.
    """
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    want_x, want_y = cell_centres(window)
    failures: list[str] = []
    for year in years:
        for var in variables:
            path = out / layout.daymet_name(var, int(year))
            if path.exists():
                try:
                    d = read(path, var)
                    if np.array_equal(d.x, want_x) and np.array_equal(d.y, want_y):
                        log(f"  {path.name}: present")
                        continue
                    log(f"  {path.name}: other window, fetching again")
                except Exception as exc:  # noqa: BLE001 - any unreadable file
                    log(f"  {path.name}: unreadable ({exc}), fetching again")
            try:
                fetch(
                    var,
                    int(year),
                    _bbox_of(window),
                    path,
                    backend=backend,
                    buffer_cells=0,
                    session=session,
                )
                log(f"  {path.name}: fetched")
            except Exception as exc:  # noqa: BLE001 - reported, then continue
                path.unlink(missing_ok=True)
                failures.append(f"{var} {year}: {exc}")
                log(f"  {path.name}: FAILED ({exc})")
    return failures


def download_main(
    argv: Sequence[str] | None = None,
    *,
    prog: str,
    default_bbox: tuple[float, float, float, float] | None = None,
    session: Any = None,
) -> int:
    """Command line of the Daymet download scripts; exit 1 if any file failed."""
    import argparse

    ap = argparse.ArgumentParser(
        prog=prog,
        description="Download Daymet V4 R1 daily tmin, tmax, prcp, vp as "
        "{var}_{year}.nc (+ elevation.nc with the single-pixel backend).",
    )
    where = ap.add_mutually_exclusive_group(required=default_bbox is None)
    where.add_argument(
        "--dem",
        type=Path,
        help="cover this DEM (its boundary in LCC plus --buffer cells)",
    )
    where.add_argument(
        "--bbox",
        type=float,
        nargs=4,
        metavar=("WEST", "SOUTH", "EAST", "NORTH"),
        help="longitude/latitude box (degrees)",
    )
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--start-year", type=int)
    ap.add_argument("--end-year", type=int)
    ap.add_argument("--year", type=int)
    ap.add_argument(
        "--vars", nargs="+", default=list(VARIABLES), choices=list(VARIABLES)
    )
    ap.add_argument(
        "--buffer", type=int, default=2, help="cells added on every side (default 2)"
    )
    ap.add_argument(
        "--backend", choices=("auto", "single-pixel", "earthdata"), default="auto"
    )
    args = ap.parse_args(argv)
    if args.year is not None:
        years = [args.year]
    elif args.start_year is not None and args.end_year is not None:
        years = list(range(args.start_year, args.end_year + 1))
    else:
        ap.error("give --year or --start-year and --end-year")
    if args.dem is not None:
        from eemt_workflow import raster

        win = window_for_grid(raster.info(args.dem), buffer=args.buffer)
    else:
        w, s, e, n = args.bbox if args.bbox is not None else default_bbox
        win = bbox_window(w, s, e, n, buffer=args.buffer)
    ncell = window_cells(win)
    print(
        f"Daymet window rows {win.row_min}..{win.row_max}, cols "
        f"{win.col_min}..{win.col_max} ({ncell} cells), years {years[0]}..{years[-1]}"
    )
    chosen = args.backend
    if chosen == "auto":
        chosen = "single-pixel" if ncell <= MAX_SINGLE_PIXEL_CELLS else "earthdata"
    if chosen not in ELEVATION_BACKENDS:
        elev = Path(args.out_dir) / layout.DAYMET_ELEVATION_NAME
        print(
            f"WARNING: the {chosen} backend writes no {elev.name} (only the "
            f"single-pixel service reports the Daymet cell elevation, for at most "
            f"{MAX_SINGLE_PIXEL_CELLS} cells). The EEMT year scripts need it for "
            "their default --zref-source daymet (SDR-046 A): stage an elevation.nc "
            "covering this window, or run them with --zref-source dem-block-mean "
            "(EEMT_ZREF_SOURCE=dem-block-mean for the runners; SDR-046 option B, an "
            "explicit fallback; F-C-545)."
            + (
                f" The existing {elev} is kept; each run checks that it covers the DEM."
                if elev.exists()
                else ""
            )
        )
    failures = download(
        out_dir=args.out_dir,
        years=years,
        variables=args.vars,
        window=win,
        backend=args.backend,
        session=session,
    )
    if failures:
        print(f"{len(failures)} file(s) failed:")
        for f in failures:
            print(f"  {f}")
        return 1
    return 0
