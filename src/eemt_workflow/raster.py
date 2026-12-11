# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: raster I/O at the boundary between files and the NaN-only core.

Uses the GDAL Python bindings of the workflow image (``osgeo.gdal``, GDAL 3.12); no
other raster library. Every function works on north-up rasters (no rotation terms).

Reading (:func:`read`, :func:`read_bands`):

* the value of the band's declared nodata becomes NaN, and so does every non-finite
  value (NaN, +-inf);
* values are returned as float64 whatever the stored type;
* **no value-based sentinel rule is applied.** A legacy product that stored ``-9999``
  (or ``-174.5`` rad from a converted ``-9999`` degree slope, F-C-142) as data without a
  nodata tag keeps that number. Treating ``<= -9000`` or similar values as missing is
  part of the nodata/mask policy SDR-070, which is proposed and not approved; until it
  is, such files must not be used as inputs (the drivers never read legacy caches).

Writing (:func:`write`): NaN becomes ``-9999`` with the nodata tag set, float32, LZW
compression; the file is written to a temporary name and renamed, so an interrupted
write never leaves a partial file under the final name.

Warping (:func:`warp`): ``gdal.Warp`` between in-memory datasets with an exact
transformer (``errorThreshold = 0``), NaN as source and destination nodata.
"""

from __future__ import annotations

import os
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
from numpy.typing import ArrayLike, NDArray

try:  # the GDAL bindings exist in the workflow image, not in the plain Python image
    from osgeo import gdal, osr

    gdal.UseExceptions()
    osr.UseExceptions()
except ImportError:  # pragma: no cover - exercised only where GDAL is absent
    gdal = None
    osr = None

__all__ = [
    "NODATA_OUT",
    "CrsError",
    "Grid",
    "crs_wkt",
    "metre_crs_problem",
    "info",
    "read",
    "read_bands",
    "require_gdal",
    "require_metre_crs",
    "warp",
    "write",
]

#: Nodata value written to every output raster (NaN inside the core).
NODATA_OUT = -9999.0

_CREATE = ["COMPRESS=LZW", "BIGTIFF=IF_SAFER"]
_RESAMPLING = {"bilinear", "nearest", "average", "cubic"}


def require_gdal() -> None:
    """Raise a clear error where the GDAL Python bindings are missing."""
    if gdal is None:
        raise RuntimeError(
            "eemt_workflow.raster needs the GDAL Python bindings (osgeo.gdal); run "
            "inside the workflow image (docker/workflow)"
        )


@dataclass(frozen=True)
class Grid:
    """A north-up raster grid: geotransform, shape (rows, cols) and CRS as WKT."""

    transform: tuple[float, float, float, float, float, float]
    shape: tuple[int, int]
    crs_wkt: str

    def __post_init__(self) -> None:
        gt = self.transform
        if gt[2] != 0.0 or gt[4] != 0.0:
            raise ValueError(f"rotated geotransform not supported: {gt}")
        if gt[1] <= 0.0 or gt[5] >= 0.0:
            raise ValueError(f"grid must be north-up with positive x step: {gt}")

    @property
    def rows(self) -> int:
        return self.shape[0]

    @property
    def cols(self) -> int:
        return self.shape[1]

    @property
    def dx(self) -> float:
        """Cell width (x step) in CRS units."""
        return float(self.transform[1])

    @property
    def dy(self) -> float:
        """Cell height in CRS units (positive)."""
        return float(-self.transform[5])

    def bounds(self) -> tuple[float, float, float, float]:
        """``(xmin, ymin, xmax, ymax)`` of the outer cell edges."""
        x0, dx, _, y0, _, dy = self.transform
        return (x0, y0 + self.rows * dy, x0 + self.cols * dx, y0)

    def centres(self) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
        """Cell-centre coordinates: x for each column (west to east) and y for each
        row (north to south)."""
        x0, dx, _, y0, _, dy = self.transform
        x = x0 + dx * (np.arange(self.cols, dtype=np.float64) + 0.5)
        y = y0 + dy * (np.arange(self.rows, dtype=np.float64) + 0.5)
        return x, y


def crs_wkt(definition: str) -> str:
    """WKT of a CRS given as anything ``osr.SetFromUserInput`` accepts."""
    require_gdal()
    srs = osr.SpatialReference()
    srs.SetFromUserInput(definition)
    return str(srs.ExportToWkt())


class CrsError(ValueError):
    """A raster whose CRS units cannot serve as metres where the code needs metres."""


def metre_crs_problem(crs_wkt: str) -> str | None:
    """Why ``crs_wkt`` is not a projected CRS in metres (``None`` when it is).

    The Horn gradient (slope, aspect, northness) and the specific catchment area take
    the cell size in CRS units as metres, with the elevations in metres. Refused:

    * no CRS;
    * a geographic CRS (cell sizes in degrees: on a 10 m DEM in EPSG:4326 every slope
      is about 90 degrees);
    * a projected CRS whose linear unit is not the metre (US survey or international
      feet: cell sizes 3.28 times too large);
    * a compound CRS whose vertical unit is not the metre (elevations in feet).

    ``eemt_workflow.cli.inspect_dem`` checks only ``IsProjected``; this is the
    stricter check the drivers and the TWI use.
    """
    require_gdal()
    if not crs_wkt:
        return "has no coordinate reference system"
    srs = osr.SpatialReference(wkt=crs_wkt)
    if srs.IsGeographic() or not srs.IsProjected():
        return "is in a geographic CRS (cell sizes in degrees), not a projected CRS"
    unit = float(srs.GetLinearUnits())
    if abs(unit - 1.0) > 1e-12:
        name = srs.GetLinearUnitsName() or "unknown unit"
        return f"has horizontal units of {name} ({unit:g} m), not metres"
    if srs.IsCompound():
        vunit = float(srs.GetTargetLinearUnits("VERT_CS") or 1.0)
        if abs(vunit - 1.0) > 1e-12:
            return f"has vertical units of {vunit:g} m, not metres"
    return None


def require_metre_crs(grid: Grid | str, what: str = "raster") -> None:
    """Raise :class:`CrsError` unless ``grid`` (or a WKT string) is in a projected
    CRS in metres (:func:`metre_crs_problem`)."""
    wkt = grid if isinstance(grid, str) else grid.crs_wkt
    problem = metre_crs_problem(wkt)
    if problem is not None:
        raise CrsError(
            f"{what} {problem}; the slope, northness and catchment area use the cell "
            "size as metres. Reproject it to a projected CRS in metres (for example "
            "UTM) first"
        )


def _open(path: str | os.PathLike[str]) -> Any:
    require_gdal()
    ds = gdal.Open(str(path), gdal.GA_ReadOnly)
    if ds is None:  # pragma: no cover - UseExceptions raises first
        raise FileNotFoundError(path)
    return ds


def _grid(ds: Any) -> Grid:
    return Grid(
        tuple(float(v) for v in ds.GetGeoTransform()),  # type: ignore[arg-type]
        (int(ds.RasterYSize), int(ds.RasterXSize)),
        str(ds.GetProjection() or ""),
    )


def info(path: str | os.PathLike[str]) -> Grid:
    """The grid of a raster file (no pixel data read)."""
    return _grid(_open(path))


def _masked(band: Any, window: tuple[int, int, int, int] | None) -> NDArray[np.float64]:
    if window is None:
        a = band.ReadAsArray()
    else:
        r0, r1, c0, c1 = window
        a = band.ReadAsArray(c0, r0, c1 - c0, r1 - r0)
    a = np.asarray(a, dtype=np.float64)
    nd = band.GetNoDataValue()
    bad = ~np.isfinite(a)
    if nd is not None and np.isfinite(nd):
        bad |= a == np.float64(nd)
    if bad.any():
        a = a.copy()
        a[bad] = np.nan
    return a


def read(
    path: str | os.PathLike[str],
    band: int = 1,
    *,
    window: tuple[int, int, int, int] | None = None,
) -> tuple[NDArray[np.float64], Grid]:
    """Read one band as float64 with declared nodata and non-finite values set to NaN.

    Args:
        path: raster file (any GDAL format, e.g. GeoTIFF).
        band: 1-based band number.
        window: optional ``(row_start, row_stop, col_start, col_stop)`` block.

    Returns:
        ``(array, grid)``; the grid is the whole file's grid even with a window.
    """
    ds = _open(path)
    return _masked(ds.GetRasterBand(band), window), _grid(ds)


def read_bands(path: str | os.PathLike[str]) -> tuple[NDArray[np.float64], Grid]:
    """Read every band as a float64 stack ``(bands, rows, cols)`` (nodata to NaN)."""
    ds = _open(path)
    stack = np.stack(
        [_masked(ds.GetRasterBand(i + 1), None) for i in range(ds.RasterCount)]
    )
    return stack, _grid(ds)


def write(
    path: str | os.PathLike[str],
    array: ArrayLike,
    grid: Grid,
    *,
    nodata: float = NODATA_OUT,
) -> Path:
    """Write a 2-D array as a float32 LZW GeoTIFF; NaN is stored as ``nodata``.

    Raises ``ValueError`` if the array shape differs from the grid or a finite value
    equals ``nodata`` (it would be read back as missing).
    """
    require_gdal()
    a = np.asarray(array, dtype=np.float64)
    if a.shape != grid.shape:
        raise ValueError(f"array shape {a.shape} != grid shape {grid.shape}")
    finite = np.isfinite(a)
    if np.any(a[finite] == nodata):
        raise ValueError(f"a finite value equals the nodata value {nodata}")
    out = np.where(finite, a, nodata).astype(np.float32)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(
        prefix=f".{path.name}.", suffix=".tmp.tif", dir=path.parent
    )
    os.close(fd)
    try:
        drv = gdal.GetDriverByName("GTiff")
        ds = drv.Create(tmp, grid.cols, grid.rows, 1, gdal.GDT_Float32, _CREATE)
        ds.SetGeoTransform(grid.transform)
        if grid.crs_wkt:
            ds.SetProjection(grid.crs_wkt)
        b = ds.GetRasterBand(1)
        b.SetNoDataValue(float(nodata))
        b.WriteArray(out)
        b.FlushCache()
        ds.FlushCache()
        ds = None
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    return path


def _mem(array: NDArray[np.float64], grid: Grid) -> Any:
    drv = gdal.GetDriverByName("MEM")
    ds = drv.Create("", grid.cols, grid.rows, 1, gdal.GDT_Float64)
    ds.SetGeoTransform(grid.transform)
    ds.SetProjection(grid.crs_wkt)
    b = ds.GetRasterBand(1)
    b.SetNoDataValue(float("nan"))
    b.WriteArray(array)
    return ds


def warp(
    array: ArrayLike,
    src: Grid,
    dst: Grid,
    *,
    resampling: str = "bilinear",
    src_nodata: float | None = None,
) -> NDArray[np.float64]:
    """Resample a 2-D array from grid ``src`` onto grid ``dst`` (float64).

    NaN cells of ``array`` are source nodata, and so are cells equal to ``src_nodata``
    (e.g. the Daymet fill value -9999) when it is given; destination cells with no
    valid source are NaN. The coordinate transformation is exact (no approximation,
    ``errorThreshold = 0``). With ``bilinear``, GDAL renormalises the weights over the
    valid neighbours of a destination cell next to source nodata (its own rule; the
    project's nodata policy SDR-070 is not decided).
    """
    require_gdal()
    if resampling not in _RESAMPLING:
        raise ValueError(f"resampling must be one of {sorted(_RESAMPLING)}")
    a = np.array(array, dtype=np.float64)
    if a.shape != src.shape:
        raise ValueError(f"array shape {a.shape} != source grid {src.shape}")
    if src_nodata is not None:
        a[a == src_nodata] = np.nan
    if not src.crs_wkt or not dst.crs_wkt:
        raise ValueError("both grids need a CRS to warp")
    src_ds = _mem(a, src)
    xmin, ymin, xmax, ymax = dst.bounds()
    out = gdal.Warp(
        "",
        src_ds,
        format="MEM",
        dstSRS=dst.crs_wkt,
        outputBounds=(xmin, ymin, xmax, ymax),
        width=dst.cols,
        height=dst.rows,
        resampleAlg=resampling,
        srcNodata=float("nan"),
        dstNodata=float("nan"),
        outputType=gdal.GDT_Float64,
        errorThreshold=0.0,
        multithread=False,
    )
    res = np.asarray(out.GetRasterBand(1).ReadAsArray(), dtype=np.float64)
    return res
