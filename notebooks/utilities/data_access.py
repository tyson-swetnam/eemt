# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Data access helpers for the EEMT notebooks.

Functions:

- :func:`load_dem` - read a single-band DEM into a float64 array with NaN for nodata,
  with its cell size, CRS and bounds.
- :func:`download_opentopo_dem` - download a global DEM from the OpenTopography
  ``globaldem`` API (an API key is required; free registration at
  https://portal.opentopography.org).
- :func:`validate_dataset` / :func:`print_validation_report` - basic quality checks of
  an elevation, temperature or precipitation array that honour nodata.

There is no synthetic "download": every function either reads a real file or calls a
real service, and raises :class:`DataAccessError` when it cannot.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

__all__ = [
    "OPENTOPO_URL",
    "DataAccessError",
    "Dem",
    "download_opentopo_dem",
    "load_dem",
    "print_validation_report",
    "validate_dataset",
]

#: OpenTopography global DEM API (https://portal.opentopography.org/apidocs/).
OPENTOPO_URL = "https://portal.opentopography.org/API/globaldem"
#: Environment variable read for the API key when none is passed.
OPENTOPO_KEY_ENV = "OPENTOPOGRAPHY_API_KEY"

#: Plausible value ranges per data type (inclusive): elevation in m (Dead Sea shore to
#: Everest summit), daily air temperature in degC, daily precipitation in mm.
RANGES: dict[str, tuple[float, float]] = {
    "elevation": (-430.0, 8850.0),
    "temperature": (-90.0, 60.0),
    "precipitation": (0.0, 2000.0),
}


class DataAccessError(RuntimeError):
    """A file or service could not provide the requested data."""


@dataclass(frozen=True)
class Dem:
    """A DEM band with NaN for nodata. ``dx``/``dy`` are the cell sizes in CRS units
    (both positive); row 0 is the northern edge for a north-up raster."""

    elevation: np.ndarray
    dx: float
    dy: float
    crs_wkt: str
    is_projected: bool
    bounds: tuple[float, float, float, float]  # west, south, east, north
    nodata: float | None
    path: Path


def load_dem(path: str | os.PathLike[str]) -> Dem:
    """Read band 1 of a raster with rasterio; nodata (declared value) becomes NaN.

    Raises :class:`DataAccessError` if the raster is rotated (not north-up)."""
    import rasterio

    p = Path(path)
    if not p.is_file():
        raise DataAccessError(f"no such file: {p}")
    with rasterio.open(p) as src:
        a = src.read(1).astype(np.float64)
        t = src.transform
        if t.b != 0.0 or t.d != 0.0 or t.e >= 0.0:
            raise DataAccessError(f"{p}: not a north-up raster (transform {tuple(t)})")
        nodata = src.nodata
        if nodata is not None and not np.isnan(nodata):
            a[a == nodata] = np.nan
        crs = src.crs
        b = src.bounds
        return Dem(
            elevation=a,
            dx=float(t.a),
            dy=float(-t.e),
            crs_wkt=crs.to_wkt() if crs else "",
            is_projected=bool(crs and crs.is_projected),
            bounds=(b.left, b.bottom, b.right, b.top),
            nodata=nodata,
            path=p,
        )


def download_opentopo_dem(
    bbox: tuple[float, float, float, float],
    out_path: str | os.PathLike[str],
    dem_type: str = "SRTMGL1",
    api_key: str | None = None,
    timeout: float = 120.0,
) -> Path:
    """Download a GeoTIFF from the OpenTopography global DEM API.

    ``bbox`` is (west, south, east, north) in decimal degrees (WGS 84). The API key is
    ``api_key`` or the environment variable ``OPENTOPOGRAPHY_API_KEY``; without one this
    raises :class:`DataAccessError` before any request is made. The response must be a
    GeoTIFF (HTTP 200 and the TIFF signature), otherwise :class:`DataAccessError`
    carries the service's message. The key is sent only to OpenTopography and is never
    printed: a failed request (DNS, TLS, timeout, ...) raises :class:`DataAccessError`
    naming only the exception class, because the HTTP client's own message holds the
    request URL with the key; the original exception is not chained. The key is also
    masked in the service's error text.
    """
    import requests

    key = api_key or os.environ.get(OPENTOPO_KEY_ENV)
    if not key:
        raise DataAccessError(
            f"OpenTopography needs an API key: pass api_key= or set {OPENTOPO_KEY_ENV}"
        )
    west, south, east, north = bbox
    if not (west < east and south < north):
        raise DataAccessError(f"bbox must be (west, south, east, north), got {bbox}")
    params = {
        "demtype": dem_type,
        "west": west,
        "south": south,
        "east": east,
        "north": north,
        "outputFormat": "GTiff",
        "API_Key": key,
    }
    failure: str | None = None
    try:
        r = requests.get(OPENTOPO_URL, params=params, timeout=timeout)
        body = r.content
    except Exception as e:  # noqa: BLE001  (the message would carry the key)
        failure = type(e).__name__
    if failure is not None:
        # Raised outside the except block, so the exception has no __context__ that
        # would carry the URL with the key into a traceback or notebook output.
        raise DataAccessError(
            f"OpenTopography request failed ({failure}); check the network and retry"
        )
    if r.status_code != 200 or body[:4] not in (b"II*\x00", b"MM\x00*"):
        msg = body[:300].decode("utf-8", "replace").strip().replace(key, "***")
        raise DataAccessError(f"OpenTopography returned HTTP {r.status_code}: {msg}")
    out = Path(out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(body)
    return out


def validate_dataset(
    data: np.ndarray | str | os.PathLike[str],
    data_type: str,
    nodata: float | None = None,
    min_coverage_pct: float = 95.0,
) -> dict[str, Any]:
    """Quality checks of an elevation, temperature or precipitation array.

    ``data`` is an array (NaN = missing) or a raster path (read with
    :func:`load_dem`, whose declared nodata becomes NaN). ``nodata`` marks further
    missing cells. Checks: coverage of valid cells >= ``min_coverage_pct``; every valid
    value inside the plausible range of ``data_type`` (:data:`RANGES`). Statistics are
    over valid cells only. ``passed`` is True only if every check passes.
    """
    if data_type not in RANGES:
        raise ValueError(
            f"data_type must be one of {sorted(RANGES)}, got {data_type!r}"
        )
    a = (
        load_dem(data).elevation
        if isinstance(data, (str, os.PathLike))
        else np.asarray(data, dtype=np.float64)
    )
    valid = np.isfinite(a)
    if nodata is not None:
        valid &= a != nodata
    n = int(a.size)
    nv = int(valid.sum())
    v = a[valid]
    lo, hi = RANGES[data_type]
    coverage = 100.0 * nv / n if n else 0.0
    out: dict[str, Any] = {
        "data_type": data_type,
        "cells": n,
        "valid_cells": nv,
        "coverage_pct": coverage,
        "min": float(v.min()) if nv else float("nan"),
        "max": float(v.max()) if nv else float("nan"),
        "mean": float(v.mean()) if nv else float("nan"),
        "out_of_range_cells": int(((v < lo) | (v > hi)).sum()),
        "checks": {},
    }
    out["checks"]["coverage"] = coverage >= min_coverage_pct
    out["checks"]["plausible_range"] = nv > 0 and out["out_of_range_cells"] == 0
    out["passed"] = all(out["checks"].values())
    return out


def print_validation_report(result: dict[str, Any]) -> None:
    """Print the result of :func:`validate_dataset`."""
    print(f"Data type: {result['data_type']}")
    print(
        f"Valid cells: {result['valid_cells']} of {result['cells']} "
        f"({result['coverage_pct']:.1f}%)"
    )
    print(
        f"Range: {result['min']:.2f} to {result['max']:.2f}, mean {result['mean']:.2f}"
    )
    print(f"Values outside the plausible range: {result['out_of_range_cells']}")
    for name, ok in result["checks"].items():
        print(f"  {name}: {'pass' if ok else 'FAIL'}")
    print(f"Overall: {'pass' if result['passed'] else 'FAIL'}")
