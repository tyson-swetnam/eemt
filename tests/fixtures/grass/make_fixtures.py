# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Synthetic DEM fixtures for the GRASS convention tests (adapted from the S1 experiment
``s1-artifacts/conventions/make_fixtures.py``).

Writes into the directory given as ``argv[1]``:

* ``plane_{N,E,S,W}.tif``: 200 x 200 cells of 10 m, EPSG:32612, a 30-degree plane whose
  downslope direction (the direction the surface faces) is N, E, S or W.
* ``wall_{N,E,S,W}.tif``: a flat plain at 1000 m with a 150 m high wall, 3 cells thick,
  along the named side of the raster.
* ``fixtures.json``: grid metadata, centre latitude/longitude, probe cells and the
  sha256 of every raster's float32 cell values (row 0 = north).

The grid is centred on the central meridian of UTM 12N (E = 500000 m), so grid north is
true north at the centre (meridian convergence 0). Probes: ``centre`` is cell (100,
100); ``near_X`` sits on the centre row or column 9 cells in from side X, i.e. 6 cells
(60 m) inside the inner face of a wall on side X: the nearest wall cell's centre is 70 m
away and the cell spans 65 to 75 m.

Needs NumPy and the GDAL Python bindings (the workflow image has both). Deterministic:
the same NumPy/GDAL give the same bytes.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import sys

import numpy as np
from osgeo import gdal, osr

ROWS = COLS = 200
RES = 10.0
EPSG = 32612
X0 = 500000.0 - COLS * RES / 2.0  # west edge
Y_TOP = 3597000.0 + ROWS * RES / 2.0  # north edge
SLOPE_DEG = 30.0
Z_PLANE_CENTRE = 1500.0
Z_PLAIN = 1000.0
WALL_H = 150.0
WALL_CELLS = 3
NEAR = WALL_CELLS + 6


def main(out: str) -> dict:
    os.makedirs(out, exist_ok=True)
    srs = osr.SpatialReference()
    srs.ImportFromEPSG(EPSG)
    wkt = srs.ExportToWkt()
    cols = np.arange(COLS)
    rows = np.arange(ROWS)
    xc = X0 + (cols + 0.5) * RES  # east increases with col
    yc = Y_TOP - (rows + 0.5) * RES  # north decreases with row
    x, y = np.meshgrid(xc, yc)
    cr, cc = 100, 100
    xo, yo = xc[cc], yc[cr]
    t = math.tan(math.radians(SLOPE_DEG))
    digests: dict[str, str] = {}

    def write(name: str, z: np.ndarray) -> None:
        z = z.astype(np.float32)
        drv = gdal.GetDriverByName("GTiff")
        ds = drv.Create(
            os.path.join(out, name + ".tif"), COLS, ROWS, 1, gdal.GDT_Float32
        )
        ds.SetGeoTransform([X0, RES, 0.0, Y_TOP, 0.0, -RES])
        ds.SetProjection(wkt)
        b = ds.GetRasterBand(1)
        b.WriteArray(z)
        b.SetNoDataValue(-9999.0)
        ds.FlushCache()
        ds = None
        digests[name] = hashlib.sha256(z.astype("<f4").tobytes()).hexdigest()

    # Planes: the surface FACES the named direction (elevation falls towards it).
    planes = {
        "plane_N": Z_PLANE_CENTRE - t * (y - yo),
        "plane_S": Z_PLANE_CENTRE + t * (y - yo),
        "plane_E": Z_PLANE_CENTRE - t * (x - xo),
        "plane_W": Z_PLANE_CENTRE + t * (x - xo),
    }
    for k, z in planes.items():
        write(k, z)
    walls = []
    for side in "NESW":
        z = np.full((ROWS, COLS), Z_PLAIN)
        if side == "N":
            z[:WALL_CELLS, :] += WALL_H  # row 0 = north
        elif side == "S":
            z[-WALL_CELLS:, :] += WALL_H
        elif side == "W":
            z[:, :WALL_CELLS] += WALL_H  # col 0 = west
        else:
            z[:, -WALL_CELLS:] += WALL_H
        walls.append("wall_" + side)
        write("wall_" + side, z)

    ll = osr.SpatialReference()
    ll.ImportFromEPSG(4326)
    ll.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    lon, lat, _ = osr.CoordinateTransformation(srs, ll).TransformPoint(
        float(xo), float(yo)
    )
    probes_rc = {
        "centre": (cr, cc),
        "near_N": (NEAR, cc),
        "near_S": (ROWS - 1 - NEAR, cc),
        "near_W": (cr, NEAR),
        "near_E": (cr, COLS - 1 - NEAR),
    }
    probes = {
        k: {"row": r, "col": c, "x": float(xc[c]), "y": float(yc[r])}
        for k, (r, c) in probes_rc.items()
    }
    meta = {
        "rows": ROWS,
        "cols": COLS,
        "res": RES,
        "epsg": EPSG,
        "west": X0,
        "north": Y_TOP,
        "slope_deg": SLOPE_DEG,
        "z_plane_centre": Z_PLANE_CENTRE,
        "z_plain": Z_PLAIN,
        "wall_height": WALL_H,
        "wall_cells": WALL_CELLS,
        "near_cells": NEAR,
        "centre_lat_deg": lat,
        "centre_lon_deg": lon,
        "planes": sorted(planes),
        "walls": walls,
        "probes": probes,
        "float32_sha256": digests,
        "note": "plane_X faces X (downslope towards X); wall_X has the wall on side X",
        "numpy": np.__version__,
        "gdal": gdal.__version__,
    }
    with open(os.path.join(out, "fixtures.json"), "w") as f:
        json.dump(meta, f, indent=1, sort_keys=True)
    return meta


if __name__ == "__main__":
    print(json.dumps(main(sys.argv[1]), indent=1, sort_keys=True))
