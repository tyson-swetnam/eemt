# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
"""Compare rsun-core horizon angles with GRASS r.horizon raster output (SDR-037 A).

Usage (inside an image with NumPy and the GDAL Python bindings, e.g. the workflow image)::

    python compare_horizons_grass.py RSUN.f32 GRASS_DIR DEM LABEL OUT.json

``RSUN.f32`` and ``RSUN.f32.json`` come from ``cargo run -p rsun-core --features io
--example dump_horizons``; ``GRASS_DIR`` holds ``hz_<angle>.tif`` from ``r.horizon
step=360/N start=0 end=360`` (radians, angle counter-clockwise from east). rsun direction d
has compass azimuth c = 360 d / N (clockwise from north), which is r.horizon angle
(90 - c) mod 360. Cells where the DEM is nodata are left out (r.horizon writes 0 there and
rsun 0 too, so they would only dilute the statistics).

The tolerance is 1/300 rad, the SDR-037 A bound (r.sun stores horizon maps in bytes of
1/150 rad, so half a quantum). Directions whose step lands exactly on half-cell positions
(compass azimuths that are odd multiples of 30 degrees: the step is (1/2, sqrt(3)/2) cells)
are reported separately as the "tie" family: there the cell a sample picks depends on how
exact half-cell positions are rounded.
"""

from __future__ import annotations

import json
import sys

import numpy as np
from osgeo import gdal

gdal.UseExceptions()

TOL_RAD = 1.0 / 300.0
TIE_FAMILY = {30, 60, 120, 150, 210, 240, 300, 330}
CARDINAL = {0, 90, 180, 270}


def main(rsun_path: str, grass_dir: str, dem_path: str, label: str, out: str) -> dict:
    meta = json.load(open(rsun_path + ".json"))
    rows, cols, n = meta["rows"], meta["cols"], meta["n_directions"]
    h = np.fromfile(rsun_path, dtype="<f4").reshape(rows, cols, n).astype(np.float64)
    ds = gdal.Open(dem_path)
    band = ds.GetRasterBand(1)
    dem = band.ReadAsArray().astype(np.float64)
    nodata = band.GetNoDataValue()
    valid = np.isfinite(dem)
    if nodata is not None:
        valid &= dem != nodata

    per_dir = []
    for d in range(n):
        compass = round(360.0 * d / n, 6)
        angle = (90.0 - compass) % 360.0
        name = f"{grass_dir}/hz_{int(round(angle)):03d}.tif"
        g = gdal.Open(name).ReadAsArray().astype(np.float64)
        m = valid & np.isfinite(g) & np.isfinite(h[:, :, d])
        diff = h[:, :, d][m] - g[m]
        ad = np.abs(diff)
        per_dir.append(
            {
                "compass_deg": compass,
                "r_horizon_angle_deg": angle,
                "cells": int(m.sum()),
                "median_abs_rad": float(np.median(ad)),
                "p99_abs_rad": float(np.percentile(ad, 99)),
                "max_abs_rad": float(ad.max()),
                "mean_signed_rad": float(diff.mean()),
                "frac_over_tol": float((ad > TOL_RAD).mean()),
            }
        )

    def family(sel: set[float] | None, invert: bool = False) -> dict:
        rows_ = [
            r
            for r in per_dir
            if sel is None or ((r["compass_deg"] in sel) != invert)
        ]
        if not rows_:
            return {}
        return {
            "directions": len(rows_),
            "mean_frac_over_tol": float(np.mean([r["frac_over_tol"] for r in rows_])),
            "max_frac_over_tol": float(np.max([r["frac_over_tol"] for r in rows_])),
            "median_of_median_abs_rad": float(
                np.median([r["median_abs_rad"] for r in rows_])
            ),
        }

    result = {
        "label": label,
        "dem": dem_path,
        "tolerance_rad": TOL_RAD,
        "n_directions": n,
        "all": family(None),
        "tie_family": family(TIE_FAMILY),
        "cardinal": family(CARDINAL),
        "other": family(TIE_FAMILY | CARDINAL, invert=True),
        "per_direction": per_dir,
    }
    with open(out, "w") as f:
        json.dump(result, f, indent=1)
        f.write("\n")
    print(f"== {label}: rsun vs r.horizon, tolerance {TOL_RAD:.5f} rad")
    for key in ("all", "tie_family", "cardinal", "other"):
        s = result[key]
        if s:
            print(
                f"  {key:10s} dirs {s['directions']:2d}  mean frac>tol "
                f"{s['mean_frac_over_tol']:.3f}  max {s['max_frac_over_tol']:.3f}  "
                f"median |diff| {s['median_of_median_abs_rad']:.5f} rad"
            )
    for r in per_dir:
        print(
            f"  compass {r['compass_deg']:6.1f}  frac>tol {r['frac_over_tol']:.3f}  "
            f"median {r['median_abs_rad']:.5f}  p99 {r['p99_abs_rad']:.4f}  "
            f"mean {r['mean_signed_rad']:+.5f}"
        )
    return result


if __name__ == "__main__":
    if len(sys.argv) != 6:
        sys.exit(__doc__)
    main(*sys.argv[1:])
