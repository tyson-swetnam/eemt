# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
"""Compare rsun daily rasters with GRASS r.sun (written by compare_radiation_grass.sh).

Usage (inside an image with NumPy and the GDAL Python bindings)::

    python compare_radiation_grass.py OUTDIR N_DIRECTIONS DAY...

Pairs: GRASS ``noshade`` (r.sun -p) with rsun without horizons; GRASS ``hzmap`` (r.sun
with r.horizon maps) and GRASS ``los`` (r.sun's line of sight) with rsun with N_DIRECTIONS
horizons; and GRASS ``los`` with GRASS ``hzmap`` (the difference between GRASS's own two
shading modes). Per pair and day: cells compared (both finite), the means, the relative
global difference |a - b| / max(|b|, 1) (median, p99, max) and the cells whose insolation
time differs by more than 0.26 h (more than one 0.25 h sample). Writes OUTDIR/radiation.json.
"""

from __future__ import annotations

import json
import sys

import numpy as np
from osgeo import gdal

gdal.UseExceptions()


def read(path: str) -> np.ndarray:
    ds = gdal.Open(path)  # keep the dataset alive while its band is read
    band = ds.GetRasterBand(1)
    a = band.ReadAsArray().astype(np.float64)
    nd = band.GetNoDataValue()
    if nd is not None:
        a[a == nd] = np.nan
    return a


def main(outdir: str, n_dirs: str, *days: str) -> list[dict]:
    pairs = [
        ("rsun_h0", "grass_noshade"),
        (f"rsun_h{n_dirs}", "grass_hzmap"),
        (f"rsun_h{n_dirs}", "grass_los"),
        ("grass_los", "grass_hzmap"),
    ]
    rows = []
    for a_name, b_name in pairs:
        for d in days:
            a = read(f"{outdir}/{a_name}_d{d}_glob.tif")
            b = read(f"{outdir}/{b_name}_d{d}_glob.tif")
            ai = read(f"{outdir}/{a_name}_d{d}_insol.tif")
            bi = read(f"{outdir}/{b_name}_d{d}_insol.tif")
            m = np.isfinite(a) & np.isfinite(b)
            rel = np.abs(a[m] - b[m]) / np.maximum(np.abs(b[m]), 1.0)
            di = np.abs(ai[m] - bi[m])
            row = {
                "a": a_name,
                "b": b_name,
                "day": int(d),
                "cells": int(m.sum()),
                "mean_a_wh_m2": float(a[m].mean()),
                "mean_b_wh_m2": float(b[m].mean()),
                "rel_median": float(np.median(rel)),
                "rel_p99": float(np.percentile(rel, 99)),
                "rel_max": float(rel.max()),
                "insol_cells_over_0_26h": int((di > 0.26).sum()),
            }
            rows.append(row)
            print(
                f"{a_name:>11} vs {b_name:<13} d{int(d):3d}: n={row['cells']} means "
                f"{row['mean_a_wh_m2']:8.2f} / {row['mean_b_wh_m2']:8.2f} Wh/m2; rel diff "
                f"median {row['rel_median']:.1e} p99 {row['rel_p99']:.1e} max "
                f"{row['rel_max']:.1e}; insol > 0.26 h apart: "
                f"{row['insol_cells_over_0_26h']} cells "
                f"({100.0 * row['insol_cells_over_0_26h'] / row['cells']:.1f} %)"
            )
    with open(f"{outdir}/radiation.json", "w") as f:
        json.dump(rows, f, indent=1)
        f.write("\n")
    return rows


if __name__ == "__main__":
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    main(sys.argv[1], sys.argv[2], *sys.argv[3:])
