# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Build the committed Daymet test fixture from the S1 single-pixel capture.

Input: ``fixture_7x7_2020.json`` (S1 artifact ``data-and-toolchains/daymet``; 49
responses of the Daymet V4 R1 single-pixel service for 2020, cells cols 3982..3988,
rows 5669..5675: the cells under ``sol/examples/mcn_10m.tif`` plus two on every side).
It is data: read it with ``python -I`` and never execute anything from it.

Output, next to this file: ``{tmin,tmax,prcp,vp}_2020.nc`` and ``elevation.nc`` in the
layout of ``eemt_workflow.daymet`` (Daymet V4 R1 style NetCDF, LCC, 365 days), written
with ``eemt_workflow.daymet.write_netcdf``/``write_elevation``. Each cell's data lines
are checked against the sha256 recorded in the capture, and each cell's LCC centre
against its (col, row).

Usage (workflow image, repository root)::

    python -I tests/fixtures/daymet/make_fixture.py PATH/TO/fixture_7x7_2020.json

(``-I`` ignores PYTHONPATH; the script puts the repository's ``src`` on ``sys.path``.)

Data: Thornton, M.M., R. Shrestha, Y. Wei, P.E. Thornton, S-C. Kao, and B.E. Wilson.
2022. Daymet: Daily Surface Weather Data on a 1-km Grid for North America, Version 4
R1. ORNL DAAC, Oak Ridge, Tennessee, USA. https://doi.org/10.3334/ORNLDAAC/2129
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "src"))
COLUMNS = {
    "tmin": "tmin (deg c)",
    "tmax": "tmax (deg c)",
    "prcp": "prcp (mm/day)",
    "vp": "vp (Pa)",
}


def main(argv: list[str]) -> int:
    from eemt_workflow import daymet as D

    src = Path(argv[1])
    doc = json.loads(src.read_text())
    year = int(doc["year"])
    g = doc["grid"]
    if (g["x_first_centre"], g["y_first_centre"], g["step"]) != (
        D.X0_M,
        D.Y0_M,
        D.STEP_M,
    ):
        raise SystemExit("grid constants differ from eemt_workflow.daymet")
    win = D.Window(g["rows"][0], g["rows"][1], g["cols"][0], g["cols"][1])
    x, y = D.cell_centres(win)
    ny, nx = y.size, x.size
    vals = {v: np.full((365, ny, nx), np.nan) for v in COLUMNS}
    elev = np.full((ny, nx), np.nan)
    seen = set()
    for cell in doc["cells"]:
        col, row = int(cell["col"]), int(cell["row"])
        text = "\n".join(cell["data"])
        if hashlib.sha256(text.encode()).hexdigest() != cell["sha256"]:
            raise SystemExit(f"sha256 mismatch for cell ({col}, {row})")
        if D.grid_index(cell["x"], cell["y"]) != (col, row):
            raise SystemExit(f"cell ({col}, {row}) centre does not index to itself")
        i, j = col - win.col_min, row - win.row_min
        names = cell["header"].split(",")
        rows = [dict(zip(names, ln.split(","), strict=True)) for ln in cell["data"]]
        if [int(r["yday"]) for r in rows] != list(range(1, 366)):
            raise SystemExit(f"cell ({col}, {row}) does not have yday 1..365")
        for v, column in COLUMNS.items():
            vals[v][:, j, i] = [float(r[column]) for r in rows]
        elev[j, i] = float(cell["elev_m"])
        seen.add((col, row))
    if len(seen) != nx * ny:
        raise SystemExit(f"{len(seen)} cells, expected {nx * ny}")
    source = (
        "Daymet V4 R1 single-pixel service (https://daymet.ornl.gov/single-pixel/api/"
        f"data), S1 capture sha256 {hashlib.sha256(src.read_bytes()).hexdigest()}"
    )
    for v in COLUMNS:
        out = D.write_netcdf(
            HERE / f"{v}_{year}.nc", v, year, x, y, vals[v], source=source
        )
        print(f"wrote {out.name}: {out.stat().st_size} bytes")
    out = D.write_elevation(HERE / "elevation.nc", x, y, elev, source=source)
    print(f"wrote {out.name}: {out.stat().st_size} bytes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
