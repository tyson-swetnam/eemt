# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The Daymet request window of the EEMT pipeline (F-C-043), in the workflow image.

Legacy eemt/eemt/run-workflow computed the crop window in EPSG:3857 and applied it to
Daymet files in Lambert Conformal Conic, so the window fell outside the grid.
``eemt-task daymet-fetch`` hands ``eemt_workflow.daymet.fetch`` the DEM bounds in the
Daymet LCC from :func:`eemt_workflow.task_cli.dem_bbox_lcc`; this test runs that
function on ``sol/examples/mcn_10m.tif`` with the image's GDAL and PROJ.

Independent oracle: the 7 x 7 Daymet cells the single-pixel service returned for
this DEM in stage S1 (INTERFACES.md "Established by execution in S1": columns
3982..3988, rows 5669..5675, cell centres x = -4560250 + 1000 i, y = 4984000 - 1000 j
in Daymet LCC metres). The DEM's box must lie inside that 7 km x 7 km footprint and
have about the DEM's own size.
"""

from __future__ import annotations

from pathlib import Path

import pytest

pytestmark = [pytest.mark.container]

#: Footprint of the S1 fixture cells (cell edges = centres -/+ 500 m).
COLS = (3982, 3988)
ROWS = (5669, 5675)
X_EDGES = (-4560250 + 1000 * COLS[0] - 500, -4560250 + 1000 * COLS[1] + 500)
Y_EDGES = (4984000 - 1000 * ROWS[1] - 500, 4984000 - 1000 * ROWS[0] + 500)


def test_footprint_constants() -> None:
    assert X_EDGES == (-578750, -571750)
    assert Y_EDGES == (-691500, -684500)


def test_dem_bbox_lies_inside_the_daymet_cells_of_the_dem(installed, dem) -> None:
    from osgeo import gdal

    from eemt_workflow.task_cli import dem_bbox_lcc

    gdal.UseExceptions()
    ds = gdal.Open(str(dem))
    gt = ds.GetGeoTransform()
    width_m = ds.RasterXSize * abs(gt[1])
    height_m = ds.RasterYSize * abs(gt[5])

    xmin, ymin, xmax, ymax = dem_bbox_lcc(Path(dem))
    assert X_EDGES[0] < xmin < xmax < X_EDGES[1], (xmin, xmax)
    assert Y_EDGES[0] < ymin < ymax < Y_EDGES[1], (ymin, ymax)
    # A projected box seen in another conformal projection keeps its size to within
    # the grid rotation between the two (a few degrees here): about 1x, never 0.5x
    # or 2x.
    assert 0.95 * width_m < xmax - xmin < 1.25 * width_m
    assert 0.95 * height_m < ymax - ymin < 1.25 * height_m


def test_daymet_fetch_task_requests_that_window(
    installed, dem, tmp_path, monkeypatch
) -> None:
    """``eemt-task daymet-fetch`` passes the real DEM window to fetch (the fetch
    itself is replaced: this image has no network)."""
    from eemt_workflow import daymet, task_cli

    calls = []

    def fetch(var, year, bbox_lcc, out_path, *, backend="auto"):
        calls.append(bbox_lcc)
        Path(out_path).write_text(var)
        (Path(out_path).parent / "elevation.nc").write_text("e")
        return Path(out_path)

    monkeypatch.setattr(daymet, "fetch", fetch, raising=False)
    out = tmp_path / "daymet"
    rc = task_cli.main(
        ["daymet-fetch", "--dem", str(dem), "--year", "2020"]
        + ["--file", "tmax", str(out / "tmax_2020.nc")]
        + ["--elevation", str(out / "elevation.nc")]
    )
    assert rc == 0
    assert calls == [task_cli.dem_bbox_lcc(Path(dem))]
    assert sorted(p.name for p in out.iterdir()) == ["elevation.nc", "tmax_2020.nc"]
