# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt-workflow in the workflow image: console scripts and the DEM checks that need
GDAL (F-C-084: a DEM without a CRS or in a geographic CRS is refused)."""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

pytestmark = [pytest.mark.container, pytest.mark.grass]


def make_tif(path: Path, epsg: int | None) -> Path:
    import numpy as np
    from osgeo import gdal, osr

    gdal.UseExceptions()
    ds = gdal.GetDriverByName("GTiff").Create(str(path), 8, 8, 1, gdal.GDT_Float32)
    if epsg is not None:
        srs = osr.SpatialReference()
        srs.ImportFromEPSG(epsg)
        ds.SetProjection(srs.ExportToWkt())
        cell = 0.0001 if srs.IsGeographic() else 10.0
        ds.SetGeoTransform((-106.6 if cell < 1 else 352000.0, cell, 0, 35.8, 0, -cell))
    ds.GetRasterBand(1).WriteArray(np.full((8, 8), 2500.0, dtype="float32"))
    ds = None
    return path


def run(*argv: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(argv, capture_output=True, text=True, timeout=120)


def test_console_scripts(installed) -> None:
    res = run("eemt-workflow", "solar", "--help")
    assert res.returncode == 0 and "--step-minutes" in res.stdout
    assert "--test-days" not in res.stdout  # test-only option is hidden
    res = run("eemt-task", "--help")
    assert res.returncode == 0 and "rsun-day" in res.stdout


@pytest.mark.parametrize(
    ("epsg", "message"),
    [
        (None, "no coordinate reference system"),
        (4326, "geographic"),
        (2223, "horizontal units of foot"),  # international feet (F-C-571)
        (2229, "horizontal units of US survey foot"),
    ],
)
def test_dem_without_projected_crs_is_refused(
    installed, tmp_path, epsg, message
) -> None:
    dem = make_tif(tmp_path / "dem.tif", epsg)
    out = tmp_path / "out"
    res = run("eemt-workflow", "solar", "--dem", str(dem), "--output", str(out))
    assert res.returncode == 2
    assert message in res.stderr
    assert not out.exists()


def test_projected_dem_is_accepted(installed, tmp_path) -> None:
    from eemt_workflow.cli import inspect_dem

    info = inspect_dem(make_tif(tmp_path / "dem.TIFF", 26913))
    assert (info.width, info.height) == (8, 8)


def test_a_failing_rule_fails_the_run(installed, dem: Path, tmp_path: Path) -> None:
    """F-C-003, F-C-309 (acceptance: a deliberately failed rule makes the run
    fail): a `grass` that exits 1 is first on PATH, so the prep rule fails and the
    exit status of eemt-workflow is Makeflow's non-zero status."""
    import os

    bindir = tmp_path / "bin"
    bindir.mkdir()
    fake = bindir / "grass"
    fake.write_text("#!/bin/sh\necho 'grass: deliberately failing' >&2\nexit 1\n")
    fake.chmod(0o755)
    env = dict(os.environ, PATH=f"{bindir}:{os.environ['PATH']}")
    out = tmp_path / "out"
    res = subprocess.run(
        ["eemt-workflow", "solar", "--dem", str(dem), "--output", str(out)]
        + ["--test-days", "1"],
        capture_output=True,
        text=True,
        timeout=300,
        env=env,
    )
    assert res.returncode != 0, res.stdout[-2000:]
    assert "makeflow exited with status" in res.stdout
    sidecar = (out / "eemt-provenance.json").read_text()
    assert '"status": "failed"' in sidecar
    assert not list((out / "global" / "daily").iterdir())


def test_image_carries_no_local_state(installed) -> None:
    """F-A-012 (workflow image): no password file, job database, raster, log or git
    metadata from the build host is baked into /opt/eemt or /data."""
    found = []
    for root in (Path("/opt/eemt/sol"), Path("/opt/eemt/eemt"), Path("/data")):
        if not root.exists():
            continue
        for p in root.rglob("*"):
            name = p.name.lower()
            if name in (
                ".eemt-makeflow-password",
                "jobs.db",
                ".git",
                ".env",
            ) or name.endswith((".tif", ".tiff", ".db", ".log", ".password")):
                found.append(str(p))
    import eemt_workflow

    pkg = Path(eemt_workflow.__file__).resolve().parent
    found += [str(p) for p in pkg.rglob("*") if p.suffix in (".tif", ".db", ".log")]
    assert found == []


def test_selftest_passes(installed, dem: Path, tmp_path: Path) -> None:
    """The image's own check (eemt-selftest, run by users after a build) agrees
    with the installed eemt-task interface: it runs every packaged GRASS task on
    a synthetic DEM and r.sun on mcn_10m."""
    import os

    env = dict(os.environ, TMPDIR=str(tmp_path))
    res = subprocess.run(
        ["eemt-selftest", "--dem", str(dem)],
        capture_output=True,
        text=True,
        timeout=600,
        env=env,
    )
    assert res.returncode == 0, res.stdout[-3000:] + res.stderr[-2000:]
    assert "PASS eemt-task-smoke" in res.stdout
    assert "FAIL" not in res.stdout
