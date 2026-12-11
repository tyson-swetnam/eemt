# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Full-year solar pipeline on sol/examples/mcn_10m.tif inside the workflow image,
checked against an independent oracle.

The pipeline runs once (module fixture) through ``eemt-workflow solar
--step-minutes 15``. The oracle runs ``r.sun`` itself, in its own temporary GRASS
project, for days 1, 151 and 172 with the same parameters (step 0.25 h, Linke 1.9,
albedo 0.2) and its own ``r.slope.aspect``; the flat oracle uses r.sun's constant
``slope_value=0 aspect_value=0`` instead of the pipeline's mask raster. Values are
compared at named pixels (row, col), so a flipped, mirrored or transposed raster
fails. The May sum is compared with the numpy sum of its 31 daily files, which proves
day 151 is in it. The beam and diffuse rasters (S_topo of SDR-009 A is their sum)
are compared with the oracle's beam_rad and diff_rad, and beam + diffuse + the
oracle's refl_rad must give the pipeline's glob_rad.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import numpy as np
import pytest

pytestmark = [pytest.mark.container, pytest.mark.grass, pytest.mark.slow]

#: (row, col) probes on mcn_10m (228 x 211 cells, EPSG:26913) with r.slope.aspect
#: slope/aspect (aspect counter-clockwise from East) from the pipeline's own prep:
PROBES = {
    "south_facing": (131, 83),  # aspect ~270 (south), slope > 20 deg
    "north_facing": (91, 22),  # aspect ~90 (north), slope > 20 deg
    "east_facing": (75, 97),  # aspect ~0 (east)
    "west_facing": (106, 116),  # aspect ~180 (west)
    "centre": (105, 114),
    "upper_left": (30, 40),
    "lower_right": (180, 200),
}
ORACLE_DAYS = (1, 151, 172)
STEP_MINUTES = 15
LINKE = 1.9
ALBEDO = 0.2

ORACLE_SH = r"""
set -euo pipefail
dem="$1"; out="$2"; step="$3"; linke="$4"; albedo="$5"; shift 5
export GRASS_OVERWRITE=1
r.in.gdal --quiet input="$dem" output=dem
g.region raster=dem
r.slope.aspect elevation=dem slope=slope aspect=aspect
for day in "$@"; do
    r.sun elevation=dem slope=slope aspect=aspect day="$day" step="$step" \
        linke_value="$linke" albedo_value="$albedo" nprocs=1 \
        glob_rad="g$day" insol_time="h$day" beam_rad="b$day" diff_rad="d$day" \
        refl_rad="r$day"
    r.sun -p elevation=dem slope_value=0 aspect_value=0 day="$day" step="$step" \
        linke_value="$linke" albedo_value="$albedo" nprocs=1 glob_rad="f$day"
    for m in "g$day" "h$day" "b$day" "d$day" "r$day" "f$day"; do
        r.out.gdal -c --quiet input="$m" output="$out/$m.tif" format=GTiff
    done
done
"""


def read(path: Path) -> np.ndarray:
    from osgeo import gdal

    gdal.UseExceptions()
    return gdal.Open(str(path)).ReadAsArray().astype("float64")


@pytest.fixture(scope="module")
def run(installed, dem: Path, tmp_path_factory) -> tuple[Path, int, str]:
    """One full-year run; paths contain spaces and shell characters (F-C-021)."""
    base = tmp_path_factory.mktemp("solar")
    src = base / "in put;x" / "mcn 10m.TIF"
    src.parent.mkdir()
    shutil.copyfile(dem, src)
    out = base / "out dir"
    threads = str(min(8, os.cpu_count() or 1))
    res = subprocess.run(
        ["eemt-workflow", "solar", "--dem", str(src), "--output", str(out)]
        + ["--step-minutes", str(STEP_MINUTES), "--num-threads", threads],
        capture_output=True,
        text=True,
        timeout=3600,
    )
    (base / "run.log").write_text(res.stdout + res.stderr)
    return out, res.returncode, res.stdout


@pytest.fixture(scope="module")
def oracle(installed, dem: Path, tmp_path_factory) -> Path:
    out = tmp_path_factory.mktemp("oracle")
    script = out / "oracle.sh"
    script.write_text(ORACLE_SH)
    step_hours = STEP_MINUTES / 60.0
    subprocess.run(
        ["grass", "--tmp-project", str(dem), "--exec", "bash", str(script), str(dem)]
        + [str(out), repr(step_hours), repr(LINKE), repr(ALBEDO)]
        + [str(d) for d in ORACLE_DAYS],
        check=True,
        timeout=1800,
    )
    return out


@pytest.mark.fullyear
def test_exit_status_and_progress(run) -> None:
    out, rc, stdout = run
    assert rc == 0, (out.parent / "run.log").read_text()[-4000:]
    events = [
        json.loads(line.split(" ", 1)[1])
        for line in stdout.splitlines()
        if line.startswith("::eemt-progress::")
    ]
    last = events[-1]
    assert last["stage"] == "makeflow" and last["done"] == last["total"]


@pytest.mark.fullyear
def test_declared_products_and_nothing_else(run) -> None:
    """365 daily x (total, hours, beam, diffuse, flat) and 12 monthly x 5; internal
    files under _workflow/ only (F-C-022)."""
    out, rc, _ = run
    assert rc == 0
    assert sorted(p.name for p in out.iterdir()) == sorted(
        ["_workflow", "eemt-provenance.json", "flat", "global"]
    )
    kinds = ("total", "hours", "beam", "diff")
    daily = {p.name for p in (out / "global" / "daily").iterdir()}
    assert daily == {f"{k}_sun_day_{d}.tif" for k in kinds for d in range(1, 366)}
    flat = {p.name for p in (out / "flat" / "daily").iterdir()}
    assert flat == {f"flat_total_sun_day_{d}.tif" for d in range(1, 366)}
    months = ("jan feb mar apr may jun jul aug sep oct nov dec").split()
    monthly = {p.name for p in (out / "global" / "monthly").iterdir()}
    assert monthly == {f"{k}_sun_{m}_sum.tif" for k in kinds for m in months}
    flat_monthly = {p.name for p in (out / "flat" / "monthly").iterdir()}
    assert flat_monthly == {f"flat_total_sun_{m}_sum.tif" for m in months}
    sidecar = json.loads((out / "eemt-provenance.json").read_text())
    assert sidecar["status"] == "complete"
    assert sidecar["parameters"]["step_hours"] == 0.25
    assert sidecar["parameters"]["linke"] == LINKE


@pytest.mark.fullyear
@pytest.mark.parametrize("day", ORACLE_DAYS)
def test_daily_rasters_equal_the_oracle_at_named_pixels(run, oracle, dem, day) -> None:
    out, rc, _ = run
    assert rc == 0
    z = read(dem)
    pairs = [
        (out / "global" / "daily" / f"total_sun_day_{day}.tif", oracle / f"g{day}.tif"),
        (out / "global" / "daily" / f"hours_sun_day_{day}.tif", oracle / f"h{day}.tif"),
        (out / "global" / "daily" / f"beam_sun_day_{day}.tif", oracle / f"b{day}.tif"),
        (out / "global" / "daily" / f"diff_sun_day_{day}.tif", oracle / f"d{day}.tif"),
        (
            out / "flat" / "daily" / f"flat_total_sun_day_{day}.tif",
            oracle / f"f{day}.tif",
        ),
    ]
    for got_path, want_path in pairs:
        got, want = read(got_path), read(want_path)
        assert got.shape == want.shape == z.shape
        for name, (r, c) in PROBES.items():
            assert np.isfinite(z[r, c]), name
            assert np.isfinite(want[r, c]) and want[r, c] >= 0, (name, want_path.name)
            assert got[r, c] == pytest.approx(want[r, c], rel=1e-6, abs=1e-6), (
                name,
                got_path.name,
            )


@pytest.mark.fullyear
@pytest.mark.parametrize("day", ORACLE_DAYS)
def test_global_is_beam_plus_diffuse_plus_reflected(run, oracle, day) -> None:
    """SDR-009 A takes S_topo = beam + diffuse, without r.sun's ground-reflected
    part: the pipeline's total minus its beam and diffuse is the oracle's refl_rad,
    which is positive on slopes (so total_sun is not S_topo)."""
    out, rc, _ = run
    assert rc == 0
    daily = out / "global" / "daily"
    total = read(daily / f"total_sun_day_{day}.tif")
    beam = read(daily / f"beam_sun_day_{day}.tif")
    diffuse = read(daily / f"diff_sun_day_{day}.tif")
    refl = read(oracle / f"r{day}.tif")
    for name, (r, c) in PROBES.items():
        assert beam[r, c] + diffuse[r, c] + refl[r, c] == pytest.approx(
            total[r, c], rel=1e-5
        ), name
    r, c = PROBES["south_facing"]
    assert refl[r, c] > 0
    assert beam[r, c] + diffuse[r, c] < total[r, c]


@pytest.mark.fullyear
def test_physical_expectations(run) -> None:
    """Independent of the code: on 1 January at 35.8 N a steep south-facing slope
    receives more than a steep north-facing one; the flat run is unshaded."""
    out, rc, _ = run
    assert rc == 0
    jan1 = read(out / "global" / "daily" / "total_sun_day_1.tif")
    south, north = PROBES["south_facing"], PROBES["north_facing"]
    assert jan1[south] > 1.5 * jan1[north]
    flat = read(out / "flat" / "daily" / "flat_total_sun_day_172.tif")
    assert np.nanmin(flat) > 0


@pytest.mark.fullyear
def test_may_sum_includes_day_151(run) -> None:
    """F-C-002 (SDR-018 A): the May sum is the sum of days 121..151."""
    out, rc, _ = run
    assert rc == 0
    may = read(out / "global" / "monthly" / "total_sun_may_sum.tif")
    days = [
        read(out / "global" / "daily" / f"total_sun_day_{d}.tif")
        for d in range(121, 152)
    ]
    expected = np.sum(days, axis=0)
    without_151 = np.sum(days[:-1], axis=0)
    for name, (r, c) in PROBES.items():
        assert may[r, c] == pytest.approx(expected[r, c], rel=1e-5), name
        assert may[r, c] != pytest.approx(without_151[r, c], rel=1e-5), name
    flat_may = read(out / "flat" / "monthly" / "flat_total_sun_may_sum.tif")
    flat_days = [
        read(out / "flat" / "daily" / f"flat_total_sun_day_{d}.tif")
        for d in range(121, 152)
    ]
    r, c = PROBES["centre"]
    assert flat_may[r, c] == pytest.approx(np.sum(flat_days, axis=0)[r, c], rel=1e-5)
    for kind in ("beam", "diff"):
        got = read(out / "global" / "monthly" / f"{kind}_sun_may_sum.tif")
        want = np.sum(
            [
                read(out / "global" / "daily" / f"{kind}_sun_day_{d}.tif")
                for d in range(121, 152)
            ],
            axis=0,
        )
        for name, (r, c) in PROBES.items():
            assert got[r, c] == pytest.approx(want[r, c], rel=1e-5), (kind, name)


@pytest.mark.fullyear
def test_rerun_resumes_and_other_parameters_are_refused(run, dem) -> None:
    out, rc, _ = run
    assert rc == 0
    src = next((out.parent / "in put;x").iterdir())
    same = subprocess.run(
        ["eemt-workflow", "solar", "--dem", str(src), "--output", str(out)]
        + ["--step-minutes", str(STEP_MINUTES)],
        capture_output=True,
        text=True,
        timeout=600,
    )
    assert same.returncode == 0, same.stderr
    other = subprocess.run(
        ["eemt-workflow", "solar", "--dem", str(src), "--output", str(out)]
        + ["--step-minutes", "3"],
        capture_output=True,
        text=True,
        timeout=600,
    )
    assert other.returncode == 2
    assert "refusing" in other.stderr
