# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow on mcn_10m for 2020 with the committed Daymet fixture, in the image.

Needs the drivers lane (eemt_workflow.drivers.monthly, eemt_workflow.twi) and its
fixture tests/fixtures/daymet/{var}_2020.nc and elevation.nc (the SDR-046 A reference
elevation); skipped until both are present (the
integrator runs it after the merge). It checks the plumbing only: exit 0 and exactly
the declared EEMT products. Numbers are the drivers lane's tests.
"""

from __future__ import annotations

import importlib.util
import subprocess
from pathlib import Path

import pytest

pytestmark = [pytest.mark.container, pytest.mark.grass, pytest.mark.slow]

REPO = Path(__file__).resolve().parents[2]
FIXTURE = REPO / "tests" / "fixtures" / "daymet"
VARS = ("prcp", "tmax", "tmin", "vp")
MONTHS = "jan feb mar apr may jun jul aug sep oct nov dec".split()


def test_eemt_2020_with_the_daymet_fixture(
    installed, dem: Path, tmp_path: Path
) -> None:
    for module in ("eemt_workflow.drivers", "eemt_workflow.twi"):
        if importlib.util.find_spec(module) is None:
            pytest.skip(f"{module} is not installed yet (drivers lane)")
    files = [f"{v}_2020.nc" for v in VARS] + ["elevation.nc"]
    missing = [f for f in files if not (FIXTURE / f).is_file()]
    if missing:
        pytest.skip(f"Daymet fixture files missing: {missing} in {FIXTURE}")
    out = tmp_path / "eemt"
    res = subprocess.run(
        ["eemt-workflow", "eemt", "--dem", str(dem), "--output", str(out)]
        + ["--start-year", "2020", "--end-year", "2020", "--daymet-dir", str(FIXTURE)]
        + ["--num-threads", "8"],
        capture_output=True,
        text=True,
        timeout=3600,
    )
    assert res.returncode == 0, res.stdout[-3000:] + res.stderr[-3000:]
    products = {p.name for p in (out / "eemt").iterdir()}
    assert products == {
        f"{p}_{m}_2020.tif" for p in ("EEMT_Trad", "EEMT_Topo") for m in MONTHS
    }
    assert (out / "terrain" / "twi.tif").is_file()
    # total, hours, beam, diffuse over the Daymet leap table
    assert len(list((out / "global" / "monthly_leap").iterdir())) == 48
