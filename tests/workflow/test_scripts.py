# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The script CLIs scripts/eemt_smoke_test.py, scripts/seaz_eemt_streaming.py and
pinaleno/scripts/eemt_pinaleno_year.py: thin command lines over
``eemt_workflow.drivers.run_year``.

Run on a 40 x 50 crop of sol/examples/mcn_10m.tif with the committed Daymet fixture
(2020), a synthetic solar directory and a given TWI (no GRASS needed). Needs the GDAL
bindings and netCDF4 (workflow image).
"""

from __future__ import annotations

import importlib.util
import json
import re
from pathlib import Path
from types import ModuleType

import numpy as np
import pytest

pytest.importorskip("osgeo.gdal")
pytest.importorskip("netCDF4")
pytestmark = pytest.mark.gdal

from eemt_core.aggregate import monthly_sum  # noqa: E402
from eemt_core.calendar import is_leap_year  # noqa: E402
from eemt_workflow import layout  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402


def _solar_month(root: Path, kind: str, year: int, month: int) -> Path:
    """Monthly solar sum in the layout table (leap years: monthly_leap)."""
    return Path(root) / layout.solar_monthly(kind, month, leap=bool(is_leap_year(year)))


def _solar_day(root: Path, kind: str, day: int) -> Path:
    return Path(root) / layout.solar_daily(kind, day)


REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
FIX = REPO / "tests" / "fixtures" / "daymet"
SCRIPTS = {
    "smoke": REPO / "scripts" / "eemt_smoke_test.py",
    "seaz": REPO / "scripts" / "seaz_eemt_streaming.py",
    "pinaleno": REPO / "pinaleno" / "scripts" / "eemt_pinaleno_year.py",
}


def _load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"cli_{name}", SCRIPTS[name])
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def inputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    tmp = tmp_path_factory.mktemp("cli")
    dem, g = R.read(MCN)
    r0, c0 = 80, 90
    sub = dem[r0 : r0 + 40, c0 : c0 + 50]
    x0, dx, _, y0, _, dy = g.transform
    gs = R.Grid((x0 + c0 * dx, dx, 0.0, y0 + r0 * dy, 0.0, dy), sub.shape, g.crs_wkt)
    R.write(tmp / "dem.tif", sub, gs)
    rr, cc = np.mgrid[0:40, 0:50].astype(np.float64)
    doy = np.arange(1, 366, dtype=np.float64)[:, None, None]
    flat = 4500.0 + 3000.0 * np.sin(2 * np.pi * (doy - 80) / 365) + 0.0 * rr
    topo = flat * (0.8 + 0.4 * cc / 49.0) * (1.0 - 0.1 * rr / 39.0)
    # pipeline layout: S_topo = beam_sun + diff_sun (SDR-009 A)
    parts = {"beam": 0.8 * topo, "diffuse": 0.2 * topo}
    solar = tmp / "solar"
    for kind, a in parts.items():
        for d in range(1, 366):
            R.write(_solar_day(solar, kind, d), a[d - 1], gs)
        for m in range(1, 13):
            R.write(
                _solar_month(solar, kind, 2020, m),
                monthly_sum(2, a.astype(np.float32), m),
                gs,
            )
    for m in range(1, 13):
        R.write(
            _solar_month(solar, "flat", 2020, m),
            monthly_sum(2, flat.astype(np.float32), m),
            gs,
        )
    R.write(tmp / "twi.tif", 4.0 + 6.0 * ((rr * 7 + cc * 3) % 11) / 10.0, gs)
    return {"dem": tmp / "dem.tif", "solar": solar, "twi": tmp / "twi.tif", "tmp": tmp}


def _args(inp: dict[str, Path], out: Path, *extra: str) -> list[str]:
    return [
        "--dem",
        str(inp["dem"]),
        "--solar-dir",
        str(inp["solar"]),
        "--daymet-dir",
        str(FIX),
        "--output-dir",
        str(out),
        "--year",
        "2020",
        "--twi",
        str(inp["twi"]),
        "--quiet",
        *extra,
    ]


DEFAULT_MODE = {"smoke": "monthly", "seaz": "daily", "pinaleno": "daily"}


@pytest.mark.parametrize("name", sorted(SCRIPTS))
def test_script_is_thin_and_portable(name: str) -> None:
    """F-C-163, F-C-164, F-C-165, F-C-167, F-C-200, F-C-201, F-C-216, F-C-217, F-C-237:
    no absolute user or data paths, no sys.path manipulation, no formula or constant,
    no "Lean 4 verified" or "line-by-line port" claims; the script is a command line
    over eemt_workflow.drivers."""
    text = SCRIPTS[name].read_text()
    assert "/home/" not in text and "/opt/tswetnam" not in text
    assert "sys.path" not in text
    assert "from eemt_workflow.drivers import cli_main" in text
    assert not re.search(r"np\.(exp|log|where)|\*\*|0\.6108|4185|22e6|0\.00649", text)
    assert "Lean 4" not in text and "reemt.sh line" not in text
    assert len(text.splitlines()) < 60


@pytest.mark.parametrize("name", sorted(SCRIPTS))
def test_script_runs_standalone(
    inputs: dict[str, Path], tmp_path: Path, name: str
) -> None:
    """The script runs on its own with explicit paths and writes one year (F-C-201:
    per-year CSV name, no shared monthly_stats.csv overwritten by other years)."""
    out = tmp_path / name
    assert _load(name).main(_args(inputs, out)) == 0
    prov = json.loads((out / "eemt_provenance_2020.json").read_text())
    assert prov["mode"] == DEFAULT_MODE[name] and prov["status"] == "complete"
    assert (out / "monthly_stats_2020.csv").exists()
    assert not (out / "monthly_stats.csv").exists()


def test_daily_scripts_agree(inputs: dict[str, Path], tmp_path: Path) -> None:
    """F-C-226, F-C-232, F-C-248, F-C-174, F-C-219 (SDR-055 A, SDR-008 A): the SEAZ
    and Pinaleno scripts are the same daily driver, so identical inputs give identical
    products (the Pinaleno PET constant 1.0 and the precipitation hybrid are gone)."""
    if not {"seaz", "pinaleno"} <= set(SCRIPTS):
        pytest.skip("both daily scripts needed")
    a, b = tmp_path / "seaz", tmp_path / "pin"
    assert _load("seaz").main(_args(inputs, a)) == 0
    assert _load("pinaleno").main(_args(inputs, b)) == 0
    for k in ("EEMT_Trad", "EEMT_Topo"):
        for mon in ("feb", "jul"):
            va, _ = R.read(a / "eemt" / f"{k}_{mon}_2020.tif")
            vb, _ = R.read(b / "eemt" / f"{k}_{mon}_2020.tif")
            np.testing.assert_array_equal(va, vb)
