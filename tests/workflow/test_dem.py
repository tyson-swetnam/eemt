# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.dem: declination and day length (SDR-028 A), latitude of DEM cells,
1 km block averages and the reference elevation (SDR-046 A)."""

from __future__ import annotations

import json
import math
import shutil
import struct
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("osgeo.gdal")
pytest.importorskip("netCDF4")

from eemt_workflow import daymet as D  # noqa: E402
from eemt_workflow import dem as M  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
FIX = REPO / "tests" / "fixtures" / "daymet"
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"


def _vectors(row: str) -> list[tuple[float, float, dict]]:
    data = json.loads((REPO / "equations" / "refvec" / "solar.json").read_text())
    (e,) = [x for x in data["equations"] if x["id"] == row]

    def f(c: dict) -> float:
        return struct.unpack(">d", bytes.fromhex(c["bits"][2:]))[0]

    (iname,) = e["inputs"]
    (oname,) = e["outputs"]
    return [(f(c["in"][iname]), f(c["out"][oname]), e["tolerance"]) for c in e["cases"]]


@pytest.mark.parametrize(
    "row,fn", [("solar.day_angle", M.day_angle), ("solar.declination", M.declination)]
)
def test_against_lean_vectors(row: str, fn) -> None:
    cases = _vectors(row)
    assert cases
    for x, want, tol in cases:
        got = float(fn(x))
        assert abs(got - want) <= tol["abs"] + tol["rel"] * abs(want), (row, x)
    xs = np.array([c[0] for c in cases])
    np.testing.assert_allclose(fn(xs), [c[1] for c in cases], rtol=1e-12, atol=1e-12)


def test_registry_rows_are_marked() -> None:
    assert "solar.day_angle" in M.day_angle.__eemt_equations__
    assert "solar.declination" in M.declination.__eemt_equations__


def test_monthly_daylight_hours_is_mean_of_daily_day_length() -> None:
    """June 2020 (Daymet leap calendar: Jan 31 + Feb 29 + ... + May 31 = 152, so June is
    days 153..182) at the latitude of mcn_10m; composed by hand from FAO-56 Eq. 34
    (``N = 24/pi acos(-tan(phi) tan(delta))``) with the r.sun declination."""
    lat = 35.802996
    phi = math.radians(lat)
    days = range(153, 183)
    want = (
        sum(
            24.0
            / math.pi
            * math.acos(
                -math.tan(phi)
                * math.tan(
                    math.asin(
                        0.3978
                        * math.sin(
                            2 * math.pi * d / 365.25
                            - 1.4
                            + 0.0355 * math.sin(2 * math.pi * d / 365.25 - 0.0489)
                        )
                    )
                )
            )
            for d in days
        )
        / 30.0
    )
    got = M.monthly_daylight_hours(np.array([[lat]]), 2020, 6)
    assert got.shape == (1, 1)
    assert got[0, 0] == pytest.approx(want, rel=1e-12)
    assert 14.0 < want < 14.6
    # non-leap 2019: June is days 152..181
    want19 = np.mean([float(M.daylight_hours(lat, d)) for d in range(152, 182)])
    assert M.monthly_daylight_hours(lat, 2019, 6) == pytest.approx(want19, rel=1e-12)


def test_monthly_daylight_hours_blocks_agree() -> None:
    lat = np.linspace(-60.0, 70.0, 37).reshape(1, 37)
    a = M.monthly_daylight_hours(lat, 2021, 12)
    b = M.monthly_daylight_hours(lat, 2021, 12, max_bytes=365 * 8 * 5)
    np.testing.assert_array_equal(a, b)
    assert np.all(np.diff(a[0]) < 0)  # December: shorter days further north


def test_daylight_hours_domain() -> None:
    with pytest.raises(ValueError):
        M.daylight_hours(35.0, 366)


@pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing")
def test_pixel_latitude_mcn() -> None:
    g = R.info(MCN)
    lat = M.pixel_latitude(g)
    assert lat.shape == g.shape
    # S1 grid.log: DEM centre lon/lat -106.624037 35.802996
    assert lat[105, 114] == pytest.approx(35.8030, abs=1e-3)
    assert lat[0, 114] > lat[210, 114]  # row 0 is north
    assert lat[0, 0] - lat[210, 0] == pytest.approx(2100.0 / 110950.0, rel=2e-2)


def _lcc_dem(win: D.Window, res: float, pad_cells: float = 0.0):
    x, y = D.cell_centres(win)
    x0 = x[0] - 500.0 - pad_cells * 1000.0
    y0 = y[0] + 500.0
    ncol = int(round((x[-1] + 500.0 - x0) / res))
    nrow = int(round((y0 - (y[-1] - 500.0)) / res))
    return R.Grid((x0, res, 0.0, y0, 0.0, -res), (nrow, ncol), D.lcc_wkt())


def test_block_average_on_aligned_dem() -> None:
    win = D.Window(100, 101, 200, 202)  # 2 x 3 cells
    g = _lcc_dem(win, 100.0)
    z = np.random.default_rng(5).normal(2000.0, 100.0, g.shape)
    z[3, 4] = np.nan
    vals, x, y = M.block_average(z, g, win)
    blocks = z.reshape(2, 10, 3, 10).transpose(0, 2, 1, 3).reshape(2, 3, 100)
    np.testing.assert_allclose(vals, np.nanmean(blocks, axis=2), rtol=1e-12)
    np.testing.assert_array_equal(x, D.cell_centres(win)[0])


def test_block_average_partial_and_uncovered_cells() -> None:
    """A DEM that covers the eastern half of the western cell's footprint and the
    western half of the next one: each averages the fine cells whose centres it holds;
    the cell two columns east has none and is NaN."""
    win = D.Window(100, 100, 200, 202)
    x, y = D.cell_centres(win)
    g = R.Grid((x[0], 100.0, 0.0, y[0] + 500.0, 0.0, -100.0), (10, 10), D.lcc_wkt())
    z = np.tile(np.arange(10, dtype=np.float64), (10, 1))  # covers x[0]..x[0]+1000
    vals, _, _ = M.block_average(z, g, win)
    assert vals[0, 0] == pytest.approx(np.mean(z[:, :5]))
    assert vals[0, 1] == pytest.approx(np.mean(z[:, 5:]))
    assert np.isnan(vals[0, 2])


def test_dem_1km_writes_daymet_grid(tmp_path: Path) -> None:
    win = D.Window(5669, 5675, 3982, 3988)
    g = _lcc_dem(win, 250.0)
    z = np.full(g.shape, 1234.0)
    R.write(tmp_path / "dem.tif", z, g)
    out = M.dem_1km(
        tmp_path / "dem.tif", FIX / "tmin_2020.nc", tmp_path / "dem_1km.tif"
    )
    v, g1 = R.read(out)
    assert v.shape == (7, 7) and np.all(v == 1234.0)
    assert g1.transform[0] == D.X0_M + 3982 * 1000.0 - 500.0
    assert g1.transform[3] == D.Y0_M - 5669 * 1000.0 + 500.0


@pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing")
def test_reference_elevation_daymet_and_fallback(tmp_path: Path) -> None:
    dem, g = R.read(MCN)
    z = M.reference_elevation(FIX, g)
    e, x, y = D.read_elevation(FIX)
    np.testing.assert_array_equal(z, D.to_grid(e, x, y, g))
    assert 2178.0 <= np.nanmin(z) and np.nanmax(z) <= 2655.0
    # no elevation.nc: an explicit error naming SDR-046, and the explicit fallback
    d = tmp_path / "daymet"
    d.mkdir()
    shutil.copy(FIX / "tmin_2020.nc", d / "tmin_2020.nc")
    with pytest.raises(FileNotFoundError, match="SDR-046"):
        M.reference_elevation(d, g)
    zb = M.reference_elevation(d, g, source="dem-block-mean", dem=dem)
    assert zb.shape == g.shape
    inside = np.isfinite(zb)
    assert inside[105, 114]
    assert abs(np.nanmean(zb) - np.nanmean(dem)) < 100.0
    with pytest.raises(ValueError):
        M.reference_elevation(d, g, source="dem-block-mean")
    with pytest.raises(ValueError):
        M.reference_elevation(d, g, source="median")
