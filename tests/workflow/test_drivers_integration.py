# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Integration: ``drivers.monthly`` and ``drivers.daily_streaming`` from files.

Inputs: ``sol/examples/mcn_10m.tif`` (USGS 3DEP), the committed Daymet fixture (2020,
7 x 7 cells), a synthetic solar directory in the pipeline layout (July 2020; values vary
across rows and columns differently, so a flipped, mirrored or transposed raster fails)
and the SDR-016 A TWI from GRASS (marker ``grass``: run inside the workflow image with
``PYTHONPATH=src``).

The oracle is independent of the driver's I/O, calendar and resampling: at named probe
pixels the test reads the inputs straight from the files (GDAL ``ReadAsArray`` for the
rasters, netCDF4 for Daymet), aggregates July 2020 by hand (Daymet leap calendar: days
183..213), resamples Daymet with bilinear weights composed from the pixel centre's LCC
position, and applies the core functions by hand (``test_drivers.hand_period``).
"""

from __future__ import annotations

import math
import shutil
import sys
from pathlib import Path

import numpy as np
import pytest

gdal = pytest.importorskip("osgeo.gdal")
osr = pytest.importorskip("osgeo.osr")
netCDF4 = pytest.importorskip("netCDF4")

from eemt_core.calendar import is_leap_year  # noqa: E402
from eemt_workflow import drivers as DR  # noqa: E402
from eemt_workflow import layout  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402
from eemt_workflow import twi as T  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_drivers as TD  # noqa: E402


def _solar_month(root: Path, kind: str, year: int, month: int) -> Path:
    """Monthly solar sum in the layout table (leap years: monthly_leap)."""
    return Path(root) / layout.solar_monthly(kind, month, leap=bool(is_leap_year(year)))


def _solar_day(root: Path, kind: str, day: int) -> Path:
    return Path(root) / layout.solar_daily(kind, day)


REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
FIX = REPO / "tests" / "fixtures" / "daymet"
JULY = range(183, 214)  # Daymet 2020 (leap: Feb 29 kept)
PROBES = [(20, 30), (100, 200), (190, 15), (60, 150), (150, 110)]

pytestmark = [
    pytest.mark.grass,
    pytest.mark.skipif(shutil.which("grass") is None, reason="no GRASS"),
    pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing"),
]


def _flat(d: int, rows: np.ndarray) -> np.ndarray:
    return 7000.0 + 5.0 * (d - 183) + 0.5 * rows


@pytest.fixture(scope="module")
def run(tmp_path_factory: pytest.TempPathFactory) -> dict[str, object]:
    tmp = tmp_path_factory.mktemp("drivers")
    grid = R.info(MCN)
    rr, cc = np.mgrid[0 : grid.rows, 0 : grid.cols].astype(np.float64)
    solar = tmp / "solar"
    # Pipeline layout: S_topo = beam_sun + diff_sun (SDR-009 A); total_sun is r.sun
    # glob_rad (adds a reflected part) and must not be read as S_topo.
    sums = {k: np.zeros(grid.shape) for k in ("beam", "diffuse", "total", "flat")}
    for d in JULY:
        flat = _flat(d, rr)
        # the terrain/flat ratio varies by day and cell (as r.sun's does), so the
        # month's S_i (SDR-009 A) differs from every day's ratio
        topo = (
            flat
            * (0.7 + 0.6 * cc / 227.0)
            * (1.0 + 0.2 * rr / 210.0)
            * (1.0 + 0.25 * np.sin(0.9 * (d - 183) + cc / 60.0))
        )
        diffuse = topo * (0.15 + 0.1 * rr / 210.0)
        day = {
            "beam": topo - diffuse,
            "diffuse": diffuse,
            "total": topo + 0.03 * flat * (1.0 + cc / 227.0),
            "flat": flat,
        }
        for kind, a in day.items():
            R.write(_solar_day(solar, kind, d), a, grid)
            sums[kind] += a.astype(np.float32)
    for kind, a in sums.items():
        R.write(_solar_month(solar, kind, 2020, 7), a, grid)
    twi = T.compute_twi(MCN, tmp / "twi.tif")
    products = tuple(k for k in DR.PRODUCTS if k != "PPT") + ("PPT",)
    monthly = DR.monthly(
        dem=MCN,
        solar_dir=solar,
        daymet_dir=FIX,
        out_dir=tmp / "monthly",
        year=2020,
        month=7,
        twi=twi,
        products=products,
    )
    seen: list[int] = []
    daily = DR.daily_streaming(
        dem=MCN,
        solar_dir=solar,
        daymet_dir=FIX,
        out_dir=tmp / "daily",
        year=2020,
        months=[7],
        twi=twi,
        products=products,
        on_month=lambda m, a: seen.append(m),
    )
    return {
        "tmp": tmp,
        "solar": solar,
        "twi": twi,
        "monthly": monthly,
        "daily": daily,
        "seen": seen,
        "grid": grid,
    }


def _pixel(path: Path, r: int, c: int) -> float:
    ds = gdal.Open(str(path))
    return float(ds.GetRasterBand(1).ReadAsArray(c, r, 1, 1)[0, 0])


def _s_topo_month(run: dict, r: int, c: int) -> float:
    """S_topo of July 2020 at (r, c): beam_sun + diff_sun monthly sums (SDR-009 A)."""
    return sum(
        _pixel(_solar_month(run["solar"], k, 2020, 7), r, c)
        for k in ("beam", "diffuse")
    )


def _lcc_and_lat(grid: R.Grid, r: int, c: int) -> tuple[float, float, float]:
    src = osr.SpatialReference(wkt=grid.crs_wkt)
    lcc = osr.SpatialReference()
    lcc.SetFromUserInput(
        "+proj=lcc +lat_1=25 +lat_2=60 +lat_0=42.5 +lon_0=-100 "
        "+x_0=0 +y_0=0 +datum=WGS84 +units=m +no_defs"
    )
    geo = src.CloneGeogCS()
    for s in (src, lcc, geo):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    x0, dx, _, y0, _, dy = grid.transform
    px, py = x0 + dx * (c + 0.5), y0 + dy * (r + 0.5)
    lx, ly, _ = osr.CoordinateTransformation(src, lcc).TransformPoint(px, py)
    _, lat, _ = osr.CoordinateTransformation(src, geo).TransformPoint(px, py)
    return lx, ly, lat


def _nc(var: str) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    with netCDF4.Dataset(
        FIX / ("elevation.nc" if var == "elevation" else f"{var}_2020.nc")
    ) as nc:
        v = np.ma.filled(nc.variables[var][:].astype(np.float64), np.nan)
        return v, np.asarray(nc.variables["x"][:]), np.asarray(nc.variables["y"][:])


def _bilinear(
    field: np.ndarray, x: np.ndarray, y: np.ndarray, lx: float, ly: float
) -> float:
    fx, fy = (lx - x[0]) / 1000.0, (y[0] - ly) / 1000.0
    i, j = int(math.floor(fx)), int(math.floor(fy))
    wx, wy = fx - i, fy - j
    return float(
        (1 - wx) * (1 - wy) * field[j, i]
        + wx * (1 - wy) * field[j, i + 1]
        + (1 - wx) * wy * field[j + 1, i]
        + wx * wy * field[j + 1, i + 1]
    )


def _static(run: dict, r: int, c: int) -> dict[str, float]:
    grid = run["grid"]
    ds = gdal.Open(str(MCN))
    w = ds.GetRasterBand(1).ReadAsArray(c - 1, r - 1, 3, 3).astype(np.float64)
    p = ((w[0, 2] + 2 * w[1, 2] + w[2, 2]) - (w[0, 0] + 2 * w[1, 0] + w[2, 0])) / (
        8 * grid.dx
    )
    q = ((w[0, 0] + 2 * w[0, 1] + w[0, 2]) - (w[2, 0] + 2 * w[2, 1] + w[2, 2])) / (
        8 * grid.dy
    )
    dem = ds.GetRasterBand(1).ReadAsArray().astype(np.float64)
    tds = gdal.Open(str(run["twi"]))
    twi = tds.GetRasterBand(1).ReadAsArray().astype(np.float64)
    twi[twi == -9999.0] = np.nan
    ok = np.isfinite(dem) & (dem > 0) & np.isfinite(twi)
    lx, ly, lat = _lcc_and_lat(grid, r, c)
    e, x, y = _nc("elevation")
    return {
        "z": float(w[1, 1]),
        "zref": _bilinear(e, x, y, lx, ly),
        "lat": lat,
        "lx": lx,
        "ly": ly,
        "northness_n": -q / math.sqrt(1 + p * p + q * q),
        "alpha": max(0.0, twi[r, c]) / float(np.mean(np.maximum(0, twi[ok]))),
    }


@pytest.mark.parametrize("probe", PROBES)
def test_monthly_july_matches_independent_oracle(run: dict, probe: tuple[int, int]):
    r, c = probe
    s = _static(run, r, c)
    days = slice(JULY.start - 1, JULY.stop - 1)
    clim = {}
    for var in ("tmin", "tmax", "prcp", "vp"):
        v, x, y = _nc(var)
        agg = v[days].sum(axis=0) if var == "prcp" else v[days].mean(axis=0)
        clim[var] = _bilinear(agg, x, y, s["lx"], s["ly"])
    s_topo = _s_topo_month(run, r, c)
    s_flat = _pixel(_solar_month(run["solar"], "flat", 2020, 7), r, c)
    h = sum(TD.day_length_by_hand(s["lat"], d) for d in JULY) / 31.0
    want = TD.hand_period(
        n_days=31.0,
        h=h,
        z=s["z"],
        zref=s["zref"],
        tmin=clim["tmin"],
        tmax=clim["tmax"],
        prcp=clim["prcp"],
        vp_pa=clim["vp"],
        s_topo_wh=s_topo,
        s_i=s_topo / s_flat,
        northness_n=s["northness_n"],
        alpha=s["alpha"],
    )
    for k, v in want.items():
        got = _pixel(run["monthly"][k], r, c)
        assert got == pytest.approx(v, rel=5e-6, abs=1e-6), (k, probe)


@pytest.mark.parametrize("probe", PROBES[:3])
def test_daily_july_matches_independent_oracle(run: dict, probe: tuple[int, int]):
    r, c = probe
    s = _static(run, r, c)
    s_i = _s_topo_month(run, r, c) / _pixel(
        _solar_month(run["solar"], "flat", 2020, 7), r, c
    )
    fields = {var: _nc(var) for var in ("tmin", "tmax", "prcp", "vp")}
    acc: dict[str, float] = {}
    for d in JULY:
        clim = {
            var: _bilinear(v[d - 1], x, y, s["lx"], s["ly"])
            for var, (v, x, y) in fields.items()
        }
        one = TD.hand_period(
            n_days=1.0,
            h=TD.day_length_by_hand(s["lat"], d),
            z=s["z"],
            zref=s["zref"],
            tmin=clim["tmin"],
            tmax=clim["tmax"],
            prcp=clim["prcp"],
            vp_pa=clim["vp"],
            s_topo_wh=_pixel(_solar_day(run["solar"], "beam", d), r, c)
            + _pixel(_solar_day(run["solar"], "diffuse", d), r, c),
            s_i=s_i,
            northness_n=s["northness_n"],
            alpha=s["alpha"],
        )
        for k, v in one.items():
            acc[k] = acc.get(k, 0.0) + v
    for k in ("T_mean_loc", "T_mean_topo"):
        acc[k] /= 31.0
    for k, v in acc.items():
        got = _pixel(run["daily"][f"{k}_jul"], r, c)
        assert got == pytest.approx(v, rel=5e-6, abs=1e-6), (k, probe)
    assert run["seen"] == [7]


def test_glob_rad_is_not_s_topo(run: dict) -> None:
    """SDR-009 A: total_sun (r.sun glob_rad) in the solar tree differs from beam +
    diffuse; the driver's S_i is the beam + diffuse ratio (T_topo - T_loc =
    (S_i - 1/S_i)/2), and glob_rad would give another value at every probe."""
    for r, c in PROBES:
        flat = _pixel(_solar_month(run["solar"], "flat", 2020, 7), r, c)
        glob = _pixel(_solar_month(run["solar"], "total", 2020, 7), r, c)
        s_i = _s_topo_month(run, r, c) / flat
        got = _pixel(run["monthly"]["T_mean_topo"], r, c) - _pixel(
            run["monthly"]["T_mean_loc"], r, c
        )
        assert got == pytest.approx((s_i - 1 / s_i) / 2, rel=1e-4, abs=1e-5)
        s_glob = glob / flat
        assert abs(got - (s_glob - 1 / s_glob) / 2) > 1e-3


def test_outputs_are_float32_lzw_with_nodata(run: dict) -> None:
    path = run["monthly"]["EEMT_Topo"]
    assert path.name == "EEMT_Topo_jul_2020.tif"
    ds = gdal.Open(str(path))
    b = ds.GetRasterBand(1)
    assert b.DataType == gdal.GDT_Float32 and b.GetNoDataValue() == -9999.0
    v, g = R.read(path)
    dem, _ = R.read(MCN)
    assert np.isnan(v[np.isnan(dem)]).all()
    assert g == run["grid"]
    # z_ref is the Daymet cell elevation everywhere: no partial-block NaN inside the
    # DEM (F-C-140), EEMT_Trad finite on every valid DEM cell
    trad, _ = R.read(run["monthly"]["EEMT_Trad"])
    assert np.isfinite(trad[np.isfinite(dem)]).all()
