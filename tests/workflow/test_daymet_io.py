# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.daymet files, windows, monthly aggregation, resampling and fetch.

The committed fixture (tests/fixtures/daymet/) is the Daymet V4 R1 single-pixel capture
of 2020 over the 7 x 7 cells around sol/examples/mcn_10m.tif. Needs netCDF4 and the GDAL
bindings (workflow image); skipped elsewhere. The live single-pixel check runs only with
EEMT_LIVE_DAYMET=1.
"""

from __future__ import annotations

import os
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("netCDF4")
pytest.importorskip("osgeo.gdal")
pytestmark = pytest.mark.gdal

from eemt_core.aggregate import monthly_mean, monthly_sum  # noqa: E402
from eemt_workflow import daymet as D  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
FIX = REPO / "tests" / "fixtures" / "daymet"
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
FIX_WIN = D.Window(5669, 5675, 3982, 3988)


# --------------------------------------------------------------------- projection


@pytest.mark.parametrize(
    ("x", "y", "lon", "lat"),
    [
        # S1 grid.log: centre of col 3985, row 5672 and two neighbours (PROJ inverse)
        (-575250.0, -688000.0, -106.626365, 35.805702),
        (-574250.0, -688000.0, -106.614894, 35.806446),
        (-575250.0, -687000.0, -106.627278, 35.815046),
    ],
)
def test_lcc_inverse_matches_proj(x: float, y: float, lon: float, lat: float) -> None:
    glon, glat = D.lcc_inverse(x, y)
    assert glon == pytest.approx(lon, abs=2e-6)
    assert glat == pytest.approx(lat, abs=2e-6)


def test_lcc_inverse_roundtrip_over_domain() -> None:
    rng = np.random.default_rng(3)
    lon = rng.uniform(-170.0, -50.0, 500)
    lat = rng.uniform(14.0, 80.0, 500)
    x, y = D.lcc_forward(lon, lat)
    lon2, lat2 = D.lcc_inverse(x, y)
    x2, y2 = D.lcc_forward(lon2, lat2)
    assert np.max(np.hypot(x2 - x, y2 - y)) < 1e-3


# ------------------------------------------------------------------------- windows


def test_window_for_bbox_lcc_footprints() -> None:
    cx, cy = -575250.0, -688000.0  # col 3985, row 5672
    assert D.window_for_bbox_lcc((cx - 10, cy - 10, cx + 10, cy + 10)) == (
        5672,
        5672,
        3985,
        3985,
    )
    # box edge exactly on a footprint edge: the touching neighbour is not included
    assert D.window_for_bbox_lcc((cx - 500, cy - 500, cx + 500, cy + 500)) == (
        5672,
        5672,
        3985,
        3985,
    )
    assert D.window_for_bbox_lcc((cx - 501, cy - 10, cx + 10, cy + 501)) == (
        5671,
        5672,
        3984,
        3985,
    )
    with pytest.raises(ValueError):
        D.window_for_bbox_lcc((1.0, 0.0, 0.0, 1.0))


@pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing")
def test_window_for_mcn_is_the_fixture_window() -> None:
    """S1 grid.log: the DEM intersects cols 3984..3986, rows 5671..5673; with a 2-cell
    buffer that is the 7 x 7 fixture."""
    g = R.info(MCN)
    assert D.window_for_grid(g, buffer=0) == (5671, 5673, 3984, 3986)
    assert D.window_for_grid(g) == FIX_WIN


# --------------------------------------------------------------------------- files


def test_fixture_reads_back() -> None:
    d = D.read(FIX / "tmin_2020.nc")
    assert d.var == "tmin" and d.year == 2020
    assert d.values.shape == (365, 7, 7)
    x, y = D.cell_centres(FIX_WIN)
    np.testing.assert_array_equal(d.x, x)
    np.testing.assert_array_equal(d.y, y)
    # S1 centre_2020.csv, cell (3985, 5672), day 1: tmin -13.57; Dec 30 and 31 (2020 is
    # a leap year, Daymet drops Dec 31): grid.log Z rows give day 364 = -10.07
    assert d.values[0, 3, 3] == pytest.approx(-13.57, abs=1e-5)
    assert d.values[363, 3, 3] == pytest.approx(-10.07, abs=1e-5)
    e, ex, ey = D.read_elevation(FIX)
    assert e[3, 3] == 2545.0  # grid.log: "elev=2545 meters" for the centre cell
    assert e[3, 4] == 2466.0  # east neighbour
    assert e[2, 3] == 2399.0  # north neighbour (row 5671 is one row north)
    np.testing.assert_array_equal(ex, x)
    np.testing.assert_array_equal(ey, y)


def test_write_read_roundtrip_and_south_up_input(tmp_path: Path) -> None:
    import netCDF4

    x, y = D.cell_centres(D.Window(10, 12, 20, 21))
    v = np.random.default_rng(0).normal(5.0, 3.0, (365, 3, 2))
    v[7, 1, 0] = np.nan
    p = D.write_netcdf(tmp_path / "tmax_2021.nc", "tmax", 2021, x, y, v, source="t")
    d = D.read(p)
    assert d.year == 2021
    np.testing.assert_array_equal(np.isnan(d.values), np.isnan(v))
    ok = ~np.isnan(v)
    np.testing.assert_array_equal(d.values[ok], v[ok].astype(np.float32))
    with netCDF4.Dataset(p) as nc:
        assert nc.variables["lambert_conformal_conic"].grid_mapping_name == (
            "lambert_conformal_conic"
        )
        assert nc.variables["tmax"].getncattr("_FillValue") == np.float32(-9999.0)
        assert nc.variables["time"][0] == pytest.approx(
            (np.datetime64("2021-01-01") - np.datetime64("1950-01-01")).astype(int)
            + 0.5
        )
    # a file stored south to north (as some subsets are) is flipped on read
    q = tmp_path / "flip.nc"
    with netCDF4.Dataset(p) as src, netCDF4.Dataset(q, "w") as dst:
        for n, dim in src.dimensions.items():
            dst.createDimension(n, len(dim))
        dst.setncatts({k: src.getncattr(k) for k in src.ncattrs()})
        for n, var in src.variables.items():
            out = dst.createVariable(n, var.dtype, var.dimensions)
            out.setncatts(
                {k: var.getncattr(k) for k in var.ncattrs() if k != "_FillValue"}
            )
            data = var[:]
            if "y" in var.dimensions:
                data = np.flip(data, axis=var.dimensions.index("y"))
            out[:] = data
    d2 = D.read(q, "tmax")
    np.testing.assert_array_equal(d2.y, y)
    np.testing.assert_array_equal(np.nan_to_num(d2.values), np.nan_to_num(d.values))


def test_read_rejects_off_grid_coordinates(tmp_path: Path) -> None:
    x, y = D.cell_centres(D.Window(10, 11, 20, 21))
    with pytest.raises(ValueError, match="centres"):
        D.write_netcdf(
            tmp_path / "a.nc", "vp", 2021, x + 1.0, y, np.zeros((365, 2, 2)), source="t"
        )


# ------------------------------------------------------------------------- monthly


def test_monthly_uses_daymet_leap_calendar_and_rule() -> None:
    """2020 is a leap year: Daymet keeps Feb 29 (band 60) and drops Dec 31, so February
    is bands 32..60 and December 336..365 (SDR-018 A); prcp is summed, tmin averaged
    (SDR-041 A). The legacy non-leap table put band 60 into March (F-C-147)."""
    p = D.read(FIX / "prcp_2020.nc")
    t = D.read(FIX / "tmin_2020.nc")
    np.testing.assert_allclose(D.monthly(p, 2), p.values[31:60].sum(axis=0), rtol=1e-12)
    np.testing.assert_allclose(
        D.monthly(t, 12), t.values[335:365].mean(axis=0), rtol=1e-12
    )
    np.testing.assert_array_equal(D.monthly(p, 3), monthly_sum(2, p.values, 3))
    np.testing.assert_array_equal(D.monthly(t, 3), monthly_mean(2, t.values, 3))
    legacy_march = t.values[59:90].mean(axis=0)
    assert not np.allclose(D.monthly(t, 3), legacy_march)


def test_monthly_missing_day_gives_nan() -> None:
    t = D.read(FIX / "tmax_2020.nc")
    vals = t.values.copy()
    vals[100, 2, 2] = np.nan  # April 9 in 2020
    m = D.monthly(t._replace(values=vals), 4)
    assert np.isnan(m[2, 2]) and np.count_nonzero(np.isnan(m)) == 1


# ---------------------------------------------------------------------- resampling


def _hand_bilinear(
    field: np.ndarray, x: np.ndarray, y: np.ndarray, lx: float, ly: float
) -> float:
    fx = (lx - x[0]) / 1000.0
    fy = (y[0] - ly) / 1000.0
    i, j = int(np.floor(fx)), int(np.floor(fy))
    wx, wy = fx - i, fy - j
    return float(
        (1 - wx) * (1 - wy) * field[j, i]
        + wx * (1 - wy) * field[j, i + 1]
        + (1 - wx) * wy * field[j + 1, i]
        + wx * wy * field[j + 1, i + 1]
    )


@pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing")
@pytest.mark.parametrize(
    "probe", [(0, 0), (0, 227), (210, 0), (210, 227), (105, 114), (17, 200)]
)
def test_to_grid_matches_hand_bilinear(probe: tuple[int, int]) -> None:
    """Fixed DEM pixels (corners and interior) against bilinear weights composed by
    hand from the LCC position of the pixel centre: a flipped, mirrored or transposed
    resampling fails."""
    from osgeo import osr

    g = R.info(MCN)
    e, x, y = D.read_elevation(FIX)
    out = D.to_grid(e, x, y, g)
    r, c = probe
    cx, cy = g.centres()
    src = osr.SpatialReference(wkt=g.crs_wkt)
    dst = osr.SpatialReference()
    dst.SetFromUserInput(D.LCC_PROJ4)
    for s in (src, dst):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    lx, ly, _ = osr.CoordinateTransformation(src, dst).TransformPoint(
        float(cx[c]), float(cy[r])
    )
    assert out[r, c] == pytest.approx(_hand_bilinear(e, x, y, lx, ly), rel=1e-9)


def test_to_grid_fill_value_is_nodata() -> None:
    e, x, y = D.read_elevation(FIX)
    e = e.copy()
    e[:, :] = 100.0
    e[3, 3] = D.FILL_VALUE
    g = D.native_grid(x, y)
    out = D.to_grid(e, x, y, g)
    assert np.isnan(out[3, 3])
    assert out[0, 0] == 100.0


# --------------------------------------------------------------------------- fetch


def _sp_text(
    col: int, row: int, *, elev: float, cols: dict[str, np.ndarray], shift: float = 0.0
) -> str:
    x = D.X0_M + D.STEP_M * col + shift
    y = D.Y0_M - D.STEP_M * row
    lines = [
        "Latitude: 35.8  Longitude: -106.6",
        f"X & Y on Lambert Conformal Conic: {x:.2f} {y:.2f}",
        "Tile: 11197",
        f"Elevation: {elev:.0f} meters",
        "All years; all variables; Daymet Software Version 4.0",
        "How to cite: Thornton et al. 2022 https://doi.org/10.3334/ORNLDAAC/2129",
        "year,yday,prcp (mm/day),tmax (deg c),tmin (deg c),vp (Pa)",
    ]
    for d in range(365):
        lines.append(
            f"2020,{d + 1},{cols['prcp'][d]:.2f},{cols['tmax'][d]:.2f},"
            f"{cols['tmin'][d]:.2f},{cols['vp'][d]:.2f}"
        )
    return "\n".join(lines) + "\n"


class _Resp:
    def __init__(self, text: str = "", content: bytes = b"", status: int = 200):
        self.text, self.content, self.status_code = text, content, status


class _FakeSinglePixel:
    """Serves single-pixel responses built from the committed fixture."""

    def __init__(self, *, wrong_cell: bool = False) -> None:
        self.vals = {v: D.read(FIX / f"{v}_2020.nc").values for v in D.VARIABLES}
        self.elev, self.x, self.y = D.read_elevation(FIX)
        self.calls: list[dict[str, str]] = []
        self.wrong_cell = wrong_cell

    def get(self, url: str, params: dict[str, str], headers=None, timeout=None):
        assert url == "https://daymet.ornl.gov/single-pixel/api/data"
        self.calls.append(params)
        lon, lat = float(params["lon"]), float(params["lat"])
        gx, gy = D.lcc_forward(lon, lat)
        gi = D.grid_index(gx, gy)
        i, j = int(gi.col) - FIX_WIN.col_min, int(gi.row) - FIX_WIN.row_min
        cols = {v: self.vals[v][:, j, i] for v in D.VARIABLES}
        return _Resp(
            _sp_text(
                int(gi.col),
                int(gi.row),
                elev=self.elev[j, i],
                cols=cols,
                shift=1000.0 if self.wrong_cell else 0.0,
            )
        )


def _bbox(win: D.Window) -> tuple[float, float, float, float]:
    x, y = D.cell_centres(win)
    return (x[0] - 400, y[-1] - 400, x[-1] + 400, y[0] + 400)


def test_fetch_single_pixel_reproduces_fixture(tmp_path: Path) -> None:
    fake = _FakeSinglePixel()
    out = D.fetch(
        "tmax",
        2020,
        _bbox(FIX_WIN),
        tmp_path / "tmax_2020.nc",
        backend="auto",
        session=fake,
        buffer_cells=0,
    )
    assert len(fake.calls) == 49
    assert {c["vars"] for c in fake.calls} == {"tmax,tmin,prcp,vp"}
    got, want = D.read(out), D.read(FIX / "tmax_2020.nc")
    np.testing.assert_allclose(got.values, want.values, atol=6e-3)
    e, _, _ = D.read_elevation(tmp_path)
    np.testing.assert_array_equal(e, D.read_elevation(FIX)[0])
    # the other variables come from the per-cell cache: no new requests
    D.fetch(
        "prcp",
        2020,
        _bbox(FIX_WIN),
        tmp_path / "prcp_2020.nc",
        session=fake,
        buffer_cells=0,
    )
    assert len(fake.calls) == 49


def test_fetch_single_pixel_rejects_wrong_cell(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="returned cell"):
        D.fetch(
            "tmin",
            2020,
            _bbox(D.Window(5672, 5672, 3985, 3985)),
            tmp_path / "tmin_2020.nc",
            backend="single-pixel",
            session=_FakeSinglePixel(wrong_cell=True),
            buffer_cells=0,
        )
    assert not (tmp_path / "tmin_2020.nc").exists()


def test_fetch_single_pixel_cell_limit(tmp_path: Path) -> None:
    big = D.Window(5000, 5011, 3000, 3010)  # 12 x 11 = 132 cells
    with pytest.raises(ValueError, match="121"):
        D.fetch(
            "tmin",
            2020,
            _bbox(big),
            tmp_path / "t.nc",
            backend="single-pixel",
            session=object(),
            buffer_cells=0,
        )


def test_parse_single_pixel_checks_rows() -> None:
    cols = {v: np.zeros(365) for v in D.VARIABLES}
    text = _sp_text(3985, 5672, elev=2545, cols=cols)
    rec = D.parse_single_pixel(text, 3985, 5672)
    assert rec.elevation_m == 2545.0 and rec.values["vp"].shape == (365,)
    short = "\n".join(text.splitlines()[:-1])
    with pytest.raises(ValueError, match="364 data rows"):
        D.parse_single_pixel(short, 3985, 5672)


class _FakeOpendap:
    def __init__(self, payload: bytes) -> None:
        self.payload = payload
        self.urls: list[str] = []
        self.headers: list[dict[str, str]] = []

    def get(self, url: str, params=None, headers=None, timeout=None):
        self.urls.append(url)
        self.headers.append(dict(headers or {}))
        return _Resp(content=self.payload)


def test_fetch_earthdata_subset_and_token(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    payload = (FIX / "vp_2020.nc").read_bytes()
    fake = _FakeOpendap(payload)
    monkeypatch.setenv("EARTHDATA_TOKEN", "test-token")
    out = D.fetch(
        "vp",
        2020,
        _bbox(FIX_WIN),
        tmp_path / "vp_2020.nc",
        backend="earthdata",
        session=fake,
        buffer_cells=0,
    )
    (url,) = fake.urls
    assert "Daymet_Daily_V4R1.daymet_v4_daily_na_vp_2020.nc.nc4?" in url
    assert "vp[0:1:364][5669:1:5675][3982:1:3988]" in url
    assert fake.headers[0]["Authorization"] == "Bearer test-token"
    np.testing.assert_array_equal(
        np.nan_to_num(D.read(out).values),
        np.nan_to_num(D.read(FIX / "vp_2020.nc").values),
    )
    # the OPeNDAP granules carry no cell elevations (SDR-046 A input); the plan says
    # so before any download, and the single-pixel plan of the same box does not
    assert not (tmp_path / "elevation.nc").exists()
    problem = D.elevation_problem(_bbox(FIX_WIN), backend="earthdata", buffer_cells=0)
    assert problem is not None and "elevation.nc" in problem
    assert D.elevation_problem(_bbox(FIX_WIN), buffer_cells=0) is None


def test_fetch_auto_for_a_large_window_cannot_give_elevations(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Pipeline note 12: in auto mode a window over 121 cells goes to Earthdata,
    which writes no elevation.nc; elevation_problem reports it with the cell count,
    and a small window (the 7 x 7 fixture) is served by the single-pixel service,
    which writes it (fake session, no network)."""
    big = D.Window(5600, 5615, 3950, 3965)  # 16 x 16 = 256 cells
    msg = D.elevation_problem(_bbox(big), buffer_cells=0)
    assert msg is not None and "256 cells" in msg and "SDR-046" in msg
    assert D.fetch_plan(_bbox(big), buffer_cells=0) == (big, "earthdata")
    assert D.fetch_plan(_bbox(FIX_WIN), buffer_cells=0) == (FIX_WIN, "single-pixel")
    fake = _FakeSinglePixel()
    D.fetch(
        "tmin",
        2020,
        _bbox(FIX_WIN),
        tmp_path / "tmin_2020.nc",
        session=fake,
        buffer_cells=0,
    )
    assert (tmp_path / "elevation.nc").exists()


def test_fetch_earthdata_rejects_other_window(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("EARTHDATA_TOKEN", raising=False)
    fake = _FakeOpendap((FIX / "vp_2020.nc").read_bytes())
    with pytest.raises(ValueError, match="window"):
        D.fetch(
            "vp",
            2020,
            _bbox(D.Window(5669, 5674, 3982, 3988)),
            tmp_path / "vp_2020.nc",
            backend="earthdata",
            session=fake,
            buffer_cells=0,
        )
    assert "Authorization" not in fake.headers[0]


@pytest.mark.network
@pytest.mark.skipif(
    os.environ.get("EEMT_LIVE_DAYMET") != "1",
    reason="live Daymet single-pixel check: set EEMT_LIVE_DAYMET=1",
)
def test_live_single_pixel_corner_cell(tmp_path: Path) -> None:
    """One live request (the NW corner cell of the fixture) against the fixture."""
    win = D.Window(5669, 5669, 3982, 3982)
    out = D.fetch(
        "tmin",
        2020,
        _bbox(win),
        tmp_path / "tmin_2020.nc",
        backend="single-pixel",
        buffer_cells=0,
    )
    got = D.read(out).values[:, 0, 0]
    want = D.read(FIX / "tmin_2020.nc").values[:, 0, 0]
    np.testing.assert_allclose(got, want, atol=6e-3)


def test_to_grid_outside_the_window_is_nan() -> None:
    """F-C-190: DEM cells outside the Daymet subset get NaN, not 0."""
    e, x, y = D.read_elevation(FIX)
    g = R.Grid((x[-1] + 400.0, 100.0, 0.0, y[0], 0.0, -100.0), (5, 20), D.lcc_wkt())
    out = D.to_grid(e, x, y, g)
    assert np.isnan(out[:, -5:]).all()
    assert np.isfinite(out[:, 0]).all()


def test_default_session_user_agent_is_generic() -> None:
    """Outbound requests carry a generic client name: no URL, account, e-mail, path."""
    pytest.importorskip("requests")
    ua = D._session(None).headers["User-Agent"]
    assert ua == "eemt-workflow/3.0.0"
    for marker in ("http", "github", "@", "/home", "swetnam", "tyson", "+"):
        assert marker not in ua.lower(), marker


def test_fetch_adds_the_resampling_buffer(tmp_path: Path) -> None:
    """Review should_fix (pipeline <-> drivers): the pipeline passes the bare DEM bounds
    (eemt-task daymet-fetch); fetch adds the 2-cell buffer of window_for_grid, so the
    bilinear resampling has cell centres beyond the DEM edge. For mcn_10m the bare
    footprint window grown by 2 is the committed 7 x 7 fixture window."""
    grid = R.info(MCN)
    full = D.window_for_grid(grid, buffer=2)
    assert full == FIX_WIN
    bare = D.window_for_grid(grid, buffer=0)
    fake = _FakeSinglePixel()
    out = D.fetch("tmax", 2020, _bbox(bare), tmp_path / "tmax_2020.nc", session=fake)
    assert len(fake.calls) == 49
    x, y = D.cell_centres(FIX_WIN)
    d = D.read(out)
    np.testing.assert_array_equal(d.x, x)
    np.testing.assert_array_equal(d.y, y)
    with pytest.raises(ValueError, match="buffer_cells"):
        D.fetch("tmax", 2020, _bbox(bare), tmp_path / "t.nc", buffer_cells=-1)
