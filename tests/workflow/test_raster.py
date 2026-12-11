# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.raster: nodata at the I/O boundary, float32 LZW output, exact warps.

Needs the GDAL Python bindings (workflow image); skipped elsewhere.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import pytest

gdal = pytest.importorskip("osgeo.gdal")
pytestmark = pytest.mark.gdal

from eemt_workflow import raster as R  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
UTM13 = R.crs_wkt("EPSG:26913") if R.gdal is not None else ""


def _grid(
    rows: int = 4,
    cols: int = 5,
    x0: float = 500000.0,
    y0: float = 4000000.0,
    d: float = 10.0,
) -> R.Grid:
    return R.Grid((x0, d, 0.0, y0, 0.0, -d), (rows, cols), UTM13)


def _raw(
    path: Path, array: np.ndarray, grid: R.Grid, *, dtype: int, nodata: float | None
) -> None:
    ds = gdal.GetDriverByName("GTiff").Create(str(path), grid.cols, grid.rows, 1, dtype)
    ds.SetGeoTransform(grid.transform)
    ds.SetProjection(grid.crs_wkt)
    b = ds.GetRasterBand(1)
    if nodata is not None:
        b.SetNoDataValue(nodata)
    b.WriteArray(array)
    ds = None


def test_write_then_read_roundtrip(tmp_path: Path) -> None:
    g = _grid()
    a = np.arange(20, dtype=np.float64).reshape(4, 5) / 3.0
    a[1, 2] = np.nan
    p = R.write(tmp_path / "x.tif", a, g)
    ds = gdal.Open(str(p))
    b = ds.GetRasterBand(1)
    assert b.DataType == gdal.GDT_Float32
    assert b.GetNoDataValue() == -9999.0
    assert ds.GetMetadata("IMAGE_STRUCTURE")["COMPRESSION"] == "LZW"
    assert b.ReadAsArray()[1, 2] == np.float32(-9999.0)
    back, g2 = R.read(p)
    assert back.dtype == np.float64
    assert np.isnan(back[1, 2]) and np.count_nonzero(np.isnan(back)) == 1
    ok = ~np.isnan(a)
    np.testing.assert_array_equal(back[ok], a[ok].astype(np.float32).astype(np.float64))
    assert g2 == g
    assert [f.name for f in tmp_path.iterdir()] == ["x.tif"]  # no temp left behind


def test_declared_nodata_and_nonfinite_become_nan(tmp_path: Path) -> None:
    g = _grid()
    a = np.full((4, 5), 7.0)
    a[0, 0] = -32768.0
    a[0, 1] = np.inf
    a[0, 2] = np.nan
    _raw(tmp_path / "i.tif", a, g, dtype=gdal.GDT_Float64, nodata=-32768.0)
    back, _ = R.read(tmp_path / "i.tif")
    assert np.isnan(back[0, :3]).all()
    assert np.count_nonzero(np.isnan(back)) == 3


def test_untagged_legacy_sentinel_is_kept(tmp_path: Path) -> None:
    """No value-based sentinel rule (SDR-070 is proposed, not approved): an untagged
    -9999 written as data by the legacy scripts comes back as -9999."""
    g = _grid()
    a = np.full((4, 5), 3.0, dtype=np.float32)
    a[2, 3] = -9999.0
    a[2, 4] = -174.51547
    _raw(tmp_path / "legacy.tif", a, g, dtype=gdal.GDT_Float32, nodata=None)
    back, _ = R.read(tmp_path / "legacy.tif")
    assert back[2, 3] == -9999.0
    assert back[2, 4] == np.float32(-174.51547)
    assert not np.isnan(back).any()


def test_write_refuses_value_equal_to_nodata(tmp_path: Path) -> None:
    a = np.zeros((4, 5))
    a[0, 0] = -9999.0
    with pytest.raises(ValueError, match="nodata"):
        R.write(tmp_path / "bad.tif", a, _grid())
    assert not list(tmp_path.iterdir())


def test_write_shape_mismatch(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="shape"):
        R.write(tmp_path / "s.tif", np.zeros((3, 5)), _grid())


def test_window_read(tmp_path: Path) -> None:
    g = _grid()
    a = np.arange(20, dtype=np.float64).reshape(4, 5)
    R.write(tmp_path / "w.tif", a, g)
    sub, g2 = R.read(tmp_path / "w.tif", window=(1, 3, 2, 5))
    np.testing.assert_array_equal(sub, a[1:3, 2:5])
    assert g2 == g


def test_read_bands(tmp_path: Path) -> None:
    g = _grid()
    ds = gdal.GetDriverByName("GTiff").Create(
        str(tmp_path / "m.tif"), 5, 4, 3, gdal.GDT_Float32
    )
    ds.SetGeoTransform(g.transform)
    ds.SetProjection(g.crs_wkt)
    for i in range(3):
        b = ds.GetRasterBand(i + 1)
        b.SetNoDataValue(-9999.0)
        arr = np.full((4, 5), float(i + 1), dtype=np.float32)
        arr[i, i] = -9999.0
        b.WriteArray(arr)
    ds = None
    stack, _ = R.read_bands(tmp_path / "m.tif")
    assert stack.shape == (3, 4, 5)
    for i in range(3):
        assert np.isnan(stack[i, i, i])
        assert stack[i, 0, 4] == i + 1


def test_grid_geometry() -> None:
    g = _grid(rows=2, cols=3, x0=100.0, y0=50.0, d=10.0)
    assert g.bounds() == (100.0, 30.0, 130.0, 50.0)
    x, y = g.centres()
    np.testing.assert_array_equal(x, [105.0, 115.0, 125.0])
    np.testing.assert_array_equal(y, [45.0, 35.0])
    with pytest.raises(ValueError):
        R.Grid((0.0, 1.0, 0.5, 0.0, 0.0, -1.0), (2, 2), UTM13)
    with pytest.raises(ValueError):
        R.Grid((0.0, 1.0, 0.0, 0.0, 0.0, 1.0), (2, 2), UTM13)


def test_warp_same_grid_is_identity() -> None:
    g = _grid()
    a = np.random.default_rng(1).random((4, 5))
    np.testing.assert_allclose(R.warp(a, g, g), a, rtol=0, atol=1e-12)


def test_warp_bilinear_matches_hand_weights() -> None:
    """Half-cell shift: every destination centre lies at the middle of four source
    centres, so bilinear is their plain mean (orientation-sensitive: a flipped or
    transposed result would differ)."""
    src = _grid(rows=4, cols=5)
    dst = R.Grid(
        (src.transform[0] + 5.0, 10.0, 0.0, src.transform[3] - 5.0, 0.0, -10.0),
        (3, 4),
        UTM13,
    )
    a = np.arange(20, dtype=np.float64).reshape(4, 5) ** 1.5
    out = R.warp(a, src, dst)
    want = (a[:-1, :-1] + a[:-1, 1:] + a[1:, :-1] + a[1:, 1:]) / 4.0
    np.testing.assert_allclose(out, want, rtol=1e-12)


def test_warp_src_nodata_value() -> None:
    g = _grid()
    a = np.full((4, 5), 2.0)
    a[2, 2] = -9999.0
    out = R.warp(a, g, g, src_nodata=-9999.0)
    assert np.isnan(out[2, 2])
    assert out[0, 0] == 2.0


def test_warp_rejects_unknown_resampling() -> None:
    with pytest.raises(ValueError):
        R.warp(np.zeros((4, 5)), _grid(), _grid(), resampling="lanczos9")


@pytest.mark.skipif(not MCN.exists(), reason="sol/examples/mcn_10m.tif missing")
def test_mcn_10m_reads_with_nan_nodata() -> None:
    dem, g = R.read(MCN)
    assert dem.shape == (211, 228) == g.shape
    assert np.count_nonzero(np.isnan(dem)) == 92
    assert g.dx == pytest.approx(10.0, rel=1e-9) and g.dy == pytest.approx(
        10.0, rel=1e-9
    )
    srs = R.osr.SpatialReference(wkt=g.crs_wkt)
    srs.AutoIdentifyEPSG()
    assert srs.GetAuthorityCode(None) == "26913"


def test_reader_matches_legacy_read_raster(tmp_path: Path) -> None:
    """I/O characterisation: on a float32 GeoTIFF without nodata the new reader returns
    exactly what the legacy ``read_raster`` (gdal_translate to Float32 ENVI) returned;
    the only differences are the documented ones (NaN for declared nodata, float64
    instead of float32 for float64 sources)."""
    sys.path.insert(0, str(REPO / "tests" / "legacy_oracles"))
    try:
        import oracles
    finally:
        sys.path.pop(0)
    est = oracles.load_smoke()
    g = _grid(rows=6, cols=7)
    a = np.random.default_rng(7).normal(1500.0, 300.0, (6, 7)).astype(np.float32)
    _raw(tmp_path / "f.tif", a, g, dtype=gdal.GDT_Float32, nodata=None)
    legacy = est.read_raster(str(tmp_path / "f.tif"))
    new, _ = R.read(tmp_path / "f.tif")
    np.testing.assert_array_equal(new, legacy.astype(np.float64))
    if MCN.exists():
        legacy = est.read_raster(str(MCN))
        new, _ = R.read(MCN)
        ok = np.isfinite(new)
        assert np.array_equal(np.isnan(legacy), ~ok)  # NaN nodata survives either way
        np.testing.assert_array_equal(new[ok].astype(np.float32), legacy[ok])
        # float64 source: the legacy reader rounded to float32
        assert np.max(np.abs(new[ok] - legacy[ok])) < 1e-3


def test_no_temporary_files_left_in_system_tmp(tmp_path: Path, monkeypatch) -> None:
    """F-C-159, F-C-198: reading writes nothing to the temp directory (the legacy
    reader left one ENVI header per call)."""
    import tempfile

    monkeypatch.setenv("TMPDIR", str(tmp_path / "t"))
    (tmp_path / "t").mkdir()
    tempfile.tempdir = None
    try:
        g = _grid()
        R.write(tmp_path / "r.tif", np.ones((4, 5)), g)
        for _ in range(5):
            R.read(tmp_path / "r.tif")
        assert list((tmp_path / "t").iterdir()) == []
    finally:
        tempfile.tempdir = None


def test_errors_are_raised_not_ignored(tmp_path: Path) -> None:
    """F-C-160, F-C-161, F-C-199: GDAL errors raise (no ignored return codes) and the
    CRS is copied, never replaced by a fixed UTM zone."""
    with pytest.raises(RuntimeError):
        R.read(tmp_path / "missing.tif")
    g = R.Grid((0.0, 1.0, 0.0, 5.0, 0.0, -1.0), (4, 5), "")
    p = R.write(tmp_path / "nocrs.tif", np.zeros((4, 5)), g)
    assert R.info(p).crs_wkt == ""
    with pytest.raises(ValueError, match="CRS"):
        R.warp(np.zeros((4, 5)), g, _grid())
