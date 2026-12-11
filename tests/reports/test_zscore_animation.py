# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""scripts/eemt_zscore_animation.py and eemt_workflow.report_animation.

z expectations are written out by hand. The NumPy-only tests run everywhere; the GDAL,
Matplotlib and Pillow tests run in the notebook environment (notebooks/conda-lock.yml)
and are skipped where those packages are absent.
"""

from __future__ import annotations

import ast
import importlib.util
import math
import re
import stat
import sys
from pathlib import Path

import numpy as np
import pytest

from eemt_workflow import report_animation as A

ROOT = Path(__file__).resolve().parents[2]


def _fake_tree(tmp_path: Path, years: list[int], skip: set[tuple[int, int]]) -> Path:
    base = tmp_path / "in"
    for y in years:
        for m in range(1, 13):
            if (y, m) in skip:
                continue
            p = A.raster_path(base, y, m)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("")  # contents come from the fake reader
    return base


def _reader(values: dict[str, np.ndarray]):
    def read(p: Path) -> np.ndarray:
        return values[p.name]

    return read


# ------------------------------------------------------------------ stack and z


def test_load_stack_marks_missing_rasters(tmp_path: Path) -> None:
    """F-C-213: missing months are reported as absent, not zero."""
    base = _fake_tree(tmp_path, [2000, 2001], {(2001, 7)})
    vals = {
        A.raster_path(base, y, m).name: np.full((2, 3), float(y - 2000 + m))
        for y in (2000, 2001)
        for m in range(1, 13)
    }
    st = A.load_stack(base, [2000, 2001, 2002], reader=_reader(vals))
    assert st.data.shape == (3, 12, 2, 3)
    assert st.present.sum() == 23
    assert not st.present[1, 6] and not st.present[2].any()
    assert np.isnan(st.data[1, 6]).all() and np.isnan(st.data[2]).all()
    assert st.data[0, 0, 0, 0] == 1.0


def test_load_stack_errors(tmp_path: Path) -> None:
    base = _fake_tree(tmp_path, [2000], set())
    with pytest.raises(FileNotFoundError):
        A.load_stack(base, [1999])
    vals = {A.raster_path(base, 2000, m).name: np.zeros((2, 2)) for m in range(1, 13)}
    vals[A.raster_path(base, 2000, 5).name] = np.zeros((3, 2))
    with pytest.raises(ValueError, match="shape"):
        A.load_stack(base, [2000], reader=_reader(vals))


def _stack(series: list[list[float]]) -> A.Stack:
    """Stack with 1 x n pixels; series[j] is pixel j over the years, same every
    month."""
    ny = len(series[0])
    data = np.empty((ny, 12, 1, len(series)))
    for j, s in enumerate(series):
        data[:, :, 0, j] = np.asarray(s)[:, None]
    return A.Stack(tuple(range(2000, 2000 + ny)), data, np.ones((ny, 12), bool))


def test_z_uses_sample_sd() -> None:
    """F-C-211 (SDR-063 A): [1, 2, 3] -> mean 2, s = 1 -> z = -1, 0, 1 (the legacy
    population SD 0.8165 gave -1.2247, 0, 1.2247)."""
    an = A.anomalies(_stack([[1.0, 2.0, 3.0]]))
    assert an.z[:, 0, 0, 0].tolist() == [-1.0, 0.0, 1.0]
    assert an.z[:, 11, 0, 0].tolist() == [-1.0, 0.0, 1.0]


def test_zero_variance_is_undefined_not_no_data() -> None:
    """F-C-221: a constant series (e.g. EEMT_Trad always 0 in winter) is 'undefined',
    drawn differently from no data; a pixel with no value anywhere is no data."""
    nan = float("nan")
    an = A.anomalies(_stack([[0.0, 0.0, 0.0], [1.0, 2.0, 3.0], [nan, nan, nan]]))
    assert an.valid[0].tolist() == [True, True, False]
    assert an.undefined[:, 0, 0, 0].all()
    assert not an.undefined[:, 0, 0, 1].any() and not an.undefined[:, 0, 0, 2].any()


def test_clip_is_applied_and_stated() -> None:
    # 30 zeros and one 100: mean 100/31, SS = 30 (100/31)^2 + (3000/31)^2 = 300000/31,
    # s = sqrt(SS / 30) = sqrt(10000/31) = 17.96; z = (3000/31) / s = 5.388 -> 5.
    an = A.anomalies(_stack([[0.0] * 30 + [100.0]]))
    assert (3000.0 / 31.0) / math.sqrt(10000.0 / 31.0) > 5.0
    assert an.z[-1, 0, 0, 0] == 5.0
    assert "clipped at 5" in A.caption(31, an.sigma_floor, an.clip, 3.0)


# ------------------------------------------------------------------ colours


def test_strong_negative_anomaly_is_not_drawn_like_no_data() -> None:
    """F-C-221: legacy magma drew z <= -3 as RGB (0, 0, 3), i.e. black like no data."""
    pytest.importorskip("matplotlib")
    z = np.array([[-5.0, -3.0, 0.0, 3.0, np.nan, np.nan]])
    valid = np.array([[True, True, True, True, True, False]])
    undefined = np.array([[False, False, False, False, True, False]])
    rgba = A.frame_rgba(z, valid, undefined, vmax=3.0)
    nodata = np.array(A.NO_DATA_RGBA)
    undef = np.array(A.UNDEFINED_RGBA)
    for j in range(4):
        assert not np.allclose(rgba[0, j], nodata)
        assert not np.allclose(rgba[0, j], undef)
        assert rgba[0, j, :3].max() > 0.2  # not black
    np.testing.assert_allclose(rgba[0, 4], undef)
    np.testing.assert_allclose(rgba[0, 5], nodata)
    np.testing.assert_allclose(rgba[0, 0], rgba[0, 1])  # saturates at -3


# ------------------------------------------------------------------ GDAL I/O


def test_read_raster_nodata_and_no_temp_files(tmp_path: Path, monkeypatch) -> None:
    """F-C-198: GDAL reads in memory, nothing is left in the temp directory; declared
    nodata and values below -9000 become NaN."""
    gdal = pytest.importorskip("osgeo.gdal")
    gdal.UseExceptions()
    p = tmp_path / "r.tif"
    ds = gdal.GetDriverByName("GTiff").Create(str(p), 3, 2, 1, gdal.GDT_Float32)
    ds.SetGeoTransform((0.0, 10.0, 0.0, 20.0, 0.0, -10.0))
    b = ds.GetRasterBand(1)
    b.SetNoDataValue(-1.0)
    b.WriteArray(np.array([[1.0, -1.0, -9500.0], [2.5, 0.0, 3.0]], dtype=np.float32))
    ds = None
    td = tmp_path / "tmp"
    td.mkdir()
    monkeypatch.setenv("TMPDIR", str(td))
    import tempfile

    monkeypatch.setattr(tempfile, "tempdir", str(td))
    a = A.read_raster(p)
    assert a.dtype == np.float64
    assert np.isnan(a[0, 1]) and np.isnan(a[0, 2])
    assert a[0, 0] == 1.0 and a[1, 0] == 2.5 and a[1, 1] == 0.0
    assert list(td.iterdir()) == []


# ------------------------------------------------------------------ rendering


def _real_tree(tmp_path: Path) -> Path:
    gdal = pytest.importorskip("osgeo.gdal")
    gdal.UseExceptions()
    base = tmp_path / "in"
    for k, y in enumerate((2000, 2001, 2002)):
        for m in range(1, 13):
            if (y, m) == (2001, 3):
                continue  # a missing month
            p = A.raster_path(base, y, m)
            p.parent.mkdir(parents=True, exist_ok=True)
            ds = gdal.GetDriverByName("GTiff").Create(str(p), 4, 3, 1, gdal.GDT_Float32)
            ds.SetGeoTransform((0.0, 10.0, 0.0, 30.0, 0.0, -10.0))
            band = ds.GetRasterBand(1)
            band.SetNoDataValue(-9999.0)
            arr = np.full((3, 4), float(k + m), dtype=np.float32)
            arr[0, 0] = -9999.0
            band.WriteArray(arr)
            ds = None
    return base


def test_render_and_gif_frame_count(tmp_path: Path) -> None:
    pytest.importorskip("matplotlib")
    PIL = pytest.importorskip("PIL.Image")
    base = _real_tree(tmp_path)
    st = A.load_stack(base, [2000, 2001, 2002])
    an = A.anomalies(st)
    fd = tmp_path / "frames"
    fd.mkdir()
    frames = A.render_frames(st, an, fd, width_px=320, height_px=180, dpi=50)
    assert len(frames) == 36
    gif = A.write_gif(frames, tmp_path / "out" / "a.gif", fps=3)
    with PIL.open(gif) as im:
        assert im.n_frames == 36
    assert [p.name for p in (tmp_path / "out").iterdir()] == ["a.gif"]


def _stub(tmp_path: Path, status: int) -> str:
    p = tmp_path / f"ffmpeg_stub_{status}"
    p.write_text(f"#!/bin/sh\necho stub failure >&2\nexit {status}\n")
    p.chmod(p.stat().st_mode | stat.S_IXUSR)
    return str(p)


def test_failed_ffmpeg_raises_and_keeps_no_partial(tmp_path: Path) -> None:
    """F-C-212: a failing encoder is an error; the stale file is not replaced or
    reported as new."""
    out = tmp_path / "o" / "a.mp4"
    out.parent.mkdir()
    out.write_bytes(b"stale")
    with pytest.raises(RuntimeError, match="status 1"):
        A.write_mp4(tmp_path, out, ffmpeg=_stub(tmp_path, 1))
    assert out.read_bytes() == b"stale"
    assert sorted(p.name for p in out.parent.iterdir()) == ["a.mp4"]
    with pytest.raises(FileNotFoundError):
        A.write_mp4(tmp_path, out, ffmpeg=str(tmp_path / "no-such-ffmpeg"))


def _load_script():
    spec = importlib.util.spec_from_file_location(
        "eemt_zscore_animation", ROOT / "scripts" / "eemt_zscore_animation.py"
    )
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_cli_exit_status(tmp_path: Path, capsys) -> None:
    """F-C-212, F-C-213, F-C-216: explicit paths; failure is a non-zero exit; the
    loader reports what it found."""
    pytest.importorskip("matplotlib")
    pytest.importorskip("PIL.Image")
    base = _real_tree(tmp_path)
    mod = _load_script()
    common = ["--input-dir", str(base), "--output-dir", str(tmp_path / "o"),
              "--start-year", "2000", "--end-year", "2003",
              "--width-px", "320", "--height-px", "180"]  # fmt: skip
    assert mod.main(common) == 0
    out = capsys.readouterr().out
    assert "Loaded 35 of 48 monthly rasters (3 of 4 years have at least one)" in out
    assert "2001: missing mar" in out and "2003: no rasters" in out
    assert (tmp_path / "o" / "eemt_trad_zscore_2000_2003.gif").is_file()
    rc = mod.main([*common, "--mp4", "--ffmpeg", _stub(tmp_path, 1)])
    assert rc == 1
    assert "Written:" not in capsys.readouterr().out
    assert not (tmp_path / "o" / "eemt_trad_zscore_2000_2003.mp4").exists()
    assert mod.main([*common[:2], "--output-dir", str(tmp_path / "x"),
                     "--start-year", "1990", "--end-year", "1991"]) == 1  # fmt: skip


# ------------------------------------------------------------------ dependencies


def _imports(path: Path) -> set[str]:
    tree = ast.parse(path.read_text())
    out: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            out |= {a.name.split(".")[0] for a in node.names}
        elif isinstance(node, ast.ImportFrom) and node.module and node.level == 0:
            out.add(node.module.split(".")[0])
    return out


def test_dependencies_are_declared_in_a_lock() -> None:
    """F-C-214, F-C-215: no OpenCV (Hershey fonts drew non-ASCII as '?'), no unused
    Pillow import in the script; every third-party import is in the notebook lock."""
    files = [
        ROOT / "scripts" / "eemt_zscore_animation.py",
        ROOT / "src" / "eemt_workflow" / "report_animation.py",
    ]
    third = set()
    for f in files:
        third |= _imports(f) - set(sys.stdlib_module_names) - {"eemt_workflow"}
    assert "cv2" not in third
    lock = (ROOT / "notebooks" / "conda-lock.yml").read_text()
    conda_name = {"osgeo": "gdal", "matplotlib": "matplotlib-base", "PIL": "pillow"}
    for mod in sorted(third):
        name = conda_name.get(mod, mod)
        assert re.search(rf"^- name: {re.escape(name)}$", lock, re.M), mod
    assert "PIL" not in _imports(files[0])
