# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.twi (SDR-016 A2): r.watershed MFD accumulation + eemt_core TWI.

The GRASS tests (marker ``grass``) need the workflow image; the formula tests need only
the GDAL bindings.
"""

from __future__ import annotations

import math
import shutil
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("osgeo.gdal")
pytestmark = pytest.mark.gdal

from eemt_workflow import raster as R  # noqa: E402
from eemt_workflow import twi as T  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
needs_grass = pytest.mark.skipif(shutil.which("grass") is None, reason="no GRASS")


def _plane(rows: int = 30, cols: int = 40, d: float = 10.0, s: float = 0.2):
    """A plane falling to the EAST with gradient s (z decreases with the column)."""
    g = R.Grid(
        (500000.0, d, 0.0, 4000000.0, 0.0, -d), (rows, cols), R.crs_wkt("EPSG:26913")
    )
    x, _ = g.centres()
    return np.tile(2000.0 - s * (x - x[0]), (rows, 1)), g


def test_twi_from_accumulation_formula() -> None:
    """lambda = ln(n c / max(tan beta, 0.001)) with the true tangent of the Horn slope
    and the real cell size (not a 10 m constant: F-C-154)."""
    z, g = _plane(d=7.5, s=0.3)
    acc = np.arange(z.size, dtype=np.float64).reshape(z.shape) + 1.0
    t = T.twi_from_accumulation(acc, z, g)
    r, c = 12, 17
    assert t[r, c] == pytest.approx(math.log(acc[r, c] * 7.5 / 0.3), rel=1e-12)
    assert np.isnan(t[0]).all() and np.isnan(t[:, -1]).all()  # no 3 x 3 window
    flat = np.full_like(z, 1000.0)
    tf = T.twi_from_accumulation(acc, flat, g)
    assert tf[r, c] == pytest.approx(math.log(acc[r, c] * 7.5 / 0.001), rel=1e-12)


@pytest.mark.grass
@needs_grass
def test_plane_matches_mass_conservation(tmp_path: Path) -> None:
    """On a plane falling east, MFD accumulation of an interior cell in column j is j
    cells (its row upslope; r.watershed drains the boundary column 0 off the map), so
    lambda = ln(j c / s), away from the north and south edges (MFD spreads flow
    sideways and the edge rows drain off the map, so rows near them fall short further
    downslope). A mirrored, flipped or transposed routing fails."""
    z, g = _plane()
    R.write(tmp_path / "plane.tif", z, g)
    out = T.compute_twi(tmp_path / "plane.tif", tmp_path / "twi.tif")
    t, g2 = R.read(out)
    assert g2 == g
    for r, j in [(5, 2), (15, 10), (15, 33), (14, 25)]:
        assert t[r, j] == pytest.approx(math.log(j * 10.0 / 0.2), rel=1e-6), (r, j)
    assert t[15, 30] > t[15, 10]  # wetter downslope (east)


@pytest.mark.grass
@needs_grass
@pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing")
def test_mcn_10m_twi(tmp_path: Path) -> None:
    out = T.compute_twi(MCN, tmp_path / "twi.tif", workdir=tmp_path / "w")
    t, g = R.read(out)
    dem, _ = R.read(MCN)
    acc, _ = R.read(tmp_path / "w" / "accumulation.tif")
    assert t.shape == dem.shape
    assert np.isnan(t[np.isnan(dem)]).all()
    assert np.isnan(t[0]).all() and np.isnan(t[-1]).all()
    inner = np.isfinite(t)
    assert inner.sum() > 0.95 * (209 * 226 - 92 - 300)
    assert 0.0 < np.nanmin(t) and np.nanmax(t) < 20.0
    # hand composition at one probe from the accumulation and the DEM neighbourhood
    r, c = 100, 120
    w = dem[r - 1 : r + 2, c - 1 : c + 2]
    p = ((w[0, 2] + 2 * w[1, 2] + w[2, 2]) - (w[0, 0] + 2 * w[1, 0] + w[2, 0])) / (
        8 * g.dx
    )
    q = ((w[0, 0] + 2 * w[0, 1] + w[0, 2]) - (w[2, 0] + 2 * w[2, 1] + w[2, 2])) / (
        8 * g.dy
    )
    tan_b = max(math.hypot(p, q), 0.001)
    assert t[r, c] == pytest.approx(math.log(acc[r, c] * g.dx / tan_b), rel=1e-5)


@pytest.mark.grass
@needs_grass
def test_cli(tmp_path: Path) -> None:
    z, g = _plane(rows=10, cols=10)
    R.write(tmp_path / "p.tif", z, g)
    assert (
        T.main(["--dem", str(tmp_path / "p.tif"), "--out", str(tmp_path / "t.tif")])
        == 0
    )
    assert (tmp_path / "t.tif").exists()


def test_missing_grass_is_a_clear_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(T.shutil, "which", lambda name: None)
    with pytest.raises(RuntimeError, match="GRASS"):
        T.accumulation(tmp_path / "x.tif", tmp_path)


def test_legacy_d8_twi_differs_on_a_plane() -> None:
    """The frozen legacy D8 count (scripts/eemt_smoke_test.py compute_twi) used total
    area with a hard-coded 100 m2 cell and a 10 m drop distance: on a 7.5 m plane its
    value at an interior cell is not the SDR-016 A index (F-C-154, F-C-155)."""
    sys.path.insert(0, str(REPO / "tests" / "legacy_oracles"))
    try:
        import oracles
    finally:
        sys.path.pop(0)
    est = oracles.load_smoke()
    est.write_raster = lambda *a, **k: None
    z, g = _plane(rows=12, cols=12, d=7.5, s=0.3)
    import contextlib
    import io

    with contextlib.redirect_stdout(io.StringIO()):
        legacy = est.compute_twi(z, np.full(z.shape, math.atan(0.3)), "x.tif", "/nope")
    r, j = 6, 6
    canonical = math.log(j * 7.5 / 0.3)
    assert legacy[r, j] == pytest.approx(math.log((j + 1) * 100.0 / 0.3), rel=1e-6)
    assert abs(legacy[r, j] - canonical) > 2.0


@pytest.mark.grass
@needs_grass
def test_ensure_twi_reuses_only_for_the_same_dem(tmp_path: Path) -> None:
    """F-C-175: a computed TWI is reused only when its sidecar names the same DEM and
    code; another DEM at the same path is recomputed, not reused."""
    z, g = _plane(rows=12, cols=12)
    R.write(tmp_path / "a.tif", z, g)
    out = tmp_path / "twi.tif"
    T.ensure_twi(tmp_path / "a.tif", out)
    t0 = out.stat().st_mtime_ns
    T.ensure_twi(tmp_path / "a.tif", out)
    assert out.stat().st_mtime_ns == t0
    R.write(tmp_path / "a.tif", z[:, ::-1], g)  # mirrored DEM, same file name
    T.ensure_twi(tmp_path / "a.tif", out)
    assert out.stat().st_mtime_ns != t0
    t, _ = R.read(out)
    assert t[6, 2] > t[6, 9]  # now wetter towards the west
    assert T.main(["--dem", str(tmp_path / "a.tif"), "--out", str(out), "--reuse"]) == 0
