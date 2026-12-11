# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""F-C-575: ``dem.pixel_latitude`` transforms in row blocks, with identical results.

The whole grid used to go through one ``TransformPoints`` call on a Python list
(about 385 bytes per cell at the peak: about 31 GB for the 80 M-cell SEAZ DEM). The
blocked version must give bit-identical latitudes for any block size and keep the
transient small. Needs the GDAL bindings (workflow image).
"""

from __future__ import annotations

import tracemalloc
from pathlib import Path

import numpy as np
import pytest

pytestmark = pytest.mark.grass

pytest.importorskip("osgeo.gdal")

from osgeo import osr  # noqa: E402

from eemt_workflow import daymet as D  # noqa: E402
from eemt_workflow import dem as M  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"


def _legacy_latitude(grid: R.Grid) -> np.ndarray:
    """The pre-fix implementation (54b75d0 dem.py:53-71): one call, whole grid."""
    src = osr.SpatialReference(wkt=grid.crs_wkt)
    dst = src.CloneGeogCS()
    for s in (src, dst):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    ct = osr.CoordinateTransformation(src, dst)
    x, y = grid.centres()
    xx, yy = np.meshgrid(x, y)
    pts = np.asarray(
        ct.TransformPoints(np.column_stack([xx.ravel(), yy.ravel()]).tolist())
    )
    return pts[:, 1].reshape(grid.shape)


def _grid(rows: int, cols: int, crs: str = "EPSG:32612") -> R.Grid:
    gt = (560000.0, 10.0, 0.0, 3660000.0, 0.0, -10.0)
    return R.Grid(gt, (rows, cols), R.crs_wkt(crs))


@pytest.mark.parametrize("block_cells", [1, 52, 53, 54, 1000, 10**9])
def test_blocked_latitude_is_identical(block_cells: int) -> None:
    g = _grid(37, 53)
    want = _legacy_latitude(g)
    got = M.pixel_latitude(g, block_cells=block_cells)
    assert got.shape == g.shape and got.dtype == np.float64
    assert np.array_equal(got, want)


def test_blocked_latitude_is_identical_on_mcn() -> None:
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    g = R.info(MCN)
    assert np.array_equal(M.pixel_latitude(g), _legacy_latitude(g))
    assert np.array_equal(M.pixel_latitude(g, block_cells=500), _legacy_latitude(g))


def test_latitude_transient_memory_is_bounded() -> None:
    """800 x 800 cells: the one-call version peaks near 246 MB of Python objects
    (385 B per cell); the blocked one stays near the block (65536 cells) plus the
    5 MB result."""
    g = _grid(800, 800)
    tracemalloc.start()
    try:
        M.pixel_latitude(g)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    assert peak < 48 * 2**20, f"peak {peak / 2**20:.1f} MiB"


def test_block_average_unchanged_by_the_transform_pieces(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The reference-elevation fallback's coordinate transform is cut into pieces
    too (its 512-row blocks were 5 M cells on the SEAZ DEM); the summation blocks
    are unchanged, so the result is bit-identical for any piece size."""
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    z, g = R.read(MCN)
    win = D.window_for_grid(g, buffer=1)
    monkeypatch.setattr(M, "TRANSFORM_BLOCK_CELLS", 10**9)
    ref, x, y = M.block_average(z, g, win)
    for piece in (1, 211, 212, 1000):
        monkeypatch.setattr(M, "TRANSFORM_BLOCK_CELLS", piece)
        got, gx, gy = M.block_average(z, g, win)
        assert np.array_equal(got, ref, equal_nan=True)
        assert np.array_equal(gx, x) and np.array_equal(gy, y)
