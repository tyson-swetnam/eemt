# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Daymet grid indexing (src/eemt_workflow/daymet.py), SDR-064 A.

Reference points come from the S1 execution record
(eemt-validation-inputs/s1-artifacts/data-and-toolchains/daymet/grid.log): PROJ 9.8.1
transforms and the Daymet single-pixel service (+480 m from a centre returns the same
cell, +520 m the neighbour; centre of col 3985, row 5672 at (-575250, -688000)).
"""

from __future__ import annotations

import math

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_workflow import daymet as D

prop = pytest.mark.property
SET = settings(max_examples=200, deadline=None)


# ------------------------------------------------------------------- projection


@pytest.mark.parametrize(
    ("lon", "lat", "x", "y"),
    [
        # grid.log: "g2l of (35.802997,-106.624036): -575071.13 -688303.76" (PROJ 9.8.1)
        (-106.624036, 35.802997, -575071.13, -688303.76),
        # grid.log: PROJ inverse of the centre of col 3985, row 5672 (6-decimal degrees)
        (-106.626365, 35.805702, -575250.0, -688000.0),
        (-106.614894, 35.806446, -574250.0, -688000.0),
        (-106.627278, 35.815046, -575250.0, -687000.0),
    ],
)
def test_lcc_forward_matches_proj(lon: float, lat: float, x: float, y: float) -> None:
    gx, gy = D.lcc_forward(lon, lat)
    # 1e-6 degree of the recorded inverse is about 0.1 m; the forward value is 0.01 m.
    assert abs(gx - x) < 0.15 and abs(gy - y) < 0.15


def test_lcc_forward_origin_and_arrays() -> None:
    x, y = D.lcc_forward(-100.0, 42.5)
    assert abs(x) < 1e-6 and abs(y) < 1e-6
    xs, ys = D.lcc_forward(np.array([-110.0, -90.0]), np.array([40.0, 40.0]))
    assert xs.shape == (2,) and math.isclose(xs[0], -xs[1], rel_tol=1e-12)
    assert math.isclose(ys[0], ys[1], rel_tol=1e-12)


# ------------------------------------------------------------------- grid index


def test_grid_index_s1_cells() -> None:
    assert D.grid_index(-575250.0, -688000.0) == (3985, 5672)
    assert D.grid_index(-575250.0 + 480.0, -688000.0) == (3985, 5672)
    assert D.grid_index(-575250.0 + 520.0, -688000.0) == (3986, 5672)
    assert D.grid_index(-575250.0, -688000.0 + 480.0) == (3985, 5672)
    assert D.grid_index(-575250.0, -688000.0 + 520.0) == (3985, 5671)
    # mcn_10m extent in LCC (grid.log): cols 3984..3986, rows 5671..5673.
    cols, rows = D.grid_index(
        np.array([-576229.01, -573913.43]), np.array([-687222.50, -689385.19])
    )
    assert cols.tolist() == [3984, 3986] and rows.tolist() == [5671, 5673]


def test_grid_index_edges_and_legacy_witness() -> None:
    assert D.grid_index(D.X0_M, D.Y0_M) == (0, 0)
    assert D.grid_index(3252750.0, D.Y0_M - 1000.0 * 8074) == (7813, 8074)
    # Half-way between two centres belongs to the eastern/southern cell.
    assert D.grid_index(D.X0_M + 500.0, D.Y0_M - 500.0) == (1, 1)
    assert D.grid_index(D.X0_M + 499.999, D.Y0_M - 499.999) == (0, 0)
    # Legacy step 999.872 m put x0 + 3985000 + 490 into column 3986 (F-C-250).
    assert D.grid_index(D.X0_M + 3985000.0 + 490.0, 0.0).col == 3985
    for x, y in [(D.X0_M - 501.0, 0.0), (0.0, D.Y0_M + 501.0), (3253251.0, 0.0)]:
        with pytest.raises(ValueError):
            D.grid_index(x, y)
    assert D.grid_index(D.X0_M - 501.0, 0.0, strict=False).col == -1
    with pytest.raises(ValueError):
        D.grid_index(np.nan, 0.0)


@prop
@SET
@given(
    st.integers(0, D.NCOLS - 1),
    st.integers(0, D.NROWS - 1),
    st.floats(-499.999, 499.999),
    st.floats(-499.999, 499.999),
)
def test_grid_index_nearest_centre(i: int, j: int, dx: float, dy: float) -> None:
    x = D.X0_M + 1000.0 * i + dx
    y = D.Y0_M - 1000.0 * j + dy
    assert D.grid_index(x, y) == (i, j)


# ----------------------------------------------------------------------- window


def test_bbox_window_se_arizona() -> None:
    # Registry row support.daymet_bbox_window: rows 5972..6083 are needed; the legacy
    # two-corner request (with its 2-cell buffer) was 5980..6074 and missed rows.
    w = D.bbox_window(-111.27, 31.63, -110.38, 32.57, buffer=0)
    assert (w.row_min, w.row_max) == (5972, 6083)
    corners = [(-111.27, 31.63), (-110.38, 32.57), (-111.27, 32.57), (-110.38, 31.63)]
    for lon, lat in corners:
        c, r = D.grid_index(*D.lcc_forward(lon, lat))
        assert w.col_min <= c <= w.col_max and w.row_min <= r <= w.row_max
    wb = D.bbox_window(-111.27, 31.63, -110.38, 32.57)  # default buffer: 1 cell
    assert wb == (w.row_min - 1, w.row_max + 1, w.col_min - 1, w.col_max + 1)


def test_bbox_window_straddling_central_meridian() -> None:
    w = D.bbox_window(-101.0, 40.0, -99.0, 41.0, buffer=0)
    _, r_meridian = D.grid_index(*D.lcc_forward(-100.0, 40.0))
    _, r_corner = D.grid_index(*D.lcc_forward(-101.0, 40.0))
    assert r_meridian > r_corner  # the southern parallel dips lowest at -100 degrees
    assert w.row_max == r_meridian


def test_bbox_window_clamps_and_rejects() -> None:
    full = D.Window(0, D.NROWS - 1, 0, D.NCOLS - 1)
    assert D.bbox_window(-180.0, 5.0, -10.0, 85.0, buffer=3) == full
    for bad in [
        (-110.0, 32.0, -111.0, 33.0),
        (-110.0, 33.0, -109.0, 32.0),
        (math.nan, 32.0, -109.0, 33.0),
        (-110.0, -90.0, -109.0, 33.0),
    ]:
        with pytest.raises(ValueError):
            D.bbox_window(*bad)
    with pytest.raises(ValueError):
        D.bbox_window(-110.0, 32.0, -109.0, 33.0, buffer=-1)
    with pytest.raises(ValueError):
        D.bbox_window(100.0, -60.0, 110.0, -50.0)  # far outside the grid


@prop
@SET
@given(
    st.floats(-125.0, -70.0),
    st.floats(25.0, 48.0),
    st.floats(0.01, 5.0),
    st.floats(0.01, 3.0),
    st.lists(
        st.tuples(st.floats(0.0, 1.0), st.floats(0.0, 1.0)), min_size=1, max_size=50
    ),
)
def test_bbox_window_covers_every_point(
    w: float, s: float, dlon: float, dlat: float, pts: list[tuple[float, float]]
) -> None:
    e, n = w + dlon, s + dlat
    win = D.bbox_window(w, s, e, n, buffer=0)
    lon = np.array([w + u * dlon for u, _ in pts] + [w, e, w, e])
    lat = np.array([s + v * dlat for _, v in pts] + [s, s, n, n])
    # Boxes near the east edge of the strategy (lon -70 + 5 at lat 25) extend past the
    # last Daymet column; bbox_window clamps to the grid, so clamp the points too.
    cols, rows = D.grid_index(*D.lcc_forward(lon, lat), strict=False)
    cols = np.clip(cols, 0, D.NCOLS - 1)
    rows = np.clip(rows, 0, D.NROWS - 1)
    assert cols.min() >= win.col_min and cols.max() <= win.col_max
    assert rows.min() >= win.row_min and rows.max() <= win.row_max


def test_bbox_window_past_the_east_edge_is_clamped() -> None:
    """The falsifying example hypothesis found for the test above (w=-70, s=25,
    dlon=4, dlat=1): part of the box lies east of the last Daymet column."""
    win = D.bbox_window(-70.0, 25.0, -66.0, 26.0, buffer=0)
    assert win.col_max == D.NCOLS - 1


def test_cell_centres_round_trip() -> None:
    w = D.Window(5669, 5675, 3982, 3988)  # the committed 7x7 S1 fixture
    xs, ys = D.cell_centres(w)
    assert xs[0] == -4560250.0 + 1000.0 * 3982 and ys[-1] == 4984000.0 - 1000.0 * 5675
    assert xs.shape == (7,) and ys.shape == (7,)
    cols, rows = D.grid_index(xs, ys)
    assert cols.tolist() == list(range(3982, 3989))
    assert rows.tolist() == list(range(5669, 5676))
