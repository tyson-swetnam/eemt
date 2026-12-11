# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_core.biomass (wave 3): the landscape-energetics equations moved out of
notebooks/energetics.ipynb (SDR-057 A, SDR-058 A, SDR-060 A; F-C-509, F-B-045,
F-C-536).

Oracles are hand computations with ``math`` from the source expressions and the worked
numbers of the decision records, plus fixed raster fixtures for the tree-top detector
(a constant plateau, a single peak, a peak on the 4-pixel border, filled cells, the
height classes and the window sizes) and a brute-force running maximum with explicit
index reflection. The comparison with the notebook's former SciPy detector is in
tests/notebooks/test_energetics_functions.py (it needs SciPy).
"""

from __future__ import annotations

import inspect
import json
import math
import struct
import tomllib
from pathlib import Path

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st
from hypothesis.extra import numpy as hnp

from eemt_core import biomass as bm
from eemt_core._registry import REGISTRY

PROP = settings(deadline=None, max_examples=150)
CF = math.exp(0.204**2 / 2.0)

ROWS = {
    "biomass.backtransform_correction": bm.backtransform_correction,
    "biomass.crown_diameter_from_height": bm.crown_diameter_from_height,
    "biomass.jucker_agb": bm.jucker_agb,
    "biomass.tree_energy": bm.tree_energy,
    "biomass.landscape_energy_sum": bm.landscape_energy_sum,
    "biomass.energy_density": bm.energy_density,
    "biomass.density_rasterisation": bm.energy_density_mj_per_ha,
    "biomass.pixel_centre_georef": bm.pixel_centre,
    "biomass.treetop_local_maxima": bm.treetop_local_maxima,
}


@pytest.mark.parametrize("rid", sorted(ROWS))
def test_registered(rid: str) -> None:
    fn = ROWS[rid]
    assert REGISTRY[rid] is fn and rid in fn.__eemt_equations__
    assert fn.__name__ in bm.__all__
    assert "Source" in (inspect.getdoc(fn) or "")
    assert "return" in inspect.get_annotations(fn)


def test_module_registers_only_these_rows() -> None:
    mine = {rid for rid, fn in REGISTRY.items() if fn.__module__ == bm.__name__}
    assert mine == set(ROWS)


# --- allometry ------------------------------------------------------------------------


def test_backtransform_correction() -> None:
    """SDR-057 A: exp(0.204^2/2) = 1.021026, not 1.02 (F-B-045)."""
    assert bm.backtransform_correction(0.204) == CF
    assert round(float(bm.backtransform_correction(0.204)), 6) == 1.021026
    assert bm.backtransform_correction(0.0) == 1.0


def test_jucker_agb_hand_values() -> None:
    # Jucker et al. 2017 Eq. 7 by hand
    assert bm.jucker_agb(10.0, 5.0) == pytest.approx(0.109 * 50.0**1.79 * CF, rel=1e-14)
    # SDR-057 effect table: H 8.6 m, CD 4.3 m -> 71.31 kg; H 20 m, CD 7.24 m -> 820.80
    assert bm.jucker_agb(8.6, 4.3) == pytest.approx(71.306, abs=5e-3)
    assert bm.jucker_agb(20.0, 7.24) == pytest.approx(820.80, abs=5e-2)


def test_crown_diameter_and_height_only_model() -> None:
    """SDR-058 A: CD = 1.2 H^0.6, so AGB = 0.109 1.2^1.79 CF H^2.864
    (= 0.1542 H^2.864)."""
    assert bm.crown_diameter_from_height(10.0) == pytest.approx(
        1.2 * 10.0**0.6, rel=1e-15
    )
    assert bm.crown_diameter_from_height(8.6) == pytest.approx(4.364, abs=5e-4)
    for h in (3.0, 8.6, 20.0, 34.9):
        agb = bm.jucker_agb(h, bm.crown_diameter_from_height(h))
        assert agb == pytest.approx(0.109 * 1.2**1.79 * CF * h**2.864, rel=1e-12)
    assert 0.109 * 1.2**1.79 * CF == pytest.approx(0.1542, abs=1e-4)


# --- energy ---------------------------------------------------------------------------


def test_tree_and_landscape_energy() -> None:
    assert bm.tree_energy(100.0, 20.25) == 2025.0
    # registry biomass.landscape_energy_sum L: 28754e3 kg * 20.25 MJ/kg = 5.822685e8 MJ
    assert bm.tree_energy(28754e3, 20.25) == pytest.approx(5.822685e8, rel=1e-12)
    assert bm.landscape_energy_sum(1.0, 2.0, 3.0) == 6.0
    assert bm.landscape_energy_sum() == 0.0
    e = np.array([100.0, 300.0, 50.5])
    assert bm.landscape_energy_sum(*e) == 450.5
    # arrays broadcast: one landscape per element
    got = bm.landscape_energy_sum(np.array([1.0, 2.0]), np.array([10.0, 20.0]))
    np.testing.assert_array_equal(got, [11.0, 22.0])
    # linearity (registry property E): sum(AGB_i h) = h sum(AGB_i)
    agb = np.array([12.5, 70.0, 820.8])
    assert bm.landscape_energy_sum(*bm.tree_energy(agb, 20.25)) == pytest.approx(
        20.25 * agb.sum(), rel=1e-15
    )


def test_energy_density_units() -> None:
    """SDR-060 A: E / A with explicit unit conversions."""
    assert bm.energy_density(400.0, 2.0e4) == 0.02  # MJ m-2
    assert bm.energy_density_mj_per_ha(400.0, 2.0e4) == 200.0  # 2 ha
    # SDR-060 effect: the published 5.822634e8 MJ over 260 ha = 2.2395e6 MJ/ha
    assert bm.energy_density_mj_per_ha(5.822634e8, 2.6e6) == pytest.approx(
        2.2395e6, rel=1e-4
    )
    # = 224 MJ m-2, the Lean comment's corrected figure (SDR-060 (3))
    assert bm.energy_density(5.822634e8, 2.6e6) == pytest.approx(224.0, rel=1e-3)


def test_pixel_centre_census_anchors() -> None:
    """Registry biomass.pixel_centre_georef, checked on the published census: CHM
    origin (457358.125, 4431077.0), 0.5 m cells. The first tree (col 4, row 4) is at
    457358.125 + 4.5 * 0.5 = 457360.375 and 4431077.0 - 4.5 * 0.5 = 4431074.75; the
    last column (8675) centre is 457358.125 + 8675.5 * 0.5 = 461695.875. Every value
    is exact in binary, so equality is exact."""
    assert bm.pixel_centre(457358.125, 0.5, 4) == 457360.375
    assert bm.pixel_centre(4431077.0, -0.5, 4) == 4431074.75
    assert bm.pixel_centre(457358.125, 0.5, 8675) == 461695.875
    # integer index arrays (np.nonzero) give float64, in input order (no flip)
    cols = np.array([0, 1, 2], dtype=np.int64)
    got = bm.pixel_centre(100.0, 10.0, cols)
    assert got.dtype == np.float64 and got.tolist() == [105.0, 115.0, 125.0]
    rows = np.array([0, 3])
    assert bm.pixel_centre(500.0, -10.0, rows).tolist() == [495.0, 465.0]
    # the notebook's former inline form, bit for bit
    rng = np.random.default_rng(7)
    idx = rng.integers(0, 9000, 1000)
    c, a = 457358.125, 0.5
    np.testing.assert_array_equal(bm.pixel_centre(c, a, idx), c + (idx + 0.5) * a)


def test_scalar_contract() -> None:
    h32 = np.array([5.0, np.nan], dtype=np.float32)
    for got in (
        bm.crown_diameter_from_height(h32),
        bm.jucker_agb(h32, np.float32(3.0)),
        bm.tree_energy(h32, np.float32(20.0)),
        bm.energy_density(h32, np.float32(2.0)),
        bm.energy_density_mj_per_ha(h32, np.float32(2.0)),
        bm.landscape_energy_sum(h32, h32),
        bm.backtransform_correction(h32),
    ):
        assert got.dtype == np.float32
        assert np.isnan(got[1]) and np.isfinite(got[0])
    assert isinstance(bm.jucker_agb(10.0, 5.0), np.floating)
    assert bm.jucker_agb(np.ones((2, 1)), np.ones(3)).shape == (2, 3)


@PROP
@given(st.floats(0.5, 40.0), st.floats(0.5, 40.0))
def test_agb_monotone_in_height(a: float, b: float) -> None:
    lo, hi = min(a, b), max(a, b)
    f = lambda h: bm.jucker_agb(h, bm.crown_diameter_from_height(h))  # noqa: E731
    assert f(lo) <= f(hi)


# --- running maximum ------------------------------------------------------------------


def _brute_max(a: np.ndarray, size: int) -> np.ndarray:
    """size x size running maximum with half-sample symmetric reflection, by loops."""
    n, m = a.shape
    before = size // 2

    def refl(i: int, k: int) -> int:
        period = 2 * k
        i %= period
        return i if i < k else period - 1 - i

    out = np.empty_like(a)
    for i in range(n):
        for j in range(m):
            out[i, j] = max(
                a[refl(i - before + di, n), refl(j - before + dj, m)]
                for di in range(size)
                for dj in range(size)
            )
    return out


@PROP
@given(
    hnp.arrays(
        np.float64,
        hnp.array_shapes(min_dims=2, max_dims=2, min_side=1, max_side=9),
        elements=st.floats(0, 40),
    ),
    st.integers(1, 8),
)
def test_running_maximum_matches_brute_force(a: np.ndarray, size: int) -> None:
    if size // 2 > min(a.shape) or size - 1 - size // 2 > min(a.shape):
        return  # a window wider than the raster: not a case the detector meets
    np.testing.assert_array_equal(bm._max_filter(a, size), _brute_max(a, size))


# --- tree-top detector: fixtures ----------------------------------------------------


def _tops(tops: np.ndarray) -> set[tuple[int, int]]:
    return {(int(r), int(c)) for r, c in zip(*np.nonzero(tops), strict=True)}


def test_constant_plateau_is_one_tree() -> None:
    """SDR-060 A (1) / F-C-536: a flat 3 x 4 plateau of maxima is one top (legacy: 12),
    the member nearest the centroid (11, 11.5): (11, 11) and (11, 12) tie, the first
    in row-major order wins."""
    chm = np.zeros((30, 30))
    chm[10:13, 10:14] = 8.0  # 6-10 m class, window 10
    chm[22, 22] = 12.0  # isolated single-pixel top
    assert _tops(bm.treetop_local_maxima(chm)) == {(11, 11), (22, 22)}


def test_diagonal_plateau_is_connected() -> None:
    chm = np.zeros((20, 20))
    chm[8, 8] = chm[9, 9] = chm[10, 10] = 5.0  # 8-connected diagonal
    assert _tops(bm.treetop_local_maxima(chm)) == {(9, 9)}


def test_single_peak_and_border() -> None:
    chm = np.zeros((30, 30))
    chm[15, 15] = 9.0
    chm[2, 2] = 9.0  # inside the 4-pixel edge strip
    chm[15, 26] = 9.0  # last allowed column is 25 (30 - 4 - 1)
    chm[25, 25] = 9.0  # inside on both axes
    assert _tops(bm.treetop_local_maxima(chm)) == {(15, 15), (25, 25)}
    assert _tops(bm.treetop_local_maxima(chm, edge_px=0)) == {
        (15, 15),
        (2, 2),
        (15, 26),
        (25, 25),
    }


def test_filled_cells_are_excluded() -> None:
    """Owner Q8 / SDR-060: no top on a filled (nearest-neighbour) cell."""
    chm = np.zeros((30, 30))
    chm[15, 15] = 9.0
    fill = np.zeros_like(chm, dtype=bool)
    assert bm.treetop_local_maxima(chm, exclude=fill).sum() == 1
    fill[15, 15] = True
    assert bm.treetop_local_maxima(chm, exclude=fill).sum() == 0
    assert not fill[0, 0]  # the mask is not modified


def test_height_classes() -> None:
    chm = np.zeros((40, 40))
    chm[10, 10] = 2.9  # below the 3 m floor
    chm[10, 25] = 35.0  # at the 35 m ceiling (classes are [h_min, h_max))
    chm[25, 10] = 3.0  # lowest class
    chm[25, 25] = 34.99  # highest class
    assert _tops(bm.treetop_local_maxima(chm)) == {(25, 10), (25, 25)}


def test_window_grows_with_height() -> None:
    """3-6 m class: window 6 (offsets -3..+2); 10-15 m class: window 14 (-7..+6)."""
    low = np.zeros((30, 30))
    low[15, 12] = 4.0
    low[15, 16] = 3.5  # 4 px east: outside the 6-px window of the lower peak
    assert _tops(bm.treetop_local_maxima(low)) == {(15, 12), (15, 16)}
    high = np.zeros((30, 30))
    high[15, 12] = 12.0
    high[15, 16] = 11.5  # inside the 14-px window: not a top
    assert _tops(bm.treetop_local_maxima(high)) == {(15, 12)}


def test_search_mask() -> None:
    """SDR-060 A (2): 20 x 30 cells, edge 4 -> 12 x 22 = 264 cells; 10 filled cells
    inside and 5 in the strip leave 254."""
    fill = np.zeros((20, 30), dtype=bool)
    fill[8, 5:15] = True
    fill[0, 0:5] = True
    assert bm.search_mask(fill.shape, 4).sum() == 264
    assert bm.search_mask(fill.shape, 4, fill).sum() == 254
    assert bm.search_mask(fill.shape, 0, fill).sum() == 600 - 15
    with pytest.raises(ValueError):
        bm.search_mask((3, 3), 1, np.zeros((2, 2), dtype=bool))


def test_detector_rejects_bad_input() -> None:
    with pytest.raises(ValueError):
        bm.treetop_local_maxima(np.zeros(5))
    with pytest.raises(ValueError):
        bm.treetop_local_maxima(np.full((10, 10), np.nan))
    assert not bm.treetop_local_maxima(np.zeros((10, 10))).any()


# --- registry bijection and the core contract on the reference-vector inputs -------

REPO = Path(__file__).resolve().parents[2]
SCALAR_ROWS = sorted(r for r in ROWS if r != "biomass.treetop_local_maxima")


def test_registry_symbols_are_the_module_functions() -> None:
    """equations/registry.toml code.python symbols naming eemt_core.biomass agree with
    the decorated functions both ways."""
    reg = tomllib.loads((REPO / "equations" / "registry.toml").read_text())
    named = {}
    for row in reg["equation"]:
        py = row.get("code", {}).get("python", {})
        mod, _, name = str(py.get("symbol", "")).partition(":")
        if mod == "eemt_core.biomass" and py.get("status") != "n/a":
            named[row["id"]] = name
    assert named == {rid: fn.__name__ for rid, fn in ROWS.items()}


def _columns(rid: str) -> list[np.ndarray]:
    data = json.loads((REPO / "equations/refvec/biomass-support.json").read_text())
    (e,) = [x for x in data["equations"] if x["id"] == rid]

    def f(bits: str) -> float:
        return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]

    return [
        np.array([f(c["in"][n]["bits"]) for c in e["cases"]], dtype=np.float64)
        for n in e["inputs"]
    ]


@pytest.mark.parametrize("rid", SCALAR_ROWS)
def test_contract_on_vector_inputs(rid: str) -> None:
    fn = ROWS[rid]
    cols = _columns(rid)
    before = [c.copy() for c in cols]
    with np.errstate(all="raise"):
        ref = np.asarray(fn(*cols))
    for b, c in zip(before, cols, strict=True):
        np.testing.assert_array_equal(b, c)
    for i in range(len(cols)):
        poisoned = [c.copy() for c in cols]
        poisoned[i][0] = np.nan
        got = np.broadcast_to(fn(*poisoned), cols[0].shape)
        assert np.isnan(got[0])
        np.testing.assert_array_equal(got[1:], np.broadcast_to(ref, got.shape)[1:])
    got32 = np.asarray(fn(*[c.astype(np.float32) for c in cols]))
    assert got32.dtype == np.float32
    col = np.asarray(fn(*[c[:, None] for c in cols]))
    assert col.shape == (cols[0].size, 1)
