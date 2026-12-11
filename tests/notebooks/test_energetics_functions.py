# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The functions cell of notebooks/energetics.ipynb, run on fixed synthetic inputs,
and the core tree-top detector against the notebook's former SciPy detector.

The notebook needs the Gordon Gulch LiDAR data (not in the repository), so only its
functions cell (marked '# --- notebook functions ---') is executed here. Since wave 3
the equations are eemt_core.biomass (SDR-060 A); the cell only assembles the census
summary from them. The SciPy comparisons need the notebook environment (skipped
elsewhere).
"""

from __future__ import annotations

import ast
import json
import math
from pathlib import Path

import numpy as np
import pytest

from eemt_core import biomass as bm

ROOT = Path(__file__).resolve().parents[2]
NB = ROOT / "notebooks" / "energetics.ipynb"


def _functions_cell() -> str:
    cells = json.loads(NB.read_text())["cells"]
    return next(
        "".join(c["source"])
        for c in cells
        if c["cell_type"] == "code"
        and "# --- notebook functions ---" in "".join(c["source"])
    )


@pytest.fixture(scope="module")
def fns() -> dict:
    ns: dict = {"np": np, "math": math, "bm": bm, "EDGE_PX": bm.EDGE_PX}
    exec(compile(_functions_cell(), "energetics#functions", "exec"), ns)
    return ns


def test_no_equation_is_written_in_the_notebook() -> None:
    """F-C-509 / SDR-060 A: the census functions come from eemt_core.biomass; the
    notebook defines only the summary glue and writes no allometry or detector."""
    tree = ast.parse(_functions_cell())
    defs = {n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)}
    assert defs == {"searched_area_m2", "landscape_energy_summary"}
    assert not any(
        isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow) for n in ast.walk(tree)
    )
    text = NB.read_text()
    for gone in (
        "def detect_tree_tops",
        "def calculate_agb_jucker",
        "JUCKER_BIAS =",
        # the status cell must not claim the formulas are still in the notebook
        "still defined in this notebook",
        "does not have them yet",
    ):
        assert gone not in text
    assert "`eemt_core.biomass` (SDR-060 A); this notebook only calls them" in text
    for used in (
        "bm.treetop_local_maxima(",
        "bm.crown_diameter_from_height(",
        "bm.jucker_agb(",
        "bm.tree_energy(",
        "bm.pixel_centre(",
    ):
        assert used in text
    assert "+ 0.5) *" not in text  # no inline pixel-centre arithmetic


def test_landscape_summary_uses_the_given_area(fns) -> None:
    """F-C-509 (defined), F-C-510 / SDR-060 (2): density over the searched area."""
    pd = pytest.importorskip("pandas")

    trees = pd.DataFrame({"energy_mj": [100.0, 300.0]})
    s = fns["landscape_energy_summary"](trees, area_m2=2.0e4)  # 2 ha
    assert s["n_trees"] == 2 and s["total_energy_mj"] == 400.0
    assert s["energy_mj_per_ha"] == 200.0 and s["energy_mj_per_m2"] == 0.02
    assert s["area_km2"] == 0.02 and s["mean_tree_energy_mj"] == 200.0


def test_searched_area_excludes_edges_and_filled_cells(fns) -> None:
    """SDR-060 (2): A is the detection extent. 20 x 30 cells of 0.5 m, edge 4: the
    interior is 12 x 22 = 264 cells; 10 filled cells inside it and 5 in the edge strip
    (already outside) leave 254 cells = 63.5 m2."""
    fill = np.zeros((20, 30), dtype=bool)
    fill[8, 5:15] = True  # 10 interior cells
    fill[0, 0:5] = True  # 5 cells inside the edge strip
    area = fns["searched_area_m2"](fill.shape, 0.5, 4)
    assert area == 264 * 0.25
    assert fns["searched_area_m2"](fill.shape, 0.5, 4, exclude=fill) == 254 * 0.25
    assert (
        fns["searched_area_m2"](fill.shape, 0.5, 0, exclude=fill) == (600 - 15) * 0.25
    )
    assert not fill[0, 5]  # the input mask is not modified


# --- characterisation against the notebook's former detector (SciPy) ------------------


def _legacy_detect_tree_tops(chm_smooth, nd, windows, edge_px=4, exclude=None):
    """notebooks/energetics.ipynb detect_tree_tops as of wave 2 (821e23d, 00e780c)."""
    tops = np.zeros(chm_smooth.shape, dtype=bool)
    for h_min, h_max, win in windows:
        local_max = nd.maximum_filter(chm_smooth, size=win) == chm_smooth
        tops |= local_max & (chm_smooth >= h_min) & (chm_smooth < h_max)
    if exclude is not None:
        tops &= ~exclude
    if edge_px:
        tops[:edge_px, :] = tops[-edge_px:, :] = False
        tops[:, :edge_px] = tops[:, -edge_px:] = False
    labels, n = nd.label(tops, structure=np.ones((3, 3), dtype=bool))
    if n == 0:
        return tops
    rr, cc = np.nonzero(labels)
    lab = labels[rr, cc]
    order = np.argsort(lab, kind="stable")
    rr, cc, lab = rr[order], cc[order], lab[order]
    starts = np.r_[0, np.flatnonzero(np.diff(lab)) + 1]
    counts = np.diff(np.r_[starts, lab.size])
    out = np.zeros_like(tops)
    for s0, k in zip(starts, counts, strict=True):
        r_, c_ = rr[s0 : s0 + k], cc[s0 : s0 + k]
        i = int(np.argmin((r_ - r_.mean()) ** 2 + (c_ - c_.mean()) ** 2))
        out[r_[i], c_[i]] = True
    return out


@pytest.mark.parametrize("size", [1, 2, 3, 6, 7, 10, 14, 18, 22])
def test_running_maximum_equals_scipy(size: int) -> None:
    nd = pytest.importorskip("scipy.ndimage")
    rng = np.random.default_rng(size)
    a = rng.uniform(0.0, 30.0, (47, 61))
    np.testing.assert_array_equal(
        bm._max_filter(a, size), nd.maximum_filter(a, size=size)
    )


@pytest.mark.parametrize("seed", range(6))
def test_detector_equals_the_former_notebook_detector(seed: int) -> None:
    """Refactor check: on smoothed random canopies with flat plateaus (rounded heights)
    and a random fill mask, the core detector returns exactly the tops of the
    notebook's former SciPy implementation."""
    nd = pytest.importorskip("scipy.ndimage")
    rng = np.random.default_rng(seed)
    raw = rng.gamma(2.0, 4.0, (160, 140))
    chm = nd.gaussian_filter(raw, sigma=2.0)
    if seed % 2:
        chm = np.round(chm, 1)  # many equal-valued neighbours: plateaus
        chm[40:46, 50:57] = 12.0  # a large flat plateau
    fill = rng.random(chm.shape) < 0.02
    for exclude in (None, fill):
        got = bm.treetop_local_maxima(chm, exclude=exclude)
        want = _legacy_detect_tree_tops(chm, nd, bm.HEIGHT_WINDOWS, 4, exclude)
        assert got.sum() > 0
        np.testing.assert_array_equal(got, want)
