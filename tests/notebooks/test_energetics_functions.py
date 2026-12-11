# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The functions cell of notebooks/energetics.ipynb, run on fixed synthetic inputs.

The notebook itself needs the Gordon Gulch LiDAR data (not in the repository), so only
its functions cell (marked '# --- notebook functions ---') is executed here. Needs SciPy
(notebook environment); skipped elsewhere.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]


@pytest.fixture(scope="module")
def fns() -> dict:
    nd = pytest.importorskip("scipy.ndimage")
    pytest.importorskip("pandas")
    cells = json.loads((ROOT / "notebooks" / "energetics.ipynb").read_text())["cells"]
    src = next(
        "".join(c["source"])
        for c in cells
        if c["cell_type"] == "code"
        and "# --- notebook functions ---" in "".join(c["source"])
    )
    ns: dict = {
        "np": np,
        "math": math,
        "maximum_filter": nd.maximum_filter,
        "label": nd.label,
        "EDGE_PX": 4,
    }
    exec(compile(src, "energetics#functions", "exec"), ns)
    return ns


def test_plateau_gives_one_tree(fns) -> None:
    """F-C-536 / SDR-060 (1): a flat 3 x 4 plateau of maxima is one tree, not 12."""
    chm = np.zeros((30, 30))
    chm[10:13, 10:14] = 8.0  # plateau, 6-10 m height class
    chm[22, 22] = 12.0  # an isolated single-pixel top
    tops = fns["detect_tree_tops"](chm)
    assert tops.sum() == 2
    r, c = np.nonzero(tops)
    assert (22, 22) in set(zip(r.tolist(), c.tolist(), strict=True))
    assert any(10 <= rr <= 12 and 10 <= cc <= 13 for rr, cc in zip(r, c, strict=True))


def test_filled_cells_and_edges_are_excluded(fns) -> None:
    """Owner Q8 / SDR-060: no tree top on filled (nearest-neighbour) cells or edges."""
    chm = np.zeros((30, 30))
    chm[15, 15] = 9.0
    chm[2, 2] = 9.0  # inside the 4-pixel edge strip
    fill = np.zeros_like(chm, dtype=bool)
    assert fns["detect_tree_tops"](chm).sum() == 1
    fill[15, 15] = True
    assert fns["detect_tree_tops"](chm, exclude=fill).sum() == 0


def test_jucker_bias_is_the_source_expression(fns) -> None:
    """F-B-045 / SDR-057: exp(0.204^2 / 2) = 1.021026, not 1.02."""
    assert fns["JUCKER_BIAS"] == math.exp(0.204**2 / 2.0)
    agb = fns["calculate_agb_jucker"](10.0, 5.0)
    assert agb == pytest.approx(0.109 * 50.0**1.79 * 1.0210259958, rel=1e-9)
    # Height-only form with CD = 1.2 H^0.6 (SDR-058): 0.1542 H^2.864
    h = 20.0
    cd = fns["crown_diameter_from_height"](h)
    assert fns["calculate_agb_jucker"](h, cd) == pytest.approx(
        0.109 * 1.2**1.79 * math.exp(0.204**2 / 2) * h**2.864, rel=1e-12
    )


def test_landscape_summary_uses_the_given_area(fns) -> None:
    """F-C-509 (defined), F-C-510 / SDR-060 (2): density over the searched area."""
    import pandas as pd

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
