# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""F-C-580: the z-score animation caption states the years that have data and the
per-pixel sample size, not the number of years requested.

The case of tests/reports/test_zscore_animation.py::test_cli_exit_status: 2000-2003
requested, 2003 has no rasters and March 2001 is missing, so z uses 2 years in March
and 3 in the other months; the caption said "over 4 years".
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

import numpy as np
import pytest

from eemt_workflow import report_animation as A


def _stack() -> A.Stack:
    years = (2000, 2001, 2002, 2003)
    data = np.full((4, 12, 2, 3), np.nan)
    present = np.zeros((4, 12), dtype=bool)
    rng = np.random.default_rng(3)
    for yi in range(3):  # 2003: no rasters
        for mi in range(12):
            if (yi, mi) == (1, 2):  # March 2001 missing
                continue
            data[yi, mi] = rng.normal(10.0, 1.0, (2, 3))
            present[yi, mi] = True
    return A.Stack(years, data, present)


def test_year_counts() -> None:
    assert A.year_counts(_stack()) == (3, 2, 3)


def test_year_counts_ignore_pixel_months_without_z() -> None:
    """A pixel-month with one year has no z (< 2 years, dark grey), so its n = 1 is
    not a sample size of any z the frames show."""
    s = _stack()
    s.data[1:, 2] = np.nan  # March: 2000 only
    s.present[1:, 2] = False
    assert A.year_counts(s) == (3, 3, 3)
    s.data[1:] = np.nan  # every month: 2000 only
    s.present[1:] = False
    assert A.year_counts(s) == (1, 0, 0)
    cap = A.caption(1, 0.001, 5.0, 3.0, n_range=(0, 0))
    assert "z undefined everywhere" in cap and "n = 0" not in cap


def test_year_counts_without_data() -> None:
    s = A.Stack((2000,), np.full((1, 12, 2, 2), np.nan), np.zeros((1, 12), bool))
    assert A.year_counts(s) == (0, 0, 0)


def test_caption_states_years_with_data_and_per_pixel_n() -> None:
    cap = A.caption(3, 0.001, 5.0, 3.0, n_range=(2, 3))
    assert "over 4 years" not in cap
    assert "3 years have rasters" in cap and "n = 2–3 years per pixel" in cap


def test_caption_complete_record_unchanged() -> None:
    cap = A.caption(31, 0.001, 5.0, 3.0, n_range=(31, 31))
    assert "calendar month over 31 years (s: sample SD" in cap
    assert A.caption(31, 0.001, 5.0, 3.0) == cap


def test_render_frames_uses_the_counts(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    pytest.importorskip("matplotlib")
    seen: list[Any] = []
    real = A.caption

    def spy(*a: Any, **k: Any) -> str:
        seen.append((a, k))
        return real(*a, **k)

    monkeypatch.setattr(A, "caption", spy)
    stack = _stack()
    sub = A.Stack(stack.years[:2] + stack.years[3:], stack.data[[0, 1, 3]],
                  stack.present[[0, 1, 3]])  # fmt: skip
    an = A.anomalies(sub)
    frames = A.render_frames(sub, an, tmp_path, width_px=160, height_px=90, dpi=40)
    assert len(frames) == 36
    ((args, kw),) = seen
    assert args[0] == 2  # 2000 and 2001 have rasters, 2003 none
    # March has only 2000 (n = 1, no z): not part of the range of the z sample sizes
    assert kw["n_range"] == (2, 2)
    # every z drawn uses both years; March (one year) is dark grey, explained
    assert "calendar month over 2 years (s: sample SD" in real(*args, **kw)
