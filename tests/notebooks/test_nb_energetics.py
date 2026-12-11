# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/energetics.ipynb, static checks (it needs the Gordon Gulch LiDAR data to
run; its functions cell is executed in test_energetics_functions.py)."""

from __future__ import annotations

from nbcheck import NB_DIR, static_problems

NB = NB_DIR / "energetics.ipynb"


def test_static() -> None:
    """F-C-509 (helper defined), F-C-510 (no 2.6 km2), F-B-045 (no 1.02),
    F-C-513 (no absolute paths), F-C-512 (no ddof-0 SD) and the legacy forms."""
    assert static_problems(NB) == []


def test_hhv_table_is_the_documented_one() -> None:
    """F-C-512 / SDR-059: the nine documented values with their sources, no 'TBD',
    the corrected Lin reference."""
    text = NB.read_text()
    for v in (
        "20.02",
        "20.42",
        "20.89",
        "21.05",
        "19.95",
        "20.08",
        "20.17",
        "20.30",
        "19.38",
    ):
        assert v in text
    assert "TBD" not in text and "0.67" not in text
    assert "Lin, H. (2010)" in text and "14(1), 25" in text
