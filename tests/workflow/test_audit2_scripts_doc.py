# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The one-year EEMT scripts document every exit status of the year CLI.

``eemt_workflow.drivers.run_year`` exits 0 (all checks pass), 2 (a check fails), 3
(existing outputs of other provenance) or 4 (an input is refused, ``EXIT_BAD_INPUT``:
non-metre DEM, missing or partial elevation.nc / Daymet coverage, F-C-571..573). The
script docstrings said only "0 on success, 2 when a check fails". Pure Python: reads
the docstrings with ``ast``, imports nothing from the scripts.
"""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

from eemt_workflow import drivers as DR

REPO = Path(__file__).resolve().parents[2]
SMOKE = REPO / "scripts" / "eemt_smoke_test.py"
DELEGATING = (
    REPO / "scripts" / "seaz_eemt_streaming.py",
    REPO / "pinaleno" / "scripts" / "eemt_pinaleno_year.py",
)


def _doc(path: Path) -> str:
    doc = ast.get_docstring(ast.parse(path.read_text()))
    assert doc is not None, path
    return " ".join(doc.split())


def test_exit_codes_are_the_documented_ones() -> None:
    assert (DR.EXIT_OK, DR.EXIT_FAILED_CHECKS, DR.EXIT_PROVENANCE) == (0, 2, 3)
    assert DR.EXIT_BAD_INPUT == 4


def test_smoke_test_docstring_lists_every_exit_status() -> None:
    doc = _doc(SMOKE)
    assert "Exit status 0 on success, 2 when a check fails." not in doc
    for phrase in (
        "0 when every check passes",
        "2 when a check fails",
        "3 when existing outputs",
        "4 when an input is refused",
    ):
        assert phrase in doc, phrase


@pytest.mark.parametrize("path", DELEGATING, ids=lambda p: p.name)
def test_other_year_scripts_point_at_the_exit_statuses(path: Path) -> None:
    doc = _doc(path)
    assert "exit statuses" in doc and "eemt_smoke_test.py" in doc
