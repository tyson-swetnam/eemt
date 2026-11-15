# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Fixtures for the eqreg tests.

Puts the repository root on sys.path so that ``tools.eqreg`` imports.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from eqreg_data import make_tree  # noqa: E402


@pytest.fixture
def tree(tmp_path: Path) -> Path:
    """A repository root with valid registry, decisions, findings, audit, refvec."""
    return make_tree(tmp_path)
