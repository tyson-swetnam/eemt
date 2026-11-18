# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Fixtures for the reference-vector consumers.

Loads every ``equations/refvec/*.json`` once per session and checks the files' shape, so
a test module that reads vectors can rely on ``schema``, ``tolerance`` and bit-pattern
numbers being present. The helpers live in ``refvec_data.py`` (importable from the test
modules, because this directory is on ``sys.path`` under pytest's default import mode).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path
from typing import Any

import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
for p in (str(HERE), str(REPO)):
    if p not in sys.path:
        sys.path.insert(0, p)

import refvec_data  # noqa: E402

BITS = re.compile(r"^0x[0-9a-f]{16}$")


@pytest.fixture(scope="session")
def refvec_files() -> dict[str, dict[str, Any]]:
    """name -> parsed file, for every vector file (index excluded)."""
    files = {name: refvec_data.load_file(name) for name in refvec_data.family_files()}
    assert files, f"no vector files in {refvec_data.REFVEC}"
    for name, data in files.items():
        assert data.get("schema") == "eemt-refvec/1", name
        for e in data["equations"]:
            assert set(e["tolerance"]) == {"rel", "abs"}, (name, e["lean_decl"])
            for c in e["cases"]:
                for side in ("in", "out"):
                    for v in c[side].values():
                        assert BITS.match(v["bits"]), (name, e["lean_decl"], c["name"])
    return files


@pytest.fixture(scope="session")
def refvec_index() -> dict[str, Any]:
    return refvec_data.load_file("index.json")


@pytest.fixture(scope="session")
def legacy_entries(
    refvec_files: dict[str, dict[str, Any]],
) -> dict[tuple[str, str], dict[str, Any]]:
    """(file name, lean_decl) -> entry for every ``*_legacy.json`` equation."""
    return {
        (name, e["lean_decl"]): e
        for name, data in refvec_files.items()
        if name.endswith("_legacy.json")
        for e in data["equations"]
    }


@pytest.fixture(scope="session")
def registry() -> dict[str, dict[str, Any]]:
    return refvec_data.registry_rows()
