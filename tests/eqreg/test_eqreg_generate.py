# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Tests of ``eqreg build-index`` and ``eqreg render-findings``."""

from __future__ import annotations

import json
from pathlib import Path

from eqreg_data import REPO

from tools.eqreg import cli, findings, index, model


def test_index_is_deterministic_and_sorted(tree: Path) -> None:
    paths = model.Paths(tree)
    assert cli.main(["--root", str(tree), "build-index"]) == 0
    first = paths.index.read_bytes()
    assert cli.main(["--root", str(tree), "build-index"]) == 0
    assert paths.index.read_bytes() == first
    data = json.loads(first)
    assert data["schema"] == index.SCHEMA
    ids = [r["id"] for r in data["equations"]]
    assert ids == sorted(ids)
    assert [d["id"] for d in data["decisions"]] == ["SDR-001", "SDR-002"]
    assert first.endswith(b"\n")


def test_index_check_detects_drift(tree: Path) -> None:
    paths = model.Paths(tree)
    assert cli.main(["--root", str(tree), "build-index", "--check"]) == 1
    assert cli.main(["--root", str(tree), "build-index"]) == 0
    assert cli.main(["--root", str(tree), "build-index", "--check"]) == 0
    paths.index.write_text(paths.index.read_text() + " ")
    assert cli.main(["--root", str(tree), "build-index", "--check"]) == 1


def test_repository_index_is_current() -> None:
    paths = model.Paths(REPO)
    assert paths.index.read_text(encoding="utf-8") == index.render(paths)


def test_findings_render(tree: Path) -> None:
    text = findings.render(model.Paths(tree))
    assert text == findings.render(model.Paths(tree))
    assert "| SDR-002 | Second | proposed | (recommended A) | numeric |" in text
    assert "A \\| pipe in the title" in text
    assert "SDR-002 (proposed)" in text
    # Area A is listed before Area B
    assert text.index("### Area A") < text.index("### Area B")


def test_findings_check(tree: Path) -> None:
    assert cli.main(["--root", str(tree), "render-findings", "--check"]) == 1
    assert cli.main(["--root", str(tree), "render-findings"]) == 0
    assert cli.main(["--root", str(tree), "render-findings", "--check"]) == 0


def test_repository_findings_are_current() -> None:
    paths = model.Paths(REPO)
    assert paths.findings_md.read_text(encoding="utf-8") == findings.render(paths)
