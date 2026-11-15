# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Tests of ``eqreg signoff``."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

from tools.eqreg import cli
from tools.eqreg.signoff import Commit, evaluate, trailers

STATUS = {"SDR-001": "approved", "SDR-002": "proposed", "SDR-008a": "approved"}


def commit(body: str) -> Commit:
    return Commit("0" * 40, body.splitlines()[0], body)


def test_trailers_only_from_last_paragraph() -> None:
    msg = (
        "FIX: x\n\nScience-output: yes in prose\n\nSDR: SDR-001\nScience-output: yes\n"
    )
    assert trailers(msg) == [("sdr", "SDR-001"), ("science-output", "yes")]
    assert trailers("FIX: only a subject") == []


def test_no_science_trailer_is_ignored() -> None:
    assert evaluate([commit("DOCS: x\n\nbody\n\nSDR: SDR-002\n")], STATUS) == []


def test_approved_sdr_passes() -> None:
    assert (
        evaluate(
            [commit("FIX: x\n\nbody\n\nScience-output: yes\nSDR: SDR-001\n")], STATUS
        )
        == []
    )
    assert (
        evaluate(
            [commit("FIX: x\n\nbody\n\nScience-output: YES\nSDR: SDR-008a\n")], STATUS
        )
        == []
    )


@pytest.mark.parametrize(
    ("trailer", "reason"),
    [
        ("SDR: SDR-002", "SDR-002 is proposed, not approved"),
        ("SDR: SDR-077", "SDR-077 is not in equations/decisions.toml"),
        ("Co-Authored-By: someone", "Science-output: yes without an SDR trailer"),
        ("SDR: SDR-001, SDR-002", "SDR-002 is proposed, not approved"),
    ],
)
def test_unapproved_or_missing_sdr_fails(trailer: str, reason: str) -> None:
    problems = evaluate(
        [commit(f"FIX: x\n\nbody\n\nScience-output: yes\n{trailer}\n")], STATUS
    )
    assert [p.reason for p in problems] == [reason]


def _git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True, text=True
    ).stdout


@pytest.mark.skipif(
    shutil.which("git") is None, reason="git is not installed in this environment"
)
def test_signoff_on_a_git_repository(
    tree: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    _git(tree, "init", "-q", "-b", "main")
    _git(tree, "-c", "user.name=t", "-c", "user.email=t@example.invalid", "add", "-A")
    _git(
        tree,
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@example.invalid",
        "commit",
        "-q",
        "-m",
        "base",
    )
    base = _git(tree, "rev-parse", "HEAD").strip()
    for msg in (
        "FIX: approved\n\nScience-output: yes\nSDR: SDR-001",
        "DOCS: unrelated",
    ):
        _git(
            tree,
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.invalid",
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            msg,
        )
    assert cli.main(["--root", str(tree), "signoff", "--base", base]) == 0
    _git(
        tree,
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@example.invalid",
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "FIX: not yet\n\nScience-output: yes\nSDR: SDR-002",
    )
    assert cli.main(["--root", str(tree), "signoff", "--base", base]) == 1
    assert "SDR-002 is proposed, not approved" in capsys.readouterr().out
