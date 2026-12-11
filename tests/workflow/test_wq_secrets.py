# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""A user-created Work Queue password file can never be committed or copied into an
image (F-C-547): ``.gitignore`` and ``.dockerignore`` cover the names the password
helper and the docs use (``wq-password``, ``*.password``, the legacy
``.eemt-makeflow-password``) at any depth, and the workflow image's build-time guard
searches for the same names."""

from __future__ import annotations

import fnmatch
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from eemt_workflow import cli

pytestmark = pytest.mark.workflow

REPO = Path(__file__).resolve().parents[2]

#: Where a user following the docs might create the file, relative to the checkout
#: (sol/, eemt/ and src/ are copied into the workflow image).
SECRETS = [
    "wq-password",
    "sol/wq-password",
    "eemt/wq-password",
    "src/eemt_workflow/wq-password",
    "docker/workflow/wq-password",
    "runs/site-x/my-wq-password.txt",
    "sol/eemt.password",
    ".eemt-makeflow-password",
    "eemt/.eemt-makeflow-password",
]


def _patterns(path: Path) -> list[str]:
    lines = (ln.strip() for ln in path.read_text().splitlines())
    return [ln for ln in lines if ln and not ln.startswith("#")]


def _glob_regex(pattern: str) -> re.Pattern[str]:
    """Docker's .dockerignore matching (Go filepath.Match plus ``**``), anchored at
    the context root; a pattern that matches a directory excludes its contents."""
    out, i = "", 0
    while i < len(pattern):
        if pattern.startswith("**/", i):
            out, i = out + "(?:.*/)?", i + 3
        elif pattern.startswith("**", i):
            out, i = out + ".*", i + 2
        elif pattern[i] == "*":
            out, i = out + "[^/]*", i + 1
        elif pattern[i] == "?":
            out, i = out + "[^/]", i + 1
        else:
            out, i = out + re.escape(pattern[i]), i + 1
    return re.compile(f"{out}(?:/.*)?")


def dockerignored(path: str) -> bool:
    excluded = False
    for raw in _patterns(REPO / ".dockerignore"):
        negate = raw.startswith("!")
        pattern = raw[1:] if negate else raw
        if _glob_regex(pattern.strip("/")).fullmatch(path):
            excluded = not negate
    return excluded


def gitignored(path: str) -> bool:
    """.gitignore matching for the patterns that hold no inner slash: they match the
    base name of a path at any depth (gitignore(5))."""
    name = path.rsplit("/", 1)[-1]
    hit = False
    for raw in _patterns(REPO / ".gitignore"):
        negate = raw.startswith("!")
        pattern = (raw[1:] if negate else raw).removeprefix("**/").rstrip("/")
        if "/" in pattern:
            continue
        if fnmatch.fnmatchcase(name, pattern):
            hit = not negate
    return hit


@pytest.mark.parametrize("path", SECRETS)
def test_password_files_are_gitignored(path: str) -> None:
    assert gitignored(path), f"{path} could be committed (.gitignore)"


@pytest.mark.parametrize("path", SECRETS)
def test_password_files_stay_out_of_every_build_context(path: str) -> None:
    assert dockerignored(path), f"{path} would be sent to docker build"


@pytest.mark.skipif(shutil.which("git") is None, reason="no git")
def test_git_itself_ignores_the_password_files(tmp_path: Path) -> None:
    """The same check with git's own matcher, on a scratch repository holding only
    the checkout's .gitignore."""
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    shutil.copyfile(REPO / ".gitignore", tmp_path / ".gitignore")
    res = subprocess.run(
        ["git", "-C", str(tmp_path), "check-ignore", "--no-index", *SECRETS],
        capture_output=True,
        text=True,
        check=False,
    )
    assert sorted(res.stdout.split()) == sorted(SECRETS), res.stdout + res.stderr


def test_image_guard_searches_for_the_password_names() -> None:
    """docker/workflow/Dockerfile fails the build when a password file is in the
    image; its ``find -name`` patterns must cover every name above."""
    text = (REPO / "docker" / "workflow" / "Dockerfile").read_text()
    (line,) = [ln for ln in text.splitlines() if "find / -xdev" in ln]
    names = re.findall(r"-name '([^']+)'", line)
    for path in SECRETS:
        base = path.rsplit("/", 1)[-1]
        assert any(fnmatch.fnmatchcase(base, n) for n in names), (base, names)


def test_helper_default_is_covered_and_outside_the_checkout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    default = cli.default_password_path()
    assert REPO not in default.parents
    assert gitignored(default.name) and dockerignored(default.name)
