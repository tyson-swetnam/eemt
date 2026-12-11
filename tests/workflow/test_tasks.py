# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The GRASS task scripts and ``eemt-task`` (src/eemt_workflow/{tasks,task_cli}),
checked without GRASS: shell guards, the ``grass --tmp-project`` command and the
argument mapping of each task."""

from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path

import pytest

from eemt_workflow import task_cli

pytestmark = pytest.mark.workflow

SCRIPTS = sorted(task_cli.TASKS_DIR.glob("*.sh"))


def test_scripts_are_packaged() -> None:
    names = {p.name for p in SCRIPTS}
    assert {"rsun_prep.sh", "rsun_day.sh", "rsum.sh"} <= names


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_shell_guards(script: Path) -> None:
    """F-C-008, F-C-009, F-C-013, F-C-019, F-C-021, F-C-067, F-C-070, F-C-073:
    strict mode, no shared or random GRASS state, no wildcard removal."""
    text = script.read_text()
    assert "set -euo pipefail" in text
    assert "trap " in text and " EXIT" in text
    for banned in ("$RANDOM", "g.mremove", "sol_data", "GISDBASE", "GISRC", "rm -rf"):
        assert banned not in text, banned
    assert not re.search(r'g\.remove[^\n]*"\*"', text)
    assert "r.sun.mp" not in text  # F-C-068


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_bash_syntax(script: Path) -> None:
    if shutil.which("bash") is None:
        pytest.skip("no bash")
    subprocess.run(["bash", "-n", str(script)], check=True)


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_usage_error_without_arguments(script: Path) -> None:
    """F-C-072: missing arguments are an error, not an empty r.sun value."""
    if shutil.which("bash") is None:
        pytest.skip("no bash")
    res = subprocess.run(["bash", str(script)], capture_output=True, text=True)
    assert res.returncode == 64
    assert "usage" in res.stderr


@pytest.fixture
def captured(monkeypatch: pytest.MonkeyPatch) -> list[list[str]]:
    calls: list[list[str]] = []
    monkeypatch.setattr(task_cli, "_run", lambda cmd: calls.append(list(cmd)) or 0)
    return calls


def test_grass_command_uses_a_temporary_project(captured, tmp_path: Path) -> None:
    dem = tmp_path / "dem.tif"
    assert (
        task_cli.main(
            ["rsun-prep", "--dem", str(dem), "--slope", "s.tif", "--aspect", "a.tif"]
        )
        == 0
    )
    (cmd,) = captured
    assert cmd[:3] == ["grass", "--tmp-project", str(dem)]
    assert cmd[3:7] == ["--exec", "bash", "-euo", "pipefail"]
    assert Path(cmd[7]) == task_cli.TASKS_DIR / "rsun_prep.sh"
    assert cmd[8:] == [
        str(dem),
        str(Path("s.tif").absolute()),
        str(Path("a.tif").absolute()),
    ]


def test_rsun_day_arguments(captured) -> None:
    argv = ["rsun-day", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    argv += ["-d", "151", "-s", "0.25", "-l", "1.9", "-a", "0.2", "-n", "2"]
    argv += ["--total", "t.tif", "--hours", "h.tif"]
    assert task_cli.main(argv) == 0
    (cmd,) = captured
    body = cmd[8:]
    assert body[3:8] == ["151", "0.25", "1.9", "0.2", "2"]
    assert [Path(p).name for p in body[8:]] == ["t.tif", "h.tif"]


def test_rsun_day_with_flat_output(captured) -> None:
    argv = ["rsun-day", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    argv += ["-d", "1", "-s", "0.25", "-l", "1.9", "-a", "0.2"]
    argv += ["--total", "t.tif", "--hours", "h.tif", "--flat", "f.tif"]
    assert task_cli.main(argv) == 0
    assert Path(captured[0][-1]).name == "f.tif"


@pytest.mark.parametrize(
    "bad", [["-d", "0"], ["-d", "366"], ["-s", "0"], ["-s", "25"], ["-s", "nan"]]
)
def test_rsun_day_validates(captured, bad: list[str]) -> None:
    argv = ["rsun-day", "--dem", "d", "--slope", "s", "--aspect", "a"]
    argv += ["-d", "1", "-s", "0.25", "-l", "1.9", "-a", "0.2", "--total", "t"]
    argv += ["--hours", "h", *bad]
    with pytest.raises(SystemExit):
        task_cli.main(argv)
    assert captured == []


def test_rsum_groups(captured) -> None:
    argv = ["rsum", "--sum", "o1.tif", "a.tif", "b.tif", "--sum", "o2.tif", "c.tif"]
    assert task_cli.main(argv) == 0
    (cmd,) = captured
    assert cmd[2] == str(Path("a.tif").absolute())  # project from the first input
    names = [Path(p).name if p != "-o" else p for p in cmd[8:]]
    assert names == ["-o", "o1.tif", "a.tif", "b.tif", "-o", "o2.tif", "c.tif"]


def test_rsum_group_without_inputs(captured) -> None:
    assert task_cli.main(["rsum", "--sum", "o1.tif"]) == 64
    assert captured == []


def test_task_exit_status_is_the_scripts(monkeypatch, tmp_path: Path) -> None:
    fake = tmp_path / "grass"
    fake.write_text("#!/bin/sh\nexit 7\n")
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", f"{tmp_path}:/usr/bin:/bin")
    argv = ["rsun-prep", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    assert task_cli.main(argv) == 7
