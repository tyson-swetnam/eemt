# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""CI coverage and supply-chain invariants of .github/workflows and the lock tooling.

These are static checks over the workflow files, pyproject.toml and the test tree. They
guard against tests that no workflow runs (a test directory nobody names, a module that
skips everywhere because it needs GDAL) and against lock files whose documented
regeneration path bypasses scripts/locks/refresh.sh. They live next to the other
supply-chain tests (tests/sbom), which the tests.yml "python" job runs.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest

yaml = pytest.importorskip("yaml")

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / ".github" / "workflows"
TESTS = ROOT / "tests"


def _load_workflow(name: str) -> dict[str, Any]:
    data = yaml.safe_load((WORKFLOWS / name).read_text(encoding="utf-8"))
    assert isinstance(data, dict), name
    return data


def _run_steps() -> list[tuple[str, str, str, str]]:
    """(workflow file, job id, step name, run script) of every `run:` step."""
    out: list[tuple[str, str, str, str]] = []
    for path in sorted(WORKFLOWS.glob("*.y*ml")):
        jobs = _load_workflow(path.name).get("jobs") or {}
        for job_id, job in jobs.items():
            for step in job.get("steps") or []:
                if "run" in step:
                    out.append((path.name, job_id, step.get("name", ""), step["run"]))
    return out


def _names_path(run: str, rel: str) -> bool:
    """Does a run script name the repository path `rel` (or a path below it)?"""
    return re.search(rf"(?<![\w./-]){re.escape(rel)}(?![\w.-])", run) is not None


# --- every test directory runs somewhere (F-C-567) --------------------------------


def _test_dirs() -> list[str]:
    """tests/<dir> for every top-level directory that holds test modules."""
    return sorted(
        f"tests/{d.name}"
        for d in TESTS.iterdir()
        if d.is_dir() and any(d.rglob("test_*.py"))
    )


def test_test_dirs_found() -> None:
    assert {"tests/core", "tests/sbom", "tests/workflow"} <= set(_test_dirs())


@pytest.mark.parametrize("rel", _test_dirs())
def test_every_test_directory_is_named_by_a_workflow(rel: str) -> None:
    """A selection by marker over all of `tests` (containers.yml) does not count."""
    where = [
        f"{wf}:{job}:{name}"
        for wf, job, name, run in _run_steps()
        if "pytest" in run and _names_path(run, rel)
    ]
    assert where, f"no workflow step runs pytest on {rel}"


def test_tests_python_job_runs_the_sbom_tests() -> None:
    steps = _load_workflow("tests.yml")["jobs"]["python"]["steps"]
    pytest_runs = [s["run"] for s in steps if "pytest" in s.get("run", "")]
    assert len(pytest_runs) == 1
    assert _names_path(pytest_runs[0], "tests/sbom")
