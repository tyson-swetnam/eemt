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

import ast
import importlib.util
import re
import subprocess
import sys
import tomllib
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


# --- modules that need GDAL or netCDF4 run in an image that has them (F-C-566) ----

#: Imports the tests.yml "python" job lacks (requirements-dev.txt + refvec NumPy set).
IMAGE_ONLY_IMPORTS = ("osgeo", "netCDF4")
#: A module-level marker that selects a module into containers.yml's in-image step.
IN_IMAGE_MARKERS = {"grass", "gdal"}


def _in_image_selection() -> str:
    """The -m expression of containers.yml's in-image pytest step."""
    steps = _load_workflow("containers.yml")["jobs"]["images-sbom"]["steps"]
    runs = [s["run"] for s in steps if s.get("name", "").startswith("In-image tests")]
    assert len(runs) == 1
    m = re.search(r"python -m pytest\s+-m\s+(\"[^\"]*\"|'[^']*'|\S+)", runs[0])
    assert m, runs[0]
    return m.group(1).strip("\"'")


def _notebooks_job_paths() -> list[str]:
    """Test paths the tests.yml "notebooks" job runs in the notebook environment."""
    steps = _load_workflow("tests.yml")["jobs"]["notebooks"]["steps"]
    runs = [s["run"] for s in steps if "pytest" in s.get("run", "")]
    assert len(runs) == 1
    return re.findall(r"(?<![\w./-])(tests/[\w./-]+)", runs[0])


def _module_level(tree: ast.Module) -> tuple[set[str], set[str]]:
    """(top-level packages importorskip'ed at module level, module pytestmark marks)."""
    skips: set[str] = set()
    marks: set[str] = set()
    for node in tree.body:
        value = node.value if isinstance(node, (ast.Expr, ast.Assign)) else None
        if (
            isinstance(value, ast.Call)
            and isinstance(value.func, ast.Attribute)
            and value.func.attr == "importorskip"
            and value.args
            and isinstance(value.args[0], ast.Constant)
            and isinstance(value.args[0].value, str)
        ):
            skips.add(value.args[0].value.split(".")[0])
        if isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == "pytestmark" for t in node.targets
        ):
            for sub in ast.walk(node.value):
                if (
                    isinstance(sub, ast.Attribute)
                    and isinstance(sub.value, ast.Attribute)
                    and sub.value.attr == "mark"
                ):
                    marks.add(sub.attr)
    return skips, marks


def test_gdal_marker_is_declared() -> None:
    markers = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))[
        "tool"
    ]["pytest"]["ini_options"]["markers"]
    assert any(m.split(":")[0].strip() == "gdal" for m in markers)


def test_in_image_step_selects_grass_and_gdal() -> None:
    assert _in_image_selection() == "grass or gdal"


def test_notebooks_job_paths_parsed() -> None:
    assert "tests/reports" in _notebooks_job_paths()


def test_modules_needing_gdal_or_netcdf_are_marked_for_the_image() -> None:
    """Such a module skips in the python job; it must be selected by the in-image step
    (pytestmark grass or gdal) or live under a path the notebooks job runs."""
    elsewhere = _notebooks_job_paths()
    unmarked = []
    for path in sorted(TESTS.rglob("test_*.py")):
        rel = path.relative_to(ROOT).as_posix()
        if any(rel == p or rel.startswith(p.rstrip("/") + "/") for p in elsewhere):
            continue
        skips, marks = _module_level(ast.parse(path.read_text(encoding="utf-8")))
        if skips & set(IMAGE_ONLY_IMPORTS) and not marks & IN_IMAGE_MARKERS:
            unmarked.append(rel)
    assert unmarked == []


# --- every pip lock is regenerated by scripts/locks/refresh.sh (F-C-568) ----------

REFRESH_PIP = "scripts/locks/refresh.sh pip"


def _pip_locks() -> list[tuple[str, str]]:
    """(input .in, hashed .txt) of every entry of PIP_LOCKS in scripts/locks/lib.sh."""
    lib = (ROOT / "scripts" / "locks" / "lib.sh").read_text(encoding="utf-8")
    block = re.search(r"^PIP_LOCKS=\((.*?)^\)", lib, re.M | re.S)
    assert block, "PIP_LOCKS not found in scripts/locks/lib.sh"
    pairs = re.findall(r'"([^"|]+)\|([^"|]+)"', block.group(1))
    assert pairs
    return pairs


def test_rsun_py_lock_is_in_the_refresh_tooling() -> None:
    assert (
        "rsun/rsun-py/requirements-ci.in",
        "rsun/rsun-py/requirements-ci.txt",
    ) in _pip_locks()


@pytest.mark.parametrize("lock", [out for _, out in _pip_locks()])
def test_pip_lock_header_names_the_refresh_command(lock: str) -> None:
    """refresh.sh also records the input's sha256 in scripts/locks/inputs.sha256, which
    `check.sh locks` compares; a lock regenerated by any other command fails it."""
    head = (ROOT / lock).read_text(encoding="utf-8").splitlines()[:2]
    assert head == [
        "# This file was autogenerated by uv via the following command:",
        f"#    {REFRESH_PIP}",
    ]


def test_no_separate_rsun_py_lock_helper() -> None:
    assert not (ROOT / "rsun" / "scripts" / "lock_rsun_py.sh").exists()
    offenders = [
        p.relative_to(ROOT).as_posix()
        for p in [*WORKFLOWS.glob("*.y*ml"), *(ROOT / "rsun" / "scripts").iterdir()]
        if p.is_file() and "lock_rsun_py" in p.read_text(encoding="utf-8")
    ]
    assert offenders == []


def test_rsun_workflow_documents_the_refresh_command() -> None:
    text = (WORKFLOWS / "rsun.yml").read_text(encoding="utf-8")
    assert REFRESH_PIP in text


# --- one Ruff configuration for src, tests and tools (F-C-564 follow-up) ----------

RUFF_CONFIGS = ("ruff.toml", ".ruff.toml", "pyproject.toml")


def _frozen_legacy_files() -> list[str]:
    """Keys of FROZEN in tests/legacy_oracles/oracles.py (parsed, not imported)."""
    tree = ast.parse((TESTS / "legacy_oracles" / "oracles.py").read_text("utf-8"))
    for node in tree.body:
        target = node.target if isinstance(node, ast.AnnAssign) else None
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
        if isinstance(target, ast.Name) and target.id == "FROZEN":
            assert isinstance(node.value, ast.Dict)
            return [k.value for k in node.value.keys if isinstance(k, ast.Constant)]
    raise AssertionError("FROZEN not found in tests/legacy_oracles/oracles.py")


def test_no_nested_ruff_configuration() -> None:
    """A nested config moves Ruff's project root (first-party detection for isort)
    for every file below it, so files in that directory are checked differently."""
    nested = [
        p.relative_to(ROOT).as_posix()
        for top in ("src", "tests", "tools")
        for name in RUFF_CONFIGS
        for p in (ROOT / top).rglob(name)
    ]
    assert nested == []


def test_frozen_legacy_oracles_are_excluded_in_pyproject() -> None:
    ruff = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"][
        "ruff"
    ]
    excluded = set(ruff.get("extend-exclude", []))
    frozen = _frozen_legacy_files()
    assert len(frozen) == 3
    assert {f"tests/legacy_oracles/{name}" for name in frozen} <= excluded


def test_ruff_settings_for_the_oracle_harness_come_from_pyproject() -> None:
    if importlib.util.find_spec("ruff") is None:
        pytest.skip("ruff is not installed")
    out = subprocess.run(
        [sys.executable, "-m", "ruff", "check", "--no-cache", "--show-settings"]
        + ["tests/legacy_oracles/oracles.py"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    m = re.search(r'^Settings path: "(.*)"$', out, re.M)
    assert m, out[:500]
    assert Path(m.group(1)) == ROOT / "pyproject.toml"
