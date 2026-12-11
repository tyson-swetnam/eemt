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


_FUNC = (ast.FunctionDef, ast.AsyncFunctionDef)


def _needs_image(nodes: list[ast.AST]) -> bool:
    """Does any `*.importorskip("<IMAGE_ONLY_IMPORTS package>...")` occur in nodes?"""
    for node in nodes:
        for sub in ast.walk(node):
            if (
                isinstance(sub, ast.Call)
                and isinstance(sub.func, ast.Attribute)
                and sub.func.attr == "importorskip"
                and sub.args
                and isinstance(sub.args[0], ast.Constant)
                and isinstance(sub.args[0].value, str)
                and sub.args[0].value.split(".")[0] in IMAGE_ONLY_IMPORTS
            ):
                return True
    return False


def _marks(exprs: list[ast.expr], aliases: dict[str, set[str]]) -> set[str]:
    """Mark names in decorator or pytestmark expressions (`pytest.mark.X`, or a name
    bound at module level to one, such as test_daymet's `proj = pytest.mark.grass`)."""
    out: set[str] = set()
    for expr in exprs:
        for sub in ast.walk(expr):
            if (
                isinstance(sub, ast.Attribute)
                and isinstance(sub.value, ast.Attribute)
                and sub.value.attr == "mark"
            ):
                out.add(sub.attr)
            elif isinstance(sub, ast.Name) and sub.id in aliases:
                out |= aliases[sub.id]
    return out


def _pytestmark(body: list[ast.stmt], aliases: dict[str, set[str]]) -> set[str]:
    return _marks(
        [
            n.value
            for n in body
            if isinstance(n, ast.Assign)
            and any(isinstance(t, ast.Name) and t.id == "pytestmark" for t in n.targets)
        ],
        aliases,
    )


def _references(fn: ast.FunctionDef | ast.AsyncFunctionDef) -> set[str]:
    """Names a function uses, plus its parameters (fixtures it requests)."""
    names = {n.id for n in ast.walk(fn) if isinstance(n, ast.Name)}
    args = fn.args
    return names | {a.arg for a in [*args.posonlyargs, *args.args, *args.kwonlyargs]}


def _unselected_image_tests(tree: ast.Module) -> list[str]:
    """Tests that need an IMAGE_ONLY_IMPORTS package but carry no IN_IMAGE_MARKERS mark.

    A test needs one when the module importorskips it at module level, or when the
    test body, a module-level helper it calls or a fixture it requests (transitively)
    does. Its marks are the module's pytestmark, its class's decorators and pytestmark,
    and its own decorators.
    """
    aliases: dict[str, set[str]] = {}
    for node in tree.body:
        if (
            isinstance(node, ast.Assign)
            and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name)
            and node.targets[0].id != "pytestmark"
        ):
            if marks := _marks([node.value], {}):
                aliases[node.targets[0].id] = marks
    module_needs = _needs_image(
        [n for n in tree.body if not isinstance(n, (*_FUNC, ast.ClassDef))]
    )
    module_marks = _pytestmark(tree.body, aliases)

    helpers = {n.name: n for n in tree.body if isinstance(n, _FUNC)}
    needing = {name for name, fn in helpers.items() if _needs_image([fn])}
    grew = True
    while grew:
        grew = False
        for name, fn in helpers.items():
            if name not in needing and _references(fn) & needing:
                needing.add(name)
                grew = True

    tests: list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef, set[str]]] = []
    for node in tree.body:
        if isinstance(node, _FUNC) and node.name.startswith("test"):
            tests.append((node.name, node, module_marks))
        elif isinstance(node, ast.ClassDef) and node.name.startswith("Test"):
            inherited = (
                module_marks
                | _marks(node.decorator_list, aliases)
                | _pytestmark(node.body, aliases)
            )
            tests += [
                (f"{node.name}::{m.name}", m, inherited)
                for m in node.body
                if isinstance(m, _FUNC) and m.name.startswith("test")
            ]

    unselected = []
    for label, fn, inherited in tests:
        needs = module_needs or _needs_image([fn]) or bool(_references(fn) & needing)
        marks = inherited | _marks(fn.decorator_list, aliases)
        if needs and not marks & IN_IMAGE_MARKERS:
            unselected.append(label)
    return unselected


def test_gdal_marker_is_declared() -> None:
    markers = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))[
        "tool"
    ]["pytest"]["ini_options"]["markers"]
    assert any(m.split(":")[0].strip() == "gdal" for m in markers)


def test_in_image_step_selects_grass_and_gdal() -> None:
    assert _in_image_selection() == "grass or gdal"


_GDAL_SKIP = (
    "SKIPPED [1] tests/workflow/test_dem.py:15: could not import 'osgeo.gdal': "
    "No module named 'osgeo'"
)
_NETCDF_SKIP = (
    "SKIPPED [1] tests/workflow/test_cli_run.py:641: could not import 'netCDF4': "
    "No module named 'netCDF4'"
)
_YAML_SKIP = (
    "SKIPPED [1] tests/sbom/test_ci_coverage.py:25: could not import 'yaml': "
    "No module named 'yaml'"
)


@pytest.mark.parametrize(
    ("pytest_output", "pytest_rc", "step_fails"),
    [
        (_GDAL_SKIP, 0, True),
        (_NETCDF_SKIP, 0, True),
        (f"{_YAML_SKIP}\n{_GDAL_SKIP}", 1, True),
        (_YAML_SKIP, 0, False),
        ("2 passed", 0, False),
        ("no tests ran", 5, False),
        ("1 failed", 1, True),
    ],
    ids=[
        "gdal-skip",
        "netcdf-skip",
        "fail-and-gdal-skip",
        "yaml-skip",
        "pass",
        "none-collected",
        "fail",
    ],
)
def test_in_image_step_fails_when_gdal_or_netcdf_is_missing(
    tmp_path: Path, pytest_output: str, pytest_rc: int, step_fails: bool
) -> None:
    """In the image, a missing osgeo or netCDF4 would turn every gdal-marked test into
    an import skip and the step would stay green. Runs the step's script, as GitHub
    runs it (bash -eo pipefail), with `docker` replaced by a stub printing
    `pytest_output` and exiting `pytest_rc`."""
    steps = _load_workflow("containers.yml")["jobs"]["images-sbom"]["steps"]
    (script,) = [
        s["run"] for s in steps if s.get("name", "").startswith("In-image tests")
    ]
    bindir = tmp_path / "bin"
    bindir.mkdir()
    stub = bindir / "docker"
    stub.write_text('#!/bin/sh\nprintf "%s\\n" "$FAKE_OUT"\nexit "$FAKE_RC"\n')
    stub.chmod(0o755)
    work = tmp_path / "work"
    (work / "tests").mkdir(parents=True)
    (tmp_path / "step.sh").write_text(script)
    runner_temp = tmp_path / "runner-temp"
    runner_temp.mkdir()
    env = {
        "PATH": f"{bindir}:/usr/local/bin:/usr/bin:/bin",
        "FAKE_OUT": pytest_output,
        "FAKE_RC": str(pytest_rc),
        "VERSION": "0.0.0",
        "EEMT_SBOM_IMAGE_PREFIX": "",
        "RUNNER_TEMP": str(runner_temp),
    }
    done = subprocess.run(
        ["bash", "--noprofile", "--norc", "-eo", "pipefail", str(tmp_path / "step.sh")],
        cwd=work,
        env=env,
        capture_output=True,
        text=True,
    )
    assert (done.returncode != 0) is step_fails, done.stdout + done.stderr


def test_notebooks_job_paths_parsed() -> None:
    assert "tests/reports" in _notebooks_job_paths()


GUARD_CASES = {
    "function-level, unmarked": (
        'def test_a():\n    pytest.importorskip("osgeo.gdal")\n',
        ["test_a"],
    ),
    "function-level, decorated grass": (
        '@pytest.mark.grass\ndef test_a():\n    pytest.importorskip("osgeo.gdal")\n',
        [],
    ),
    "function-level, decorated gdal with other marks": (
        "@pytest.mark.parametrize('x', [1])\n@pytest.mark.gdal\n"
        'def test_a(x):\n    pytest.importorskip("netCDF4")\n',
        [],
    ),
    "helper, unmarked caller": (
        'def _h():\n    pytest.importorskip("netCDF4")\n\ndef test_b():\n    _h()\n',
        ["test_b"],
    ),
    "helper, caller marked through a module alias (test_daymet)": (
        "proj = pytest.mark.grass\n\n"
        'def _h():\n    pytest.importorskip("osgeo.osr")\n\n'
        "@proj\ndef test_b():\n    _h()\n\ndef test_pure():\n    pass\n",
        [],
    ),
    "fixture, unmarked test requests it": (
        '@pytest.fixture\ndef ds():\n    return pytest.importorskip("netCDF4")\n\n'
        "def test_c(ds):\n    pass\n",
        ["test_c"],
    ),
    "module-level skip and pytestmark gdal": (
        'pytest.importorskip("osgeo.gdal")\npytestmark = pytest.mark.gdal\n\n'
        "def test_d():\n    pass\n",
        [],
    ),
    "module-level skip, unmarked": (
        'gdal = pytest.importorskip("osgeo.gdal")\n\ndef test_d():\n    pass\n',
        ["test_d"],
    ),
    "method of a class marked gdal": (
        "@pytest.mark.gdal\nclass TestX:\n"
        '    def test_e(self):\n        pytest.importorskip("osgeo.gdal")\n',
        [],
    ),
    "method of an unmarked class": (
        'class TestX:\n    def test_e(self):\n        pytest.importorskip("netCDF4")\n',
        ["TestX::test_e"],
    ),
    "class-body pytestmark": (
        "class TestX:\n    pytestmark = [pytest.mark.grass]\n\n"
        '    def test_e(self):\n        pytest.importorskip("netCDF4")\n',
        [],
    ),
    "unrelated importorskip": (
        'def test_f():\n    pytest.importorskip("yaml")\n',
        [],
    ),
}


@pytest.mark.parametrize("case", sorted(GUARD_CASES))
def test_image_import_guard_sees_function_level_skips(case: str) -> None:
    """The guard must not stop at module level: a test that importorskips GDAL or
    netCDF4 in its body, in a helper it calls or in a fixture it requests skips in the
    python job just the same."""
    source, expected = GUARD_CASES[case]
    assert _unselected_image_tests(ast.parse(source)) == expected


def test_tests_needing_gdal_or_netcdf_are_marked_for_the_image() -> None:
    """Such a test skips in the python job; it must be selected by the in-image step
    (a grass or gdal mark on the module, its class or the test) or live under a path
    the notebooks job runs."""
    elsewhere = _notebooks_job_paths()
    unmarked = []
    for path in sorted(TESTS.rglob("test_*.py")):
        rel = path.relative_to(ROOT).as_posix()
        if any(rel == p or rel.startswith(p.rstrip("/") + "/") for p in elsewhere):
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"))
        unmarked += [f"{rel}::{name}" for name in _unselected_image_tests(tree)]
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
