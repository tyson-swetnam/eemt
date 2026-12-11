# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Characterisation of the generator against the legacy one (sol/sol/run-workflow at
1bc6e9d): the r.sun day and parameter values per rule and the days of each monthly
sum. Science changes edit the expectations here, one decision per commit."""

from __future__ import annotations

import importlib.machinery
import importlib.util
from pathlib import Path

import pytest
from test_makeflow import option, options, parse_makeflow, rsun_rules, sum_rules

from eemt_workflow import layout, makeflow
from eemt_workflow.makeflow import SolarParams

pytestmark = pytest.mark.workflow

#: sol/sol/run-workflow:32 at 1bc6e9d, verbatim: May ends at 150, June starts at 152.
LEGACY_MONTH_DAYS = [
    [1, 31], [32, 59], [60, 90], [91, 120], [121, 150], [152, 181],
    [182, 212], [213, 243], [244, 273], [274, 304], [305, 334], [335, 365],
]  # fmt: skip
#: SDR-018 A, non-leap: (31,28,31,30,31,30,31,31,30,31,30,31), May = 121..151.
NONLEAP_MONTH_DAYS = [
    [1, 31], [32, 59], [60, 90], [91, 120], [121, 151], [152, 181],
    [182, 212], [213, 243], [244, 273], [274, 304], [305, 334], [335, 365],
]  # fmt: skip
#: SDR-018 A, Daymet leap year: (31,29,31,30,31,30,31,31,30,31,30,30).
DAYMET_LEAP_MONTH_DAYS = [
    [1, 31], [32, 60], [61, 91], [92, 121], [122, 152], [153, 182],
    [183, 213], [214, 244], [245, 274], [275, 305], [306, 335], [336, 365],
]  # fmt: skip


def legacy_rsun_values(step: object, linke: object, albedo: object) -> list[tuple]:
    """(day, step, linke, albedo) of the 365 legacy rsun_day.sh calls (lines 66-68):
    the values were interpolated with %s, unchanged."""
    return [(d, str(step), str(linke), str(albedo)) for d in range(1, 366)]


def generated(params: SolarParams):
    return parse_makeflow(makeflow.render(makeflow.solar_rules(params)))


def test_rsun_values_match_the_legacy_generator() -> None:
    rules = generated(SolarParams(step_hours=15.0, linke=3.0, albedo=0.2))
    got = sorted(
        (
            int(option(r.argv, "-d")),
            option(r.argv, "-s"),
            option(r.argv, "-l"),
            option(r.argv, "-a"),
        )
        for r in rsun_rules(rules)
    )
    assert got == legacy_rsun_values(15.0, 3.0, 0.2)


def month_day_sets(rules, *, leap: bool) -> dict[str, list[int]]:
    """Output path of each monthly total -> the days it sums."""
    sets = {}
    for r in sum_rules(rules):
        out, *ins = options(r.argv, "--sum")[0]
        if ("monthly_leap/" in out) == leap:
            sets[out] = [int(p.rsplit("_", 1)[1].removesuffix(".tif")) for p in ins]
    return sets


def test_month_day_sets_follow_sdr_018() -> None:
    """F-C-002 (SDR-018 A): the non-leap table, with May = 121..151."""
    rules = generated(SolarParams(step_hours=0.25, linke=1.9, albedo=0.2))
    sets = month_day_sets(rules, leap=False)
    got = [[min(d), max(d)] for d in sets.values()]
    for days in sets.values():
        assert days == list(range(min(days), max(days) + 1))
    assert got == NONLEAP_MONTH_DAYS
    assert got != LEGACY_MONTH_DAYS


def test_day_151_is_summed_into_may() -> None:
    """F-C-002, F-C-041: 31 May (day 151) is in exactly one monthly sum, May's."""
    rules = generated(SolarParams(step_hours=0.25, linke=1.9, albedo=0.2))
    sets = month_day_sets(rules, leap=False)
    containing = [out for out, days in sets.items() if 151 in days]
    assert containing == [layout.monthly_total(5)]
    assert sorted(d for days in sets.values() for d in days) == list(range(1, 366))


def test_leap_sums_use_the_daymet_leap_table() -> None:
    """SDR-018 A: leap-year sums go to */monthly_leap/ over the Daymet table
    (February 29 kept, December 31 dropped)."""
    params = SolarParams(step_hours=0.25, linke=1.9, albedo=0.2)
    rules = parse_makeflow(
        makeflow.render(makeflow.solar_rules(params, leap_sums=True))
    )
    assert len(sum_rules(rules)) == 24
    leap = month_day_sets(rules, leap=True)
    assert [[min(d), max(d)] for d in leap.values()] == DAYMET_LEAP_MONTH_DAYS
    assert leap[layout.monthly_total(2, leap=True)] == list(range(32, 61))
    assert leap[layout.monthly_total(12, leap=True)] == list(range(336, 366))
    assert sorted(d for days in leap.values() for d in days) == list(range(1, 366))
    assert len(month_day_sets(rules, leap=False)) == 12


REPO = Path(__file__).resolve().parents[2]


@pytest.mark.parametrize(
    "path",
    [
        "sol/sol/Tiff.py",  # F-C-025
        "sol/sol/parser.py",  # F-C-026
        "sol/sol/read_meta.py",  # F-C-027
        "sol/sol/tiffparser.py",  # F-C-028
        "sol/sol/rsun.sh",  # F-C-024 (no rule ran it)
        "sol/sol/rsun_prep.sh",  # moved to src/eemt_workflow/tasks/
        "sol/sol/rsun_day.sh",
        "sol/sol/rsum.sh",
        "sol/sol/__pycache__",  # F-C-030
        "sol/.eemt-makeflow-password",  # F-C-023
    ],
)
def test_legacy_solar_files_are_gone(path: str) -> None:
    assert not (REPO / path).exists()


def load_shim():
    loader = importlib.machinery.SourceFileLoader(
        "sol_run_workflow", str(REPO / "sol" / "sol" / "run-workflow")
    )
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def test_shim_maps_legacy_options(monkeypatch: pytest.MonkeyPatch) -> None:
    """F-C-016: the default output is sol_<DEM stem> in the current directory, not
    a path built by string concatenation; F-C-018: options without effect are gone."""
    shim = load_shim()
    calls: list[list[str]] = []
    monkeypatch.setattr(shim.cli, "main", lambda argv: calls.append(argv) or 0)
    assert shim.main(["--num_threads", "2", "../examples/mcn_10m.tif"]) == 0
    (argv,) = calls
    assert argv[:5] == [
        "solar",
        "--dem",
        "../examples/mcn_10m.tif",
        "--output",
        "sol_mcn_10m",
    ]
    assert argv[argv.index("--num-threads") + 1] == "2"
    for gone in (["-v", "1"], ["--name", "x"]):
        with pytest.raises(SystemExit):
            shim.main([*gone, "d.tif"])


def test_linke_default_is_1_9_everywhere(monkeypatch: pytest.MonkeyPatch) -> None:
    """SDR-069 A: the default Linke turbidity is 1.9 in the CLI, the legacy shim
    (Makeflow and GPU engines) and every generated r.sun rule."""
    from eemt_workflow import cli

    assert cli.LINKE_DEFAULT == 1.9
    shim = load_shim()
    calls: list[list[str]] = []
    monkeypatch.setattr(shim.cli, "main", lambda argv: calls.append(argv) or 0)
    assert shim.main(["d.tif"]) == 0
    assert calls[0][calls[0].index("--linke") + 1] == "1.9"
    gpu = cli.gpu_rsun_command(
        "rsun", Path("d.tif"), Path("o"), step_minutes=15, linke=1.9, albedo=0.2
    )
    assert gpu[gpu.index("--linke") + 1] == "1.9"


def test_sol_readme_describes_the_pipeline() -> None:
    """F-C-029: no reprojection claim; the real output directories."""
    text = (REPO / "sol" / "README.md").read_text()
    assert "Lambert" not in text
    for word in ("eemt-workflow solar", "global/daily", "global/monthly", "flat/daily"):
        assert word in text


@pytest.mark.parametrize(
    "path", ["rebuild-container.sh", "test-deployment.sh", "monitor-deployment.sh"]
)
def test_root_deployment_scripts_are_gone(path: str) -> None:
    """F-C-114..F-C-122: replaced by docker/build.sh, eemt-selftest and
    tests/integration (see the deleting commit)."""
    assert not (REPO / path).exists()
