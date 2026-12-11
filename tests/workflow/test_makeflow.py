# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Makeflow text and DAG of the generator (src/eemt_workflow/makeflow.py), no GRASS.

``parse_makeflow`` is a small reader of the subset of the Makeflow language the
generator writes (variable assignments and ``outputs : inputs`` rules followed by a
tab-indented command); other test modules import it.
"""

from __future__ import annotations

import re
import shlex
from dataclasses import dataclass

import pytest

from eemt_workflow import layout, makeflow
from eemt_workflow.makeflow import SolarParams

pytestmark = pytest.mark.workflow

DEFAULT = SolarParams(step_hours=0.25, linke=1.9, albedo=0.2)


@dataclass
class ParsedRule:
    outputs: list[str]
    inputs: list[str]
    argv: list[str]
    local: bool
    variables: dict[str, str]


def parse_makeflow(text: str) -> list[ParsedRule]:
    rules: list[ParsedRule] = []
    variables: dict[str, str] = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if not line.strip() or line.startswith("#"):
            continue
        m = re.fullmatch(r"([A-Z_]+)=(.*)", line)
        if m:
            variables[m.group(1)] = m.group(2).strip('"')
            continue
        assert " : " in line, f"not a rule line: {line!r}"
        outs, ins = line.split(" : ", 1)
        assert i < len(lines) and lines[i].startswith("\t"), f"no command for {line!r}"
        cmd = lines[i][1:]
        i += 1
        local = cmd.startswith("LOCAL ")
        if local:
            cmd = cmd[len("LOCAL ") :]
        rules.append(
            ParsedRule(
                outs.split(), ins.split(), shlex.split(cmd), local, dict(variables)
            )
        )
    return rules


def option(argv: list[str], flag: str) -> str:
    return argv[argv.index(flag) + 1]


def options(argv: list[str], flag: str) -> list[list[str]]:
    """Every group following ``flag`` up to the next option."""
    groups: list[list[str]] = []
    for k, a in enumerate(argv):
        if a == flag:
            group = []
            for b in argv[k + 1 :]:
                if b.startswith("--"):
                    break
                group.append(b)
            groups.append(group)
    return groups


@pytest.fixture(scope="module")
def year() -> list[ParsedRule]:
    return parse_makeflow(makeflow.render(makeflow.solar_rules(DEFAULT)))


def rsun_rules(rules: list[ParsedRule]) -> list[ParsedRule]:
    return [r for r in rules if r.argv[:2] == ["eemt-task", "rsun-day"]]


def sum_rules(rules: list[ParsedRule]) -> list[ParsedRule]:
    return [r for r in rules if r.argv[:2] == ["eemt-task", "rsum"]]


def test_365_rsun_rules_one_per_day(year) -> None:
    days = [int(option(r.argv, "-d")) for r in rsun_rules(year)]
    assert sorted(days) == list(range(1, 366))


def test_12_monthly_sum_rules(year) -> None:
    assert len(sum_rules(year)) == 12


def test_every_input_is_produced_or_staged(year) -> None:
    produced = {o for r in year for o in r.outputs}
    staged = {layout.WORK_DEM}
    for r in year:
        for i in r.inputs:
            assert i in produced or i in staged, i


def test_no_duplicate_targets(year) -> None:
    outs = [o for r in year for o in r.outputs]
    assert len(outs) == len(set(outs))


def test_no_literal_none_and_no_absolute_paths(year) -> None:
    text = makeflow.render(makeflow.solar_rules(DEFAULT))
    assert "None" not in text
    for r in year:
        for p in r.inputs + r.outputs:
            assert not p.startswith("/") and ".." not in p


def test_commands_write_exactly_the_declared_outputs(year) -> None:
    """Scripts write the paths on their command line: declared == written."""
    for r in rsun_rules(year):
        flags = ("--total", "--hours", "--beam", "--diffuse", "--flat")
        written = [option(r.argv, f) for f in flags]
        assert written == r.outputs
    for r in sum_rules(year):
        groups = options(r.argv, "--sum")
        assert [g[0] for g in groups] == r.outputs
        assert sorted(x for g in groups for x in g[1:]) == sorted(r.inputs)
    (prep,) = [r for r in year if r.argv[:2] == ["eemt-task", "rsun-prep"]]
    assert [option(prep.argv, "--slope"), option(prep.argv, "--aspect")] == prep.outputs


def test_declared_outputs_equal_the_layout(year) -> None:
    declared = {o for r in year for o in r.outputs}
    expected = {layout.WORK_SLOPE, layout.WORK_ASPECT}
    for d in layout.DAYS:
        expected |= {layout.daily_total(d), layout.daily_hours(d), layout.daily_flat(d)}
        expected |= {layout.daily_beam(d), layout.daily_diffuse(d)}
    for m in range(1, 13):
        expected |= {layout.monthly_total(m), layout.monthly_hours(m)}
        expected |= {layout.monthly_beam(m), layout.monthly_diffuse(m)}
        expected |= {layout.monthly_flat(m)}
    assert declared == expected
    assert declared == {layout.WORK_SLOPE, layout.WORK_ASPECT} | set(
        layout.solar_outputs(months=range(1, 13))
    )


def test_flat_run_for_every_day_and_month(year) -> None:
    """SDR-009 A: S_flat (horizontal, unshaded r.sun) for every day, summed over
    the same days as the terrain totals."""
    flats = {option(r.argv, "--flat") for r in rsun_rules(year)}
    assert flats == {layout.daily_flat(d) for d in layout.DAYS}
    for r in sum_rules(year):
        total, hours, beam, diffuse, flat = options(r.argv, "--sum")
        days_of = [p.rsplit("_", 1)[1] for p in total[1:]]
        assert [p.rsplit("_", 1)[1] for p in flat[1:]] == days_of
        assert flat[0].startswith("flat/monthly/flat_total_sun_")


def test_beam_and_diffuse_for_every_day_and_month(year) -> None:
    """SDR-009 A: S_topo = sum_month (beam_rad + diff_rad) on the terrain with cast
    shadows, so the reflected part of glob_rad is excluded. Every terrain r.sun rule
    writes beam and diffuse; every monthly summary sums them over the same days as
    the totals (the addition is the driver's, not the pipeline's)."""
    rules = rsun_rules(year)
    assert {option(r.argv, "--beam") for r in rules} == {
        layout.daily_beam(d) for d in layout.DAYS
    }
    assert {option(r.argv, "--diffuse") for r in rules} == {
        layout.daily_diffuse(d) for d in layout.DAYS
    }
    sums = sum_rules(year)
    assert len(sums) == 12
    for r in sums:
        total, _, beam, diffuse, _ = options(r.argv, "--sum")
        month = layout.MONTHS.index(total[0].split("_")[-2]) + 1
        days = [int(p.rsplit("_", 1)[1][:-4]) for p in total[1:]]
        assert beam == [layout.monthly_beam(month), *map(layout.daily_beam, days)]
        assert diffuse == [
            layout.monthly_diffuse(month),
            *map(layout.daily_diffuse, days),
        ]


def test_parameters_are_written_exactly(year) -> None:
    for r in rsun_rules(year):
        assert option(r.argv, "-l") == "1.9"
        assert option(r.argv, "-a") == "0.2"
        assert option(r.argv, "-n") == "1"


def test_one_core_per_rule_and_no_memory_or_disk_requests(year) -> None:
    """F-C-004: requests of threads x 1000 MB made Makeflow run nothing."""
    text = makeflow.render(makeflow.solar_rules(DEFAULT))
    assert "MEMORY=" not in text and "DISK=" not in text
    assert all(r.variables["CORES"] == "1" for r in year)


def test_rule_arguments_are_shell_quoted() -> None:
    rule = makeflow.Rule("x", ("o",), ("i",), ("echo", "a b", "$(touch pwned)", ";"))
    line = rule.text().splitlines()[1]
    assert shlex.split(line.strip()) == ["echo", "a b", "$(touch pwned)", ";"]


def test_restricted_days_keep_only_complete_months() -> None:
    rules = makeflow.solar_rules(DEFAULT, days=range(1, 32))
    parsed = parse_makeflow(makeflow.render(rules))
    assert len(rsun_rules(parsed)) == 31
    (jan,) = sum_rules(parsed)
    assert jan.outputs[0] == layout.monthly_total(1)
    parsed = parse_makeflow(makeflow.render(makeflow.solar_rules(DEFAULT, days=[1, 2])))
    assert sum_rules(parsed) == []


@pytest.mark.parametrize(
    "kwargs",
    [
        {"step_hours": 0.0},
        {"step_hours": 25.0},
        {"linke": 0.0},
        {"linke": 8.5},
        {"albedo": 1.5},
        {"nprocs": 0},
    ],
)
def test_solar_params_are_validated(kwargs) -> None:
    base = {"step_hours": 0.25, "linke": 1.9, "albedo": 0.2}
    with pytest.raises(ValueError):
        SolarParams(**(base | kwargs))


def test_days_out_of_range_are_refused() -> None:
    with pytest.raises(ValueError):
        makeflow.solar_rules(DEFAULT, days=[0, 1])


# --- EEMT workflow ---------------------------------------------------------------


def eemt_year(years, fetch=True) -> list[ParsedRule]:
    return parse_makeflow(
        makeflow.render(makeflow.eemt_rules(DEFAULT, years, fetch_daymet=fetch))
    )


def by_task(rules: list[ParsedRule], task: str) -> list[ParsedRule]:
    return [r for r in rules if r.argv[:2] == ["eemt-task", task]]


def product_groups(argv: list[str]) -> dict[str, str]:
    return {argv[k + 1]: argv[k + 2] for k, a in enumerate(argv) if a == "--product"}


@pytest.mark.parametrize("fetch", [True, False])
def test_eemt_dag_is_closed(fetch: bool) -> None:
    """F-C-035: the EEMT step is scheduled and every input has a producer (or is
    staged: the DEM, and the Daymet files with --daymet-dir)."""
    rules = eemt_year([2019, 2020], fetch=fetch)
    produced = {o for r in rules for o in r.outputs}
    staged = {layout.WORK_DEM}
    if not fetch:
        staged |= {
            layout.daymet_file(v, y) for v in layout.DAYMET_VARS for y in (2019, 2020)
        }
        staged.add(layout.daymet_elevation())
    for r in rules:
        for i in r.inputs:
            assert i in produced or i in staged, i
    outs = [o for r in rules for o in r.outputs]
    assert len(outs) == len(set(outs))
    assert "None" not in makeflow.render(makeflow.eemt_rules(DEFAULT, [2020]))


def test_eemt_rules_per_year_and_month() -> None:
    rules = eemt_year([2019, 2020])
    months = by_task(rules, "eemt-month")
    assert len(months) == 24
    assert len(by_task(rules, "twi")) == 1
    assert len(by_task(rules, "rsum")) == 24  # 2020 is a leap year
    fetches = by_task(rules, "daymet-fetch")
    assert len(fetches) == 2 and all(r.local for r in fetches)
    assert not any(r.local for r in rules if r not in fetches)
    assert by_task(eemt_year([2020], fetch=False), "daymet-fetch") == []
    assert len(by_task(eemt_year([2019]), "rsum")) == 12  # no leap year, no leap sums


def test_eemt_month_declares_what_it_reads_and_writes() -> None:
    """F-C-036: declared outputs are the paths the task writes; the inputs are the
    month's solar sums (leap table in leap years), the TWI and the year's Daymet."""
    rules = eemt_year([2019, 2020])
    for r in by_task(rules, "eemt-month"):
        year, month = int(option(r.argv, "--year")), int(option(r.argv, "--month"))
        leap = year == 2020
        products = product_groups(r.argv)
        assert list(products.values()) == r.outputs
        assert products == {
            p: layout.eemt_month(p, month, year) for p in makeflow.EEMT_PRODUCTS
        }
        assert set(r.inputs) == {
            layout.WORK_DEM,
            layout.twi(),
            layout.monthly_total(month, leap=leap),
            layout.monthly_hours(month, leap=leap),
            layout.monthly_flat(month, leap=leap),
            layout.monthly_beam(month, leap=leap),
            layout.monthly_diffuse(month, leap=leap),
            *(layout.daymet_file(v, year) for v in layout.DAYMET_VARS),
            layout.daymet_elevation(),
        }
        assert option(r.argv, "--solar-dir") == "."
        assert option(r.argv, "--daymet-dir") == "daymet"
        assert option(r.argv, "--twi") == layout.twi()


def test_daymet_fetch_one_rule_per_year_and_one_elevation_producer() -> None:
    """drivers.monthly reads daymet/elevation.nc (SDR-046 A reference elevation).
    Exactly one rule declares it, so Work Queue stages it and parallel LOCAL fetches
    never write it concurrently; each year's rule declares its four variables and
    passes them on its command line."""
    rules = eemt_year([2019, 2020, 2021])
    fetches = by_task(rules, "daymet-fetch")
    assert [int(option(r.argv, "--year")) for r in fetches] == [2019, 2020, 2021]
    producers = [r for r in rules if layout.daymet_elevation() in r.outputs]
    assert producers == [fetches[0]]
    assert option(fetches[0].argv, "--elevation") == layout.daymet_elevation()
    for r in fetches:
        year = int(option(r.argv, "--year"))
        files = {
            r.argv[k + 1]: r.argv[k + 2] for k, a in enumerate(r.argv) if a == "--file"
        }
        assert files == {v: layout.daymet_file(v, year) for v in layout.DAYMET_VARS}
        extra = [layout.daymet_elevation()] if r is fetches[0] else []
        assert r.outputs == [*files.values(), *extra]
        assert r.inputs == [layout.WORK_DEM]
        if r is not fetches[0]:
            assert "--elevation" not in r.argv


def test_eemt_needs_years() -> None:
    with pytest.raises(ValueError):
        makeflow.eemt_rules(DEFAULT, [])
