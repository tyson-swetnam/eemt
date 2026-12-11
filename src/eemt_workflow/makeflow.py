# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: the Makeflow generator for the solar and EEMT pipelines.

One generator writes the ``.mf`` file for both pipelines. Every path in it comes from
:mod:`eemt_workflow.layout` and is relative to the output directory, which is
Makeflow's working directory; no user-supplied string (DEM file name, output path,
job id) is ever written into a rule, so a file name cannot inject shell commands
(the DEM is copied to the fixed name ``layout.WORK_DEM`` first). Every command
argument is quoted with :func:`shlex.quote`.

Rules (``eemt-task`` is :mod:`eemt_workflow.task_cli`):

======================  ==================================  =======================
rule                    command                             outputs
======================  ==================================  =======================
prep (x1)               ``eemt-task rsun-prep``             slope, aspect for r.sun
rsun (x365)             ``eemt-task rsun-day``              daily total, hours,
                                                            beam, diffuse, flat
summary (x12, +12)      ``eemt-task rsum``                  monthly sums
terrain (x1, eemt)      ``eemt-task twi``                   ``terrain/twi.tif``
daymet-fetch (LOCAL)    ``eemt-task daymet-fetch``          ``daymet/*_{year}.nc``
eemt (per year, month)  ``eemt-task eemt-month``            ``eemt/EEMT_*_{mon}_{year}``
======================  ==================================  =======================

The 12 leap-year sums (``*/monthly_leap/``) are generated when the EEMT year range
contains a leap year. ``daymet-fetch`` rules (one per year, all four variables) run
on the manager (``LOCAL``: workers may have no network) and are omitted when the
Daymet files are supplied with ``--daymet-dir`` (offline and CI runs). The rule of the
first year also declares ``daymet/elevation.nc`` (the SDR-046 A reference elevation
the EEMT driver reads), so exactly one rule writes it. The EEMT arithmetic is in
``eemt_workflow.drivers.monthly``; ``eemt-task eemt-month`` only calls it.

:func:`with_code_check` adds ``--expect-code DIGEST`` to every ``eemt-task``
command: the task refuses to run when its own code version is not the manager's
(F-C-546; :mod:`eemt_workflow.provenance`).

Each rule asks for one core (``CORES=1``) and nothing else: Makeflow runs a rule only
when its resource request fits, and the former requests (threads x 1000 MB of memory,
threads x 2000 MB of disk) made it run nothing on smaller hosts (F-C-004).
"""

from __future__ import annotations

import shlex
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, replace

from eemt_core.calendar import Calendar, is_leap_year, month_ranges
from eemt_workflow import layout

__all__ = [
    "EEMT_PRODUCTS",
    "Rule",
    "SolarParams",
    "eemt_rules",
    "month_day_table",
    "render",
    "solar_rules",
    "with_code_check",
]


def month_day_table(*, leap: bool = False) -> tuple[tuple[int, int], ...]:
    """First and last r.sun day of each month (inclusive), index 0 = January.

    From :func:`eemt_core.calendar.month_ranges` (SDR-018 A): the non-leap table
    (May = days 121..151) or, with ``leap``, the Daymet leap table (February 29
    present, December 31 dropped: February = 32..60, December = 336..365). The r.sun
    day equals the Daymet ``yday`` in every year, so the leap table pairs the same
    r.sun days with the months of a leap year.
    """
    code = Calendar.DAYMET_LEAP if leap else Calendar.NONLEAP
    return tuple(
        (int(r.first_doy), int(r.last_doy))
        for r in (month_ranges(code, m) for m in range(1, 13))
    )


@dataclass(frozen=True)
class SolarParams:
    """r.sun parameters of every daily task.

    ``step_hours`` is written to ``r.sun step=`` unchanged (decimal hours).
    """

    step_hours: float
    linke: float
    albedo: float
    nprocs: int = 1

    def __post_init__(self) -> None:
        if not 0.0 < self.step_hours <= 24.0:
            raise ValueError(f"r.sun step must be in (0, 24] hours: {self.step_hours}")
        if not 0.0 < self.linke <= 8.0:
            raise ValueError(f"Linke turbidity out of range: {self.linke}")
        if not 0.0 <= self.albedo <= 1.0:
            raise ValueError(f"albedo out of range: {self.albedo}")
        if self.nprocs < 1:
            raise ValueError(f"nprocs must be at least 1: {self.nprocs}")


@dataclass(frozen=True)
class Rule:
    """One Makeflow rule: ``outputs : inputs`` then ``command``."""

    category: str
    outputs: tuple[str, ...]
    inputs: tuple[str, ...]
    command: tuple[str, ...]
    local: bool = False

    def text(self) -> str:
        cmd = " ".join(shlex.quote(a) for a in self.command)
        prefix = "LOCAL " if self.local else ""
        return f"{' '.join(self.outputs)} : {' '.join(self.inputs)}\n\t{prefix}{cmd}\n"


def _num(x: float) -> str:
    """A number as text that round-trips exactly (``repr`` of a float)."""
    return repr(float(x))


def prep_rule() -> Rule:
    return Rule(
        "prep",
        (layout.WORK_SLOPE, layout.WORK_ASPECT),
        (layout.WORK_DEM,),
        (
            "eemt-task",
            "rsun-prep",
            "--dem",
            layout.WORK_DEM,
            "--slope",
            layout.WORK_SLOPE,
            "--aspect",
            layout.WORK_ASPECT,
        ),
    )


def rsun_rule(day: int, p: SolarParams) -> Rule:
    """r.sun on the terrain (global, beam and diffuse irradiation, insolation time)
    and, in the same task, on a horizontal unshaded surface at the same elevation
    (slope = aspect = 0, ``-p``). SDR-009 A: S_i = (beam + diffuse on the terrain,
    shadows on) / (flat run)."""
    outputs = (
        layout.daily_total(day),
        layout.daily_hours(day),
        layout.daily_beam(day),
        layout.daily_diffuse(day),
        layout.daily_flat(day),
    )
    return Rule(
        "rsun",
        outputs,
        (layout.WORK_DEM, layout.WORK_SLOPE, layout.WORK_ASPECT),
        (
            "eemt-task",
            "rsun-day",
            "--dem",
            layout.WORK_DEM,
            "--slope",
            layout.WORK_SLOPE,
            "--aspect",
            layout.WORK_ASPECT,
            "-d",
            str(day),
            "-s",
            _num(p.step_hours),
            "-l",
            _num(p.linke),
            "-a",
            _num(p.albedo),
            "-n",
            str(p.nprocs),
            "--total",
            outputs[0],
            "--hours",
            outputs[1],
            "--beam",
            outputs[2],
            "--diffuse",
            outputs[3],
            "--flat",
            outputs[4],
        ),
    )


def summary_rule(month: int, days: Sequence[int], *, leap: bool = False) -> Rule:
    groups = (
        (layout.monthly_total(month, leap=leap), [layout.daily_total(d) for d in days]),
        (layout.monthly_hours(month, leap=leap), [layout.daily_hours(d) for d in days]),
        (layout.monthly_beam(month, leap=leap), [layout.daily_beam(d) for d in days]),
        (
            layout.monthly_diffuse(month, leap=leap),
            [layout.daily_diffuse(d) for d in days],
        ),
        (layout.monthly_flat(month, leap=leap), [layout.daily_flat(d) for d in days]),
    )
    command: list[str] = ["eemt-task", "rsum"]
    inputs: list[str] = []
    for out, ins in groups:
        command += ["--sum", out, *ins]
        inputs += ins
    return Rule(
        "summary", tuple(out for out, _ in groups), tuple(inputs), tuple(command)
    )


def solar_rules(
    p: SolarParams, days: Iterable[int] = layout.DAYS, *, leap_sums: bool = False
) -> list[Rule]:
    """prep, one r.sun rule per day and one summary per month whose days are all in
    ``days`` (all 12 for the default full year); with ``leap_sums`` also the 12
    sums over the Daymet leap table (``*/monthly_leap/``)."""
    day_set = sorted(set(days))
    for d in day_set:
        layout.daily_total(d)  # validates 1..365
    rules = [prep_rule()]
    rules += [rsun_rule(d, p) for d in day_set]
    have = set(day_set)
    for leap in (False, True) if leap_sums else (False,):
        for month, (first, last) in enumerate(month_day_table(leap=leap), start=1):
            month_days = list(range(first, last + 1))
            if have.issuperset(month_days):
                rules.append(summary_rule(month, month_days, leap=leap))
    return rules


#: EEMT products of every (year, month) rule.
EEMT_PRODUCTS = ("EEMT_Trad", "EEMT_Topo")


def terrain_rule() -> Rule:
    return Rule(
        "terrain",
        (layout.twi(),),
        (layout.WORK_DEM,),
        ("eemt-task", "twi", "--dem", layout.WORK_DEM, "--out", layout.twi()),
    )


def daymet_fetch_rule(year: int, *, elevation: bool = False) -> Rule:
    """Download the year's Daymet variables (and, with ``elevation``, the cell
    elevations) on the manager. Each file is named on the command line."""
    files = [(v, layout.daymet_file(v, year)) for v in layout.DAYMET_VARS]
    outputs = [out for _, out in files]
    command = ["eemt-task", "daymet-fetch", "--dem", layout.WORK_DEM]
    command += ["--year", str(year)]
    for var, out in files:
        command += ["--file", var, out]
    if elevation:
        outputs.append(layout.daymet_elevation())
        command += ["--elevation", layout.daymet_elevation()]
    return Rule(
        "daymet", tuple(outputs), (layout.WORK_DEM,), tuple(command), local=True
    )


def eemt_month_rule(year: int, month: int) -> Rule:
    """EEMT for one month. Inputs: the DEM, the TWI, the month's solar sums (Daymet
    leap table in leap years), the year's Daymet files and the Daymet cell
    elevations; every file the driver reads must be declared here so that Work Queue
    stages it."""
    leap = bool(is_leap_year(year))
    inputs = (
        layout.WORK_DEM,
        layout.twi(),
        layout.monthly_total(month, leap=leap),
        layout.monthly_hours(month, leap=leap),
        layout.monthly_flat(month, leap=leap),
        layout.monthly_beam(month, leap=leap),
        layout.monthly_diffuse(month, leap=leap),
        *(layout.daymet_file(v, year) for v in layout.DAYMET_VARS),
        layout.daymet_elevation(),
    )
    outputs = tuple(layout.eemt_month(p, month, year) for p in EEMT_PRODUCTS)
    command = [
        "eemt-task",
        "eemt-month",
        "--dem",
        layout.WORK_DEM,
        "--solar-dir",
        ".",
        "--daymet-dir",
        "daymet",
        "--twi",
        layout.twi(),
        "--year",
        str(year),
        "--month",
        str(month),
    ]
    for product, out in zip(EEMT_PRODUCTS, outputs, strict=True):
        command += ["--product", product, out]
    return Rule("eemt", outputs, inputs, tuple(command))


def eemt_rules(
    p: SolarParams, years: Sequence[int], *, fetch_daymet: bool = True
) -> list[Rule]:
    """The full EEMT workflow: the solar rules (with leap sums when a year in
    ``years`` is a leap year), the terrain rule, Daymet fetches (unless the files
    are staged) and one EEMT rule per (year, month)."""
    if not years:
        raise ValueError("the EEMT workflow needs at least one year")
    leap = any(bool(is_leap_year(y)) for y in years)
    rules = solar_rules(p, leap_sums=leap)
    rules.append(terrain_rule())
    if fetch_daymet:
        rules += [daymet_fetch_rule(y, elevation=k == 0) for k, y in enumerate(years)]
    rules += [eemt_month_rule(y, m) for y in years for m in range(1, 13)]
    return rules


def with_code_check(rules: Iterable[Rule], digest: str) -> list[Rule]:
    """``rules`` with ``--expect-code digest`` after the task name of every
    ``eemt-task`` command (``eemt-task TASK --expect-code DIGEST ...``)."""
    if not digest or not all(c in "0123456789abcdef" for c in digest):
        raise ValueError(f"not a hex digest: {digest!r}")
    out = []
    for r in rules:
        if r.command[:1] == ("eemt-task",) and "--expect-code" not in r.command:
            r = replace(
                r, command=(*r.command[:2], "--expect-code", digest, *r.command[2:])
            )
        out.append(r)
    return out


def render(rules: Iterable[Rule]) -> str:
    """The Makeflow file for ``rules``, grouped by category, one core per rule."""
    lines = [
        "# Generated by eemt_workflow.makeflow; paths are relative to the output",
        "# directory (Makeflow's working directory).",
    ]
    category = None
    for rule in rules:
        if rule.category != category:
            category = rule.category
            lines += ["", f'CATEGORY="{category}"', "CORES=1"]
        lines += ["", rule.text().rstrip("\n")]
    return "\n".join(lines) + "\n"
