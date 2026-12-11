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
rsun (x365)             ``eemt-task rsun-day``              daily total, hours, flat
summary (x12, +12)      ``eemt-task rsum``                  monthly sums
======================  ==================================  =======================

Each rule asks for one core (``CORES=1``) and nothing else: Makeflow runs a rule only
when its resource request fits, and the former requests (threads x 1000 MB of memory,
threads x 2000 MB of disk) made it run nothing on smaller hosts (F-C-004).
"""

from __future__ import annotations

import shlex
from collections.abc import Iterable, Sequence
from dataclasses import dataclass

from eemt_core.calendar import Calendar, month_ranges
from eemt_workflow import layout

__all__ = [
    "Rule",
    "SolarParams",
    "month_day_table",
    "render",
    "solar_rules",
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
    """r.sun on the terrain (global irradiation, insolation time) and, in the same
    task, on a horizontal unshaded surface at the same elevation (slope = aspect =
    0, ``-p``): the denominator of the solar index S_i (SDR-009 A)."""
    outputs = (layout.daily_total(day), layout.daily_hours(day), layout.daily_flat(day))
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
            "--flat",
            outputs[2],
        ),
    )


def summary_rule(month: int, days: Sequence[int], *, leap: bool = False) -> Rule:
    groups = (
        (layout.monthly_total(month, leap=leap), [layout.daily_total(d) for d in days]),
        (layout.monthly_hours(month, leap=leap), [layout.daily_hours(d) for d in days]),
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
