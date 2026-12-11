# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eemt-task``: the commands that Makeflow rules run.

::

    eemt-task rsun-prep --dem DEM --slope OUT --aspect OUT
    eemt-task rsun-day  --dem DEM --slope S --aspect A -d DAY -s STEP_HOURS -l LINKE
                        -a ALBEDO [-n NPROCS] --total OUT --hours OUT [--flat OUT]
    eemt-task rsum      --sum OUT IN [IN ...] [--sum OUT IN [IN ...]] ...

Every task writes exactly the paths given on its command line (the generator takes
them from :mod:`eemt_workflow.layout`). The GRASS tasks run the packaged scripts in
``eemt_workflow/tasks/`` as ``grass --tmp-project <georeferenced input> --exec bash
<script> ...``: each task gets its own temporary GRASS project, which GRASS removes
when the task ends, so concurrent tasks never share GRASS state and nothing is left
in the output directory (no ``$RANDOM`` locations, no shared ``sol_data``). The exit
status of a task is the exit status of its script.
"""

from __future__ import annotations

import argparse
import math
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

__all__ = ["TASKS_DIR", "build_parser", "grass_command", "main"]

#: The packaged GRASS task scripts.
TASKS_DIR = Path(__file__).resolve().parent / "tasks"


def grass_command(script: str, georef: Path | str, args: Sequence[str]) -> list[str]:
    """``grass --tmp-project GEOREF --exec bash -euo pipefail SCRIPT ARGS...``."""
    path = TASKS_DIR / script
    if not path.is_file():
        raise FileNotFoundError(f"task script missing: {path}")
    return [
        "grass",
        "--tmp-project",
        str(georef),
        "--exec",
        "bash",
        "-euo",
        "pipefail",
        str(path),
        *[str(a) for a in args],
    ]


def _run(cmd: Sequence[str]) -> int:
    sys.stdout.flush()
    return subprocess.run(list(cmd), check=False).returncode


def _abs(p: str) -> str:
    """Absolute path: GRASS may run the script from another directory."""
    return str(Path(p).absolute())


def _finite(text: str) -> float:
    value = float(text)
    if not math.isfinite(value):
        raise argparse.ArgumentTypeError(f"not a finite number: {text!r}")
    return value


def _day(text: str) -> int:
    value = int(text)
    if not 1 <= value <= 365:
        raise argparse.ArgumentTypeError(f"r.sun day must be 1..365, got {text}")
    return value


def _step_hours(text: str) -> float:
    value = _finite(text)
    if not 0.0 < value <= 24.0:
        raise argparse.ArgumentTypeError(f"r.sun step must be in (0, 24] h: {text}")
    return value


# --- tasks ----------------------------------------------------------------------


def rsun_prep(args: argparse.Namespace) -> int:
    return _run(
        grass_command(
            "rsun_prep.sh",
            _abs(args.dem),
            [_abs(args.dem), _abs(args.slope), _abs(args.aspect)],
        )
    )


def rsun_day(args: argparse.Namespace) -> int:
    argv = [
        _abs(args.dem),
        _abs(args.slope),
        _abs(args.aspect),
        str(args.day),
        repr(args.step_hours),
        repr(args.linke),
        repr(args.albedo),
        str(args.nprocs),
        _abs(args.total),
        _abs(args.hours),
    ]
    if args.flat:
        argv.append(_abs(args.flat))
    return _run(grass_command("rsun_day.sh", _abs(args.dem), argv))


def rsum(args: argparse.Namespace) -> int:
    argv: list[str] = []
    for out, *inputs in args.sum:
        if not inputs:
            print(f"eemt-task rsum: --sum {out} has no inputs", file=sys.stderr)
            return 64
        argv += ["-o", _abs(out), *[_abs(i) for i in inputs]]
    first = args.sum[0][1]
    return _run(grass_command("rsum.sh", _abs(first), argv))


# --- parser ---------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="eemt-task",
        description="EEMT workflow tasks (run by Makeflow rules).",
        allow_abbrev=False,
    )
    sub = parser.add_subparsers(dest="task", required=True, metavar="TASK")

    p = sub.add_parser(
        "rsun-prep", help="slope and aspect for r.sun", allow_abbrev=False
    )
    p.add_argument("--dem", required=True)
    p.add_argument("--slope", required=True)
    p.add_argument("--aspect", required=True)
    p.set_defaults(func=rsun_prep)

    p = sub.add_parser("rsun-day", help="r.sun for one day", allow_abbrev=False)
    p.add_argument("--dem", required=True)
    p.add_argument("--slope", required=True)
    p.add_argument("--aspect", required=True)
    p.add_argument("-d", "--day", type=_day, required=True)
    p.add_argument(
        "-s",
        "--step-hours",
        type=_step_hours,
        required=True,
        help="r.sun step= in decimal hours",
    )
    p.add_argument("-l", "--linke", type=_finite, required=True)
    p.add_argument("-a", "--albedo", type=_finite, required=True)
    p.add_argument("-n", "--nprocs", type=int, default=1)
    p.add_argument("--total", required=True)
    p.add_argument("--hours", required=True)
    p.add_argument("--flat")
    p.set_defaults(func=rsun_day)

    p = sub.add_parser("rsum", help="per-cell sums of rasters", allow_abbrev=False)
    p.add_argument(
        "--sum",
        nargs="+",
        action="append",
        required=True,
        metavar="PATH",
        help="OUT IN [IN ...]: write the sum of the INs to OUT (repeatable)",
    )
    p.set_defaults(func=rsum)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Entry point of ``eemt-task``; returns the task's exit status."""
    args = build_parser().parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
