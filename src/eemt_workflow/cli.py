# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Command-line contract of the EEMT workflows: ``eemt-workflow``.

::

    eemt-workflow solar --dem PATH --output DIR [--step-minutes 15] [--linke 1.9]
                        [--albedo 0.2] [--num-threads N] [--job-id ID]
                        [--batch-type local|wq] [--password-file PATH] [--port N]
                        [--project-name NAME]
    eemt-workflow eemt  (the same options) --start-year Y --end-year Y
                        [--daymet-dir DIR]
    eemt-workflow wq-password init [PATH]

The solar time step is given in **minutes** (``--step-minutes``, 1-60, default 15) and
converted once, by :func:`step_minutes_to_hours`, to the decimal hours that GRASS
``r.sun step=`` expects. The legacy ``--step`` flag is refused with a message naming
the new flag, because older callers passed minutes that r.sun read as hours
(SDR-017).

Local batch mode (the default) uses no password. Work Queue mode
(``--batch-type wq``) needs ``--password-file`` naming a file the user created (for
example with ``eemt-workflow wq-password init``) that is not readable by group or
others. Nothing ships or defaults a password file.

Progress is reported on stdout, one event per line, as
``::eemt-progress:: {"stage": ..., "done": n, "total": m}``; the final status is the
process exit code. This module holds the parser and the unit conversion; the run
itself is implemented in a later step (``main`` raises ``NotImplementedError`` for
``solar`` and ``eemt``).
"""

from __future__ import annotations

import argparse
import math
import os
import secrets
import stat
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import Any, NoReturn

from eemt_core._registry import equation

__all__ = [
    "ALBEDO_DEFAULT",
    "LINKE_DEFAULT",
    "STEP_MINUTES_DEFAULT",
    "STEP_MINUTES_RANGE",
    "build_parser",
    "check_password_file",
    "default_password_path",
    "init_password_file",
    "main",
    "step_minutes_to_hours",
]

STEP_MINUTES_DEFAULT = 15.0
STEP_MINUTES_RANGE = (1.0, 60.0)
# Linke turbidity default 1.9 everywhere (SDR-069, approved by the owner).
LINKE_DEFAULT = 1.9
ALBEDO_DEFAULT = 0.2
BATCH_TYPES = ("local", "wq")


@equation("time.step_minutes_to_hours")
def step_minutes_to_hours[T](step_minutes: T) -> T:
    """Solar time step in minutes [min] -> decimal hours [h] for ``r.sun step=``.

    ``step_hours = step_minutes / 60`` (1 h = 60 min; BIPM SI Brochure, 9th ed.,
    Table 8). GRASS ``r.sun step=`` is in decimal hours (GRASS 8.5.0
    raster/r.sun/main.c:463-464), so 15 minutes is ``step=0.25``. Broadcasts over
    NumPy arrays, keeps the float dtype, NaN in gives NaN out. The CLI accepts 1-60
    minutes; this function itself does not clip.
    """
    return step_minutes / 60.0  # type: ignore[operator, return-value]


# --- argument types -------------------------------------------------------------


def _finite(text: str) -> float:
    try:
        value = float(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"not a number: {text!r}") from None
    if not math.isfinite(value):
        raise argparse.ArgumentTypeError(f"not a finite number: {text!r}")
    return value


def _step_minutes(text: str) -> float:
    value = _finite(text)
    lo, hi = STEP_MINUTES_RANGE
    if not lo <= value <= hi:
        raise argparse.ArgumentTypeError(
            f"--step-minutes must be in [{lo:g}, {hi:g}] minutes, got {text}"
        )
    return value


def _linke(text: str) -> float:
    value = _finite(text)
    if not 0.0 < value <= 8.0:
        raise argparse.ArgumentTypeError(f"--linke must be in (0, 8], got {text}")
    return value


def _albedo(text: str) -> float:
    value = _finite(text)
    if not 0.0 <= value <= 1.0:
        raise argparse.ArgumentTypeError(f"--albedo must be in [0, 1], got {text}")
    return value


def _positive_int(text: str) -> int:
    try:
        value = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"not an integer: {text!r}") from None
    if value < 1:
        raise argparse.ArgumentTypeError(f"must be at least 1, got {text}")
    return value


def _port(text: str) -> int:
    try:
        value = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"not an integer: {text!r}") from None
    if not 0 <= value <= 65535:
        raise argparse.ArgumentTypeError(f"port must be in [0, 65535], got {text}")
    return value


def _year(text: str) -> int:
    try:
        value = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"not a year: {text!r}") from None
    if value < 1980:
        raise argparse.ArgumentTypeError(f"Daymet starts in 1980, got {text}")
    return value


class _RemovedStep(argparse.Action):
    """``--step`` was minutes handed to r.sun as hours; refuse it by name."""

    def __call__(
        self,
        parser: argparse.ArgumentParser,
        namespace: argparse.Namespace,
        values: Any,
        option_string: str | None = None,
    ) -> NoReturn:
        parser.error(
            "--step is no longer accepted: give the time step in minutes with "
            "--step-minutes (1-60, default 15); it is converted once to the decimal "
            "hours r.sun expects"
        )


# --- password file ----------------------------------------------------------------


def default_password_path() -> Path:
    """Default target of ``wq-password init`` (outside any checkout)."""
    base = os.environ.get("XDG_CONFIG_HOME") or str(Path.home() / ".config")
    return Path(base) / "eemt" / "wq-password"


def check_password_file(path: Path) -> Path:
    """Return ``path`` if it is a regular file readable only by its owner.

    Raises ``ValueError`` with the reason otherwise. The content is never read here.
    """
    try:
        st = path.stat()
    except OSError as exc:
        raise ValueError(
            f"password file {path} cannot be read: {exc.strerror}"
        ) from None
    if not stat.S_ISREG(st.st_mode):
        raise ValueError(f"password file {path} is not a regular file")
    if st.st_mode & 0o077:
        raise ValueError(
            f"password file {path} is accessible by group or others "
            f"(mode {stat.S_IMODE(st.st_mode):04o}); run: chmod 600 {path}"
        )
    return path


def init_password_file(path: Path) -> Path:
    """Write a new random Work Queue password to ``path`` with mode 0600.

    Refuses to overwrite an existing file (``FileExistsError``). The secret is never
    printed or logged.
    """
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        os.fchmod(fd, 0o600)
        os.write(fd, (secrets.token_hex(32) + "\n").encode())
    finally:
        os.close(fd)
    return path


# --- parser -----------------------------------------------------------------------


class _Parser(argparse.ArgumentParser):
    """Top-level parser: checks the rules that span several options."""

    def parse_args(  # type: ignore[override]
        self,
        args: Sequence[str] | None = None,
        namespace: argparse.Namespace | None = None,
    ) -> argparse.Namespace:
        ns = super().parse_args(args, namespace)
        if ns.command in ("solar", "eemt"):
            self._check_run(ns)
        return ns

    def _check_run(self, ns: argparse.Namespace) -> None:
        if ns.batch_type == "local":
            if ns.password_file is not None:
                self.error(
                    "--password-file is only used with --batch-type wq "
                    "(local batch mode needs no password)"
                )
        else:
            if ns.password_file is None:
                self.error(
                    "--batch-type wq needs --password-file PATH "
                    "(create one with: eemt-workflow wq-password init PATH)"
                )
            try:
                check_password_file(ns.password_file)
            except ValueError as exc:
                self.error(str(exc))
        if ns.command == "eemt" and ns.end_year < ns.start_year:
            self.error("--end-year must not be before --start-year")


def _add_run_options(p: argparse.ArgumentParser) -> None:
    p.add_argument("--dem", type=Path, required=True, help="input DEM (GeoTIFF)")
    p.add_argument("--output", type=Path, required=True, help="output directory")
    p.add_argument(
        "--step-minutes",
        type=_step_minutes,
        default=STEP_MINUTES_DEFAULT,
        help="r.sun time step in minutes, 1-60 (default: %(default)g)",
    )
    p.add_argument("--step", nargs="?", action=_RemovedStep, help=argparse.SUPPRESS)
    p.add_argument(
        "--linke",
        type=_linke,
        default=LINKE_DEFAULT,
        help="Linke atmospheric turbidity, (0, 8] (default: %(default)g, SDR-069)",
    )
    p.add_argument(
        "--albedo",
        type=_albedo,
        default=ALBEDO_DEFAULT,
        help="ground albedo, [0, 1] (default: %(default)g)",
    )
    p.add_argument(
        "--num-threads",
        type=_positive_int,
        default=1,
        help="parallel tasks / r.sun nprocs (default: %(default)s)",
    )
    p.add_argument("--job-id", help="identifier recorded in the provenance sidecar")
    p.add_argument(
        "--batch-type",
        choices=BATCH_TYPES,
        default="local",
        help="Makeflow batch system (default: %(default)s; wq = Work Queue)",
    )
    p.add_argument(
        "--password-file",
        type=Path,
        help="Work Queue password file (wq only; mode 0600, never defaulted)",
    )
    p.add_argument("--port", type=_port, help="Work Queue manager port (wq only)")
    p.add_argument("--project-name", help="Work Queue project name (wq only)")


def build_parser() -> argparse.ArgumentParser:
    """The ``eemt-workflow`` parser. ``allow_abbrev`` is off so ``--step`` (or any
    prefix) can never silently match ``--step-minutes``."""
    parser = _Parser(
        prog="eemt-workflow",
        description="Run the EEMT solar or EEMT workflow on a DEM.",
        allow_abbrev=False,
    )
    sub = parser.add_subparsers(dest="command", required=True, metavar="COMMAND")

    solar = sub.add_parser(
        "solar", help="daily and monthly r.sun irradiation", allow_abbrev=False
    )
    _add_run_options(solar)

    eemt = sub.add_parser(
        "eemt", help="solar + Daymet climate -> EEMT", allow_abbrev=False
    )
    _add_run_options(eemt)
    eemt.add_argument("--start-year", type=_year, required=True)
    eemt.add_argument("--end-year", type=_year, required=True)
    eemt.add_argument(
        "--daymet-dir", type=Path, help="directory with already downloaded Daymet files"
    )

    pw = sub.add_parser(
        "wq-password", help="manage the Work Queue password file", allow_abbrev=False
    )
    pw_sub = pw.add_subparsers(dest="pw_command", required=True, metavar="ACTION")
    init = pw_sub.add_parser(
        "init",
        help="write a new random password (mode 0600); refuses to overwrite",
        allow_abbrev=False,
    )
    init.add_argument(
        "path",
        nargs="?",
        type=Path,
        help="where to write it (default: $XDG_CONFIG_HOME/eemt/wq-password)",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Entry point of ``eemt-workflow``; returns the process exit status."""
    args = build_parser().parse_args(argv)
    if args.command == "wq-password":
        path = args.path or default_password_path()
        try:
            init_password_file(path)
        except FileExistsError:
            print(f"eemt-workflow: {path} exists; not overwritten", file=sys.stderr)
            return 1
        print(f"Work Queue password written to {path} (mode 0600)")
        return 0
    raise NotImplementedError(
        f"eemt-workflow {args.command}: the workflow run is not implemented yet"
    )


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
