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

Work Queue workers connect to the manager by host and port (``work_queue_worker
HOST PORT``). The manager gets no project name unless ``--project-name`` is given:
with a project name Makeflow advertises the manager (host address, port, working
directory, which is the output path) to the CCTools catalog servers
(``$CATALOG_HOST``, by default the public :data:`DEFAULT_CATALOG_HOSTS`), so that
is opt-in only (F-C-543).

A run writes the Makeflow file (:mod:`eemt_workflow.makeflow`) into
``OUTPUT/_workflow/`` and runs ``makeflow`` in ``OUTPUT`` with ``subprocess`` (an
argument list, never a shell). Progress is reported on stdout, one event per line, as
``::eemt-progress:: {"stage": ..., "done": n, "total": m}``; the final status is the
process exit code, which is Makeflow's own exit code (0 success, non-zero failure).
SIGTERM and SIGINT are forwarded to Makeflow, which stops its tasks, so ``docker
stop`` ends a job promptly even when this process is the container's PID 1.

An output directory that already holds results is reused (Makeflow resumes) only if
its provenance sidecar (:mod:`eemt_workflow.provenance`) matches the requested run;
otherwise the run is refused with exit status 2 before anything is written.

Test-only option: ``--test-days LIST`` (comma-separated r.sun days, hidden from
``--help``) restricts the daily rules to those days and emits only the monthly sums
whose days are all included. It exists so the Work Queue loopback test can run a
real pipeline slice in minutes; it is recorded in the provenance sidecar.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import secrets
import shutil
import signal
import stat
import subprocess
import sys
import threading
import uuid
from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from types import FrameType
from typing import Any, NoReturn

from eemt_core._arrays import reject_multi_output
from eemt_core._registry import equation
from eemt_core.calendar import is_leap_year
from eemt_workflow import layout, makeflow, provenance

__all__ = [
    "ALBEDO_DEFAULT",
    "LINKE_DEFAULT",
    "LINKE_RANGE",
    "PROGRESS_PREFIX",
    "DemError",
    "DemInfo",
    "gpu_rsun_command",
    "run_gpu_engine",
    "inspect_dem",
    "makeflow_command",
    "run_workflow",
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
#: Valid Linke turbidity (SDR-069 A: overridable per run within [1.0, 8.0]).
LINKE_RANGE = (1.0, 8.0)
ALBEDO_DEFAULT = 0.2
PROGRESS_PREFIX = "::eemt-progress::"
BATCH_TYPES = ("local", "wq")
#: Catalog servers CCTools 7.17.6 advertises a named Work Queue manager to when
#: $CATALOG_HOST is unset (makeflow -d wq: "Advertising manager status to the catalog
#: server(s) at catalog.cse.nd.edu,backup-catalog.cse.nd.edu").
DEFAULT_CATALOG_HOSTS = "catalog.cse.nd.edu,backup-catalog.cse.nd.edu"


@equation("time.step_minutes_to_hours")
def step_minutes_to_hours[T](step_minutes: T) -> T:
    """Solar time step in minutes [min] -> decimal hours [h] for ``r.sun step=``.

    ``step_hours = step_minutes / 60`` (1 h = 60 min; BIPM SI Brochure, 9th ed.,
    Table 8). GRASS ``r.sun step=`` is in decimal hours (GRASS 8.5.0
    raster/r.sun/main.c:463-464), so 15 minutes is ``step=0.25``. Broadcasts over
    NumPy arrays, keeps the float dtype, NaN in gives NaN out. The CLI accepts 1-60
    minutes; this function itself does not clip. A whole multi-output result (a
    NamedTuple) is refused, as in every core function (F-C-570).
    """
    reject_multi_output(step_minutes)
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
    lo, hi = LINKE_RANGE
    if not lo <= value <= hi:
        raise argparse.ArgumentTypeError(
            f"--linke must be in [{lo:g}, {hi:g}], got {text}"
        )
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


def _days(text: str) -> tuple[int, ...]:
    try:
        days = tuple(sorted({int(d) for d in text.split(",") if d.strip()}))
    except ValueError:
        raise argparse.ArgumentTypeError(f"not a list of days: {text!r}") from None
    if not days or days[0] < 1 or days[-1] > 365:
        raise argparse.ArgumentTypeError(f"days must be in 1..365: {text!r}")
    return days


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
        help="Linke atmospheric turbidity, 1-8 (default: %(default)g, SDR-069)",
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
    p.add_argument(
        "--project-name",
        help="Work Queue project name (wq only; default: none). Opt-in: with a "
        "project name the manager advertises its host, port and output path to the "
        f"CCTools catalog servers ($CATALOG_HOST, default the public "
        f"{DEFAULT_CATALOG_HOSTS}); workers do not need it, they connect by host "
        "and port",
    )
    p.add_argument("--test-days", type=_days, help=argparse.SUPPRESS)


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
        "--daymet-dir",
        type=Path,
        help="directory with already downloaded Daymet files: {var}_{year}.nc for "
        "prcp, tmax, tmin, vp and every year, and elevation.nc",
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


# --- DEM checks -------------------------------------------------------------------


class DemError(ValueError):
    """The DEM cannot be used."""


@dataclass(frozen=True)
class DemInfo:
    """What the run needs to know about the DEM."""

    path: Path
    width: int
    height: int
    crs_wkt: str


def inspect_dem(path: Path) -> DemInfo:
    """Open ``path`` with GDAL and check that it is a single-band raster in a
    projected CRS in metres, horizontal and (for a compound CRS) vertical: a DEM
    without a CRS would be placed at a fictitious location (F-C-084), a geographic
    one would give r.slope.aspect degrees as horizontal distances, and one in feet
    would pass the solar stage and be refused only by the EEMT drivers (F-C-571;
    the same check, ``eemt_workflow.raster.metre_crs_problem``). The file name and
    suffix do not matter (F-C-017)."""
    if not path.is_file():
        raise DemError(f"DEM not found: {path}")
    try:
        from osgeo import gdal

        from eemt_workflow.raster import metre_crs_problem
    except ImportError as exc:  # pragma: no cover - the workflow image has GDAL
        raise DemError(f"GDAL Python bindings are needed to read {path}") from exc
    gdal.UseExceptions()
    try:
        ds = gdal.Open(str(path))
    except RuntimeError as exc:
        raise DemError(f"cannot read DEM {path}: {exc}") from None
    if ds.RasterCount < 1:
        raise DemError(f"DEM {path} has no raster band")
    wkt = ds.GetProjection()
    problem = metre_crs_problem(wkt)
    if problem is not None:
        raise DemError(
            f"DEM {path} {problem}; reproject it to a projected CRS in metres "
            "(for example UTM) first"
        )
    return DemInfo(path, ds.RasterXSize, ds.RasterYSize, wkt)


# --- Makeflow ---------------------------------------------------------------------


def makeflow_command(
    args: argparse.Namespace, mf: str, port_file: str | None = None
) -> list[str]:
    """The ``makeflow`` argument list (run with ``cwd`` = the output directory).

    ``--do-not-save-failed-output``: Makeflow otherwise moves a failed rule's partial
    outputs into ``makeflow.failed.N/`` in the output directory.
    """
    cmd = ["makeflow", f"--batch-type={args.batch_type}", "--do-not-save-failed-output"]
    if args.batch_type == "local":
        cmd.append(f"--local-cores={args.num_threads}")
    else:
        cmd.append(f"--password={args.password_file.absolute()}")
        if args.port:
            cmd.append(f"--port={args.port}")
        elif port_file is not None:
            cmd.append(f"--port-file={port_file}")
        if args.project_name:  # opt-in only: it publishes the manager (F-C-543)
            cmd.append(f"--project-name={args.project_name}")
    cmd.append(mf)
    return cmd


def emit_progress(stage: str, done: int, total: int) -> None:
    """One ``::eemt-progress::`` line on stdout."""
    event = {"stage": stage, "done": done, "total": total}
    print(f"{PROGRESS_PREFIX} {json.dumps(event)}", flush=True)


def _follow_log(log: Path, stop: threading.Event, total: int) -> None:
    """Emit a progress line whenever the Makeflow log records more completed rules.

    Log lines (CCTools 7.17) are ``time node state job waiting running complete
    failed aborted total``; comment lines start with ``#``.
    """
    done = -1
    pos = 0
    buf = ""
    while True:
        finished = stop.is_set()
        try:
            with open(log, encoding="utf-8", errors="replace") as fh:
                fh.seek(pos)
                buf += fh.read()
                pos = fh.tell()
        except FileNotFoundError:
            pass
        *lines, buf = buf.split("\n")
        for line in lines:
            fields = line.split()
            if not fields or fields[0].startswith("#") or len(fields) < 10:
                continue
            try:
                complete = int(fields[6])
            except ValueError:
                continue
            if complete != done:
                done = complete
                emit_progress("makeflow", done, total)
        if finished:
            return
        stop.wait(1.0)


def run_makeflow(cmd: Sequence[str], cwd: Path, log: Path, total: int) -> int:
    """Run Makeflow, stream progress, forward SIGTERM/SIGINT; return its exit code."""
    try:
        proc = subprocess.Popen(list(cmd), cwd=cwd)
    except FileNotFoundError:
        print("eemt-workflow: makeflow not found on PATH", file=sys.stderr)
        return 127
    stop = threading.Event()
    follower = threading.Thread(
        target=_follow_log, args=(log, stop, total), daemon=True
    )
    follower.start()

    def forward(signum: int, _frame: FrameType | None) -> None:
        if proc.poll() is None:
            proc.send_signal(signum)

    previous: dict[int, Callable[..., Any] | int | None] = {}
    if threading.current_thread() is threading.main_thread():
        for sig in (signal.SIGTERM, signal.SIGINT):
            previous[sig] = signal.signal(sig, forward)
    try:
        rc = proc.wait()
    finally:
        for sig, handler in previous.items():
            signal.signal(sig, handler)
        stop.set()
        follower.join(timeout=5)
    return rc


# --- run --------------------------------------------------------------------------


def _run_parameters(args: argparse.Namespace, step_hours: float) -> dict[str, Any]:
    params: dict[str, Any] = {
        "step_minutes": args.step_minutes,
        "step_hours": step_hours,
        "linke": args.linke,
        "albedo": args.albedo,
        "days": list(args.test_days) if args.test_days else "all",
    }
    return params


def daymet_fetch_problem(dem: Path) -> str | None:
    """Why the pipeline's ``daymet-fetch`` rules could not produce every Daymet input
    of ``dem`` (``None`` when they can): the window and backend are those of
    ``eemt-task daymet-fetch`` (``eemt_workflow.daymet.fetch`` with the DEM's LCC
    bounds), and the Earthdata backend writes no ``elevation.nc``
    (``eemt_workflow.daymet.elevation_problem``). Needs GDAL, no network."""
    from eemt_workflow.daymet import elevation_problem
    from eemt_workflow.task_cli import dem_bbox_lcc

    return elevation_problem(dem_bbox_lcc(dem))


def _copy_if_changed(src: Path, dst: Path, sha: str) -> None:
    if dst.exists() and provenance.sha256_file(dst) == sha:
        return
    tmp = dst.with_name(f".{dst.name}.{os.getpid()}.tmp")
    shutil.copyfile(src, tmp)
    os.replace(tmp, dst)


def run_workflow(args: argparse.Namespace) -> int:
    """Generate and run the Makeflow workflow for ``eemt-workflow solar|eemt``;
    return the exit status (Makeflow's, or 2 when the run is refused before it
    starts). ``eemt`` adds the terrain, Daymet and per-month EEMT rules; with
    ``--daymet-dir`` the files ``{var}_{year}.nc`` and ``elevation.nc`` are copied
    into ``daymet/`` (and hashed into the provenance) instead of being fetched."""
    out = args.output.absolute()
    if out.exists() and not out.is_dir():
        print(
            f"eemt-workflow: output {out} exists and is not a directory",
            file=sys.stderr,
        )
        return 2
    try:
        inspect_dem(args.dem)
    except DemError as exc:
        print(f"eemt-workflow: {exc}", file=sys.stderr)
        return 2
    eemt = args.command == "eemt"
    years = list(range(args.start_year, args.end_year + 1)) if eemt else []
    daymet_src: dict[str, Path] = {}
    if eemt and args.daymet_dir is not None:
        for y in years:
            for v in layout.DAYMET_VARS:
                f = args.daymet_dir / Path(layout.daymet_file(v, y)).name
                if not f.is_file():
                    print(f"eemt-workflow: Daymet file missing: {f}", file=sys.stderr)
                    return 2
                daymet_src[layout.daymet_file(v, y)] = f
        # SDR-046 A: the reference elevation is the Daymet cell elevation.
        elev = args.daymet_dir / Path(layout.daymet_elevation()).name
        if not elev.is_file():
            print(
                f"eemt-workflow: Daymet cell elevations missing: {elev} (the "
                "reference elevation of the lapse-rate adjustment, SDR-046 A)",
                file=sys.stderr,
            )
            return 2
        daymet_src[layout.daymet_elevation()] = elev

    if eemt and not daymet_src:
        # Fetch mode: the first year's daymet-fetch rule must also write
        # daymet/elevation.nc (SDR-046 A); refuse now rather than after the solar run
        # when the Daymet backend for this DEM cannot provide it.
        problem = daymet_fetch_problem(args.dem)
        if problem is not None:
            print(f"eemt-workflow: {problem}", file=sys.stderr)
            return 2

    # The one conversion from the user's minutes to r.sun's decimal hours (SDR-017).
    step_hours = float(step_minutes_to_hours(args.step_minutes))
    days = args.test_days or tuple(layout.DAYS)
    if eemt and args.test_days:
        print("eemt-workflow: --test-days is for the solar workflow", file=sys.stderr)
        return 2
    dem_sha = provenance.sha256_file(args.dem)
    inputs = {"dem": dem_sha}
    inputs |= {k: provenance.sha256_file(f) for k, f in daymet_src.items()}
    parameters = _run_parameters(args, step_hours)
    if eemt:
        parameters["years"] = years
        parameters["daymet"] = "staged" if daymet_src else "fetched"
    prov = provenance.Provenance(
        workflow=args.command,
        parameters=parameters,
        inputs=inputs,
        job_id=args.job_id,
    )
    try:
        provenance.check_reuse(out, prov)
    except provenance.ProvenanceMismatch as exc:
        print(f"eemt-workflow: {exc}", file=sys.stderr)
        return 2

    leap = any(bool(is_leap_year(y)) for y in years)
    for d in layout.output_dirs(eemt=eemt, leap=leap):
        (out / d).mkdir(parents=True, exist_ok=True)
    _copy_if_changed(args.dem, out / layout.WORK_DEM, dem_sha)
    for rel, f in daymet_src.items():
        _copy_if_changed(f, out / rel, inputs[rel])

    params = makeflow.SolarParams(step_hours, args.linke, args.albedo, nprocs=1)
    if eemt:
        rules = makeflow.eemt_rules(params, years, fetch_daymet=not daymet_src)
    else:
        rules = makeflow.solar_rules(params, days)
    # Every task checks that it runs the code recorded in the sidecar (F-C-546).
    rules = makeflow.with_code_check(rules, provenance.code_digest(prov.code))
    if args.batch_type == "wq" and prov.code.get("toolchain_lock_sha256") == "none":
        # Outside the image both sides record "none": the check then covers the
        # eemt sources only, not the GRASS, GDAL or CCTools builds of the workers.
        print(
            f"eemt-workflow: warning: no toolchain lock at "
            f"{provenance.toolchain_lock()}: the workers' code check covers the "
            "eemt sources only, not their GRASS, GDAL or CCTools builds; run the "
            "workers from the manager's image",
            file=sys.stderr,
            flush=True,
        )
    (out / layout.WORK_MAKEFLOW).write_text(makeflow.render(rules))
    provenance.write(out, prov)
    emit_progress("generate", 1, 1)

    port_file = f"{layout.WORK}/wq.port" if args.batch_type == "wq" else None
    cmd = makeflow_command(args, layout.WORK_MAKEFLOW, port_file)
    log = out / f"{layout.WORK_MAKEFLOW}.makeflowlog"
    print(f"eemt-workflow: running {' '.join(cmd)} in {out}", flush=True)
    rc = run_makeflow(cmd, out, log, len(rules))
    print(f"eemt-workflow: makeflow exited with status {rc}", flush=True)
    if rc == 0:
        rc = check_outcome(out, rules, log)
    status = "complete" if rc == 0 else "failed"
    provenance.write(out, replace(prov, status=status))
    return rc


def makeflow_log_counts(log: Path) -> tuple[int, int, int] | None:
    """(complete, failed, total) rules from the last node record of a Makeflow log,
    or ``None`` when the log has no node record."""
    last = None
    try:
        text = log.read_text(errors="replace")
    except FileNotFoundError:
        return None
    for line in text.splitlines():
        f = line.split()
        if len(f) >= 10 and not f[0].startswith("#"):
            try:
                last = (int(f[6]), int(f[7]), int(f[9]))
            except ValueError:
                continue
    return last


def check_outcome(out: Path, rules: Sequence[makeflow.Rule], log: Path) -> int:
    """Exit status of a run whose ``makeflow`` exited 0: 0 only when no rule failed
    and every declared output exists, else 1.

    Makeflow 7.17.6 exits 0 when a rule has failed and been given up ("failed too
    many times ... nothing left to do"), so its exit code alone cannot be the job
    status.
    """
    counts = makeflow_log_counts(log)
    missing = [o for r in rules for o in r.outputs if not (out / o).is_file()]
    failed = counts[1] if counts else 0
    if failed or missing:
        print(
            f"eemt-workflow: the workflow did not complete: {failed} rule(s) "
            f"failed, {len(missing)} declared output(s) missing"
            + (f" (first: {missing[0]})" if missing else ""),
            file=sys.stderr,
            flush=True,
        )
        return 1
    return 0


# --- GPU engine (rsun) ------------------------------------------------------------


def gpu_rsun_command(
    rsun: str,
    dem: Path,
    output: Path,
    *,
    step_minutes: float,
    linke: float,
    albedo: float,
) -> list[str]:
    """Argument list for the Rust ``rsun compute`` engine over days 1-365.

    ``rsun --step`` is in decimal hours, like ``r.sun step=``: the step is given
    in minutes and converted once (SDR-017). The ranges are those of
    ``eemt-workflow`` (``ValueError`` otherwise).
    """
    lo, hi = STEP_MINUTES_RANGE
    if not lo <= step_minutes <= hi:
        raise ValueError(f"step must be in [{lo:g}, {hi:g}] minutes: {step_minutes}")
    if not LINKE_RANGE[0] <= linke <= LINKE_RANGE[1]:
        raise ValueError(f"Linke turbidity must be in [1, 8]: {linke}")
    if not 0.0 <= albedo <= 1.0:
        raise ValueError(f"albedo must be in [0, 1]: {albedo}")
    return [
        rsun,
        "compute",
        "--dem",
        str(dem.absolute()),
        "--day",
        "1-365",
        "--step",
        repr(float(step_minutes_to_hours(float(step_minutes)))),
        "--linke",
        repr(float(linke)),
        "--albedo",
        repr(float(albedo)),
        "--gpu",
        "auto",
        "--output-dir",
        str(output.absolute()),
    ]


def gpu_environment(num_threads: int) -> dict[str, str]:
    """Environment of the ``rsun compute`` process: its CPU backend parallelises
    with Rayon, so ``--num_threads`` becomes ``RAYON_NUM_THREADS`` (the GPU backends
    use the device and ignore it)."""
    if int(num_threads) < 1:
        raise ValueError(f"num_threads must be at least 1: {num_threads}")
    return dict(os.environ, RAYON_NUM_THREADS=str(int(num_threads)))


def gpu_monthly_sums(output: Path, *, block_cells: int = 1 << 16) -> list[Path]:
    """Lay out an ``rsun compute --output-dir`` tree like the pipeline's and add the
    monthly sums the CPU pipeline writes.

    ``rsun`` writes ``global/daily/total_sun_day_{d}.tif`` (glob_rad) and
    ``insol/daily/hours_sun_day_{d}.tif`` (insol_time). The insolation files move to
    the layout's ``global/daily`` (:func:`eemt_workflow.layout.daily_hours`). Then
    every complete month of the non-leap calendar that the CPU pipeline uses
    (:func:`eemt_workflow.makeflow.month_day_table`, SDR-018 A) is summed by the core,
    :func:`eemt_core.aggregate.monthly_sum` (row ``time.monthly_sum``, the r.series
    ``-n`` sum: NaN on any day gives NaN), into :func:`layout.monthly_total` and
    :func:`layout.monthly_hours`. A month with a missing day file gets no sum.

    Memory: ``monthly_sum`` takes a whole year on its day axis, so the days are read in
    row blocks of about ``block_cells`` cells into one ``(365, rows, cols)`` float64
    buffer (days outside the month stay NaN and are not read by the sum), plus one
    monthly raster. rsun writes no beam, diffuse or flat-surface rasters, so the GPU
    tree has no S_topo or S_flat and cannot feed the EEMT driver. Returns the monthly
    files written."""
    import numpy as np

    from eemt_core.aggregate import monthly_sum
    from eemt_core.calendar import Calendar, days_in_year
    from eemt_workflow import raster

    if int(block_cells) < 1:
        raise ValueError(f"block_cells must be at least 1: {block_cells}")
    out = Path(output)
    insol = out / "insol" / "daily"
    for d in layout.DAYS:
        src = insol / f"hours_sun_day_{d}.tif"
        if src.is_file():
            dst = out / layout.daily_hours(d)
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.replace(src, dst)
    for leftover in (insol, out / "insol" / "monthly", out / "insol"):
        if leftover.is_dir() and not any(leftover.iterdir()):
            leftover.rmdir()
    written = []
    calendar = Calendar.NONLEAP
    n_days = int(days_in_year(calendar))
    table = makeflow.month_day_table(leap=False)
    year: np.ndarray | None = None
    for month, (first, last) in enumerate(table, start=1):
        for daily, monthly in (
            (layout.daily_total, layout.monthly_total),
            (layout.daily_hours, layout.monthly_hours),
        ):
            files = {d: out / daily(d) for d in range(first, last + 1)}
            if not all(f.is_file() for f in files.values()):
                continue
            grid = raster.info(files[first])
            rows, cols = grid.rows, grid.cols
            step = max(1, int(block_cells) // max(1, cols))
            if year is None or year.shape[1:] != (min(step, rows), cols):
                year = np.full((n_days, min(step, rows), cols), np.nan)
            total = np.empty((rows, cols))
            for r0 in range(0, rows, step):
                r1 = min(rows, r0 + step)
                block = year[:, : r1 - r0]
                for d, f in files.items():
                    block[d - 1] = raster.read(f, window=(r0, r1, 0, cols))[0]
                total[r0:r1] = monthly_sum(calendar, block, month)
            target = out / monthly(month)
            target.parent.mkdir(parents=True, exist_ok=True)
            written.append(raster.write(target, total, grid))
    return written


def gpu_expected_outputs() -> list[str]:
    """Paths, relative to the output directory, that a complete GPU run leaves: the
    daily totals and insolation times of every day, then the monthly sums of both
    (:func:`gpu_monthly_sums` writes all 24 when every day exists)."""
    paths = [layout.daily_total(d) for d in layout.DAYS]
    paths += [layout.daily_hours(d) for d in layout.DAYS]
    paths += [layout.monthly_total(m) for m in range(1, 13)]
    paths += [layout.monthly_hours(m) for m in range(1, 13)]
    return paths


def run_gpu_engine(
    rsun: str,
    dem: Path,
    output: Path,
    *,
    step_minutes: float,
    linke: float,
    albedo: float,
    num_threads: int,
    job_id: str | None = None,
) -> int:
    """Run ``rsun compute`` into ``output`` under the same provenance rule as the
    Makeflow pipeline; return the exit status (rsun's, or 2 when refused).

    The sidecar (:mod:`eemt_workflow.provenance`) names the workflow ``solar-gpu``
    and records the step, Linke turbidity and albedo, the DEM sha256, and, with the
    package code version, the sha256 of the ``rsun`` executable that computes the
    rasters. Both engines write ``global/daily/total_sun_day_{d}.tif``, so a GPU
    run into a GRASS tree, a GRASS run into a GPU tree, a GPU rerun with other
    parameters or another rsun build, and a run into a non-empty directory without
    a sidecar are refused before anything is written (F-C-544; CONTRACT-W2: pre-fix
    and post-fix products are never mixed silently). ``rsun --gpu auto`` chooses its
    backend at run time; the choice is not part of the sidecar. The sidecar says
    ``complete`` only when rsun exits 0 and every :func:`gpu_expected_outputs` file
    exists; otherwise ``failed``, with exit status 1 when rsun itself exited 0.
    """
    cmd = gpu_rsun_command(
        rsun, dem, output, step_minutes=step_minutes, linke=linke, albedo=albedo
    )
    env = gpu_environment(num_threads)
    out = output.absolute()
    if out.exists() and not out.is_dir():
        print(f"run-workflow: output {out} is not a directory", file=sys.stderr)
        return 2
    if not dem.is_file():
        print(f"run-workflow: DEM not found: {dem}", file=sys.stderr)
        return 2
    step_hours = float(step_minutes_to_hours(float(step_minutes)))
    prov = provenance.Provenance(
        workflow="solar-gpu",
        parameters={
            "engine": "rsun",
            "step_minutes": float(step_minutes),
            "step_hours": step_hours,
            "linke": float(linke),
            "albedo": float(albedo),
            "days": "all",
        },
        inputs={"dem": provenance.sha256_file(dem)},
        code={
            **provenance.code_version(),
            "rsun_sha256": provenance.sha256_file(Path(rsun)),
        },
        job_id=job_id,
    )
    try:
        provenance.check_reuse(out, prov)
    except provenance.ProvenanceMismatch as exc:
        print(f"run-workflow: {exc}", file=sys.stderr)
        return 2
    out.mkdir(parents=True, exist_ok=True)
    provenance.write(out, prov)
    rc = subprocess.run(cmd, check=False, env=env).returncode
    if rc == 0:
        written = gpu_monthly_sums(out)
        print(f"run-workflow: {len(written)} monthly sums in {out}")
        # rsun's exit status alone is not the outcome: a build without a compute
        # backend (rsun-cli --no-default-features) writes nothing and exits 0.
        missing = [p for p in gpu_expected_outputs() if not (out / p).is_file()]
        if missing:
            print(
                f"run-workflow: rsun exited 0 but {len(missing)} of "
                f"{len(gpu_expected_outputs())} expected outputs are missing "
                f"(first: {missing[0]})",
                file=sys.stderr,
            )
            rc = 1
    provenance.write(out, replace(prov, status="complete" if rc == 0 else "failed"))
    return rc


# --- entry point ------------------------------------------------------------------


def _wq_password(args: argparse.Namespace) -> int:
    path = args.path or default_password_path()
    try:
        init_password_file(path)
    except FileExistsError:
        print(f"eemt-workflow: {path} exists; not overwritten", file=sys.stderr)
        return 1
    print(f"Work Queue password written to {path} (mode 0600)")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    """Entry point of ``eemt-workflow``; returns the process exit status."""
    args = build_parser().parse_args(argv)
    if args.command == "wq-password":
        return _wq_password(args)
    if args.job_id is None:
        args.job_id = uuid.uuid4().hex[:12]
    # No default project name (F-C-543): Makeflow advertises a named manager to the
    # catalog server; workers find the manager by host and port instead.
    if args.batch_type == "wq" and args.project_name:
        catalog = os.environ.get("CATALOG_HOST") or DEFAULT_CATALOG_HOSTS
        print(
            f"eemt-workflow: --project-name given: the Work Queue manager will be "
            f"advertised (host, port, output path) to the catalog server(s) {catalog}",
            file=sys.stderr,
            flush=True,
        )
    return run_workflow(args)


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
