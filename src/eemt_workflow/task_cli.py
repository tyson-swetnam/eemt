# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eemt-task``: the commands that Makeflow rules run.

::

    eemt-task rsun-prep --dem DEM --slope OUT --aspect OUT
    eemt-task rsun-day  --dem DEM --slope S --aspect A -d DAY -s STEP_HOURS -l LINKE
                        -a ALBEDO [-n NPROCS] --total OUT --hours OUT --beam OUT
                        --diffuse OUT [--flat OUT]
    eemt-task rsum      --sum OUT IN [IN ...] [--sum OUT IN [IN ...]] ...
    eemt-task twi       --dem DEM --out OUT
    eemt-task daymet-fetch --dem DEM --year Y --file VAR OUT [--file VAR OUT ...]
                        [--elevation OUT]
    eemt-task eemt-month --dem DEM --solar-dir DIR --daymet-dir DIR --twi TWI
                        --year Y --month M --product NAME OUT [--product NAME OUT]

Every task also accepts ``--expect-code DIGEST`` (the generator always passes it):
the :func:`eemt_workflow.provenance.code_digest` of the code version the manager
records in the sidecar. A task whose own code version (eemt sources and the image's
toolchain lock) has another digest exits with :data:`EXIT_CODE_MISMATCH` before it
computes anything, so a Work Queue worker running other eemt sources, or another
image's toolchain, cannot add rasters to a tree whose sidecar names the manager's
code (F-C-546). Outside the image there is no toolchain lock (``"none"`` on both
sides), so there only the eemt sources are compared.

Every task writes exactly the paths given on its command line (the generator takes
them from :mod:`eemt_workflow.layout`). The GRASS tasks run the packaged scripts in
``eemt_workflow/tasks/`` as ``grass --tmp-project <georeferenced input> --exec bash
<script> ...``: each task gets its own temporary GRASS project, which GRASS removes
when the task ends, so concurrent tasks never share GRASS state and nothing is left
in the output directory (no ``$RANDOM`` locations, no shared ``sol_data``). The exit
status of a task is the exit status of its script.

``twi``, ``daymet-fetch`` and ``eemt-month`` are thin wrappers over functions of the
drivers lane: ``eemt_workflow.twi.compute_twi``, ``eemt_workflow.daymet.fetch`` and
``eemt_workflow.drivers.monthly`` (CONTRACT-W2 "Interfaces between lanes"). No
arithmetic on physical quantities happens here. ``eemt-month`` lets the driver write
into a private directory and then moves each product to the path given on the command
line, so the files Makeflow declared are exactly the files written.
"""

from __future__ import annotations

import argparse
import math
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path

from eemt_workflow.layout import DAYMET_ELEVATION_NAME, DAYMET_VARS

__all__ = [
    "EXIT_CODE_MISMATCH",
    "TASKS_DIR",
    "build_parser",
    "check_code",
    "dem_bbox_lcc",
    "grass_command",
    "main",
]

#: The packaged GRASS task scripts.
TASKS_DIR = Path(__file__).resolve().parent / "tasks"

#: Exit status of a task whose code is not the manager's (sysexits EX_CONFIG).
EXIT_CODE_MISMATCH = 78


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
        _abs(args.beam),
        _abs(args.diffuse),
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


def twi(args: argparse.Namespace) -> int:
    from eemt_workflow.twi import compute_twi

    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    compute_twi(Path(args.dem), out)
    return 0 if out.is_file() else 1


def dem_bbox_lcc(dem: Path, densify: int = 21) -> tuple[float, float, float, float]:
    """Bounds of the DEM in the Daymet LCC (xmin, ymin, xmax, ymax) [m], from
    ``densify`` points along each edge (corner-only transforms miss the curved edges
    of a projected box)."""
    from osgeo import gdal, osr

    from eemt_workflow.daymet import LCC

    gdal.UseExceptions()
    ds = gdal.Open(str(dem))
    gt = ds.GetGeoTransform()
    nx, ny = ds.RasterXSize, ds.RasterYSize
    src = osr.SpatialReference(wkt=ds.GetProjection())
    dst = osr.SpatialReference()
    dst.ImportFromProj4(
        f"+proj=lcc +lat_1={LCC['lat_1']} +lat_2={LCC['lat_2']} +lat_0={LCC['lat_0']} "
        f"+lon_0={LCC['lon_0']} +x_0=0 +y_0=0 +a={LCC['a']} +rf={LCC['inv_f']} "
        "+units=m +no_defs"
    )
    for s in (src, dst):
        s.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
    tr = osr.CoordinateTransformation(src, dst)
    pts = []
    for i in range(densify):
        f = i / (densify - 1)
        for px, py in ((f * nx, 0), (f * nx, ny), (0, f * ny), (nx, f * ny)):
            x = gt[0] + px * gt[1] + py * gt[2]
            y = gt[3] + px * gt[4] + py * gt[5]
            pts.append(tr.TransformPoint(x, y)[:2])
    xs, ys = zip(*pts, strict=True)
    return (min(xs), min(ys), max(xs), max(ys))


def daymet_fetch(args: argparse.Namespace) -> int:
    """Fetch each ``--file VAR OUT`` into a private scratch directory, then move it
    to ``OUT``. The single-pixel backend writes ``elevation.nc`` (and a response
    cache) next to each file it fetches; only a rule that declares ``--elevation``
    keeps it, so one rule writes ``daymet/elevation.nc`` and concurrent fetch rules
    never write the same file."""
    from eemt_workflow.daymet import elevation_problem, fetch

    for var, _ in args.file:
        if var not in DAYMET_VARS:
            print(f"eemt-task daymet-fetch: unknown variable {var!r}", file=sys.stderr)
            return 64
    outs = [Path(out) for _, out in args.file]
    for out in outs:
        out.parent.mkdir(parents=True, exist_ok=True)
    bbox = dem_bbox_lcc(Path(args.dem))
    if args.elevation:
        problem = elevation_problem(bbox)
        if problem is not None:  # before any download
            print(f"eemt-task daymet-fetch: {problem}", file=sys.stderr)
            return 1
    scratch = Path(tempfile.mkdtemp(prefix=".daymet-fetch-", dir=outs[0].parent))
    try:
        fetched = []
        for (var, _), out in zip(args.file, outs, strict=True):
            part = scratch / out.name
            fetch(var, args.year, bbox, part)
            if not part.is_file():
                print(f"eemt-task daymet-fetch: no {var} file written", file=sys.stderr)
                return 1
            fetched.append((part, out))
        if args.elevation:
            elev = scratch / DAYMET_ELEVATION_NAME
            if not elev.is_file():
                print(
                    "eemt-task daymet-fetch: the Daymet backend wrote no elevation.nc "
                    "(the SDR-046 A reference elevation the EEMT driver needs); "
                    "stage it with the Daymet files and --daymet-dir",
                    file=sys.stderr,
                )
                return 1
            target = Path(args.elevation)
            target.parent.mkdir(parents=True, exist_ok=True)
            fetched.append((elev, target))
        for part, out in fetched:
            os.replace(part, out)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    return 0


def eemt_month(args: argparse.Namespace) -> int:
    from eemt_workflow.drivers import monthly

    wanted = {name: Path(out) for name, out in args.product}
    for out in wanted.values():
        out.parent.mkdir(parents=True, exist_ok=True)
    scratch = Path(tempfile.mkdtemp(prefix=".eemt-month-", dir=wanted_dir(wanted)))
    try:
        written = monthly(
            dem=Path(args.dem),
            solar_dir=Path(args.solar_dir),
            daymet_dir=Path(args.daymet_dir),
            out_dir=scratch,
            year=args.year,
            month=args.month,
            twi=Path(args.twi) if args.twi else None,
            products=tuple(wanted),
        )
        missing = sorted(set(wanted) - set(written))
        if missing:
            print(f"eemt-task eemt-month: driver wrote no {missing}", file=sys.stderr)
            return 1
        for name, out in wanted.items():
            os.replace(written[name], out)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    return 0


def wanted_dir(wanted: dict[str, Path]) -> Path:
    """Scratch next to the first output (same file system, so the move is atomic)."""
    return next(iter(wanted.values())).parent


def _month(text: str) -> int:
    value = int(text)
    if not 1 <= value <= 12:
        raise argparse.ArgumentTypeError(f"month must be 1..12, got {text}")
    return value


# --- parser ---------------------------------------------------------------------


def check_code(expected: str) -> str | None:
    """``None`` when this process's code version has the digest ``expected``,
    otherwise the reason (both digests and this side's components)."""
    from eemt_workflow.provenance import code_digest, code_version

    own = code_version()
    digest = code_digest(own)
    if digest == expected:
        return None
    return (
        f"this worker's code version {digest} is not the manager's {expected} "
        f"(here: {own}); run the workers from the manager's image"
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="eemt-task",
        description="EEMT workflow tasks (run by Makeflow rules).",
        allow_abbrev=False,
    )
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument(
        "--expect-code",
        metavar="DIGEST",
        help="refuse to run unless this code version's digest is DIGEST "
        "(passed by the workflow generator)",
    )
    sub = parser.add_subparsers(dest="task", required=True, metavar="TASK")

    p = sub.add_parser(
        "rsun-prep",
        help="slope and aspect for r.sun",
        allow_abbrev=False,
        parents=[common],
    )
    p.add_argument("--dem", required=True)
    p.add_argument("--slope", required=True)
    p.add_argument("--aspect", required=True)
    p.set_defaults(func=rsun_prep)

    p = sub.add_parser(
        "rsun-day", help="r.sun for one day", allow_abbrev=False, parents=[common]
    )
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
    p.add_argument("--beam", required=True, help="r.sun beam_rad (SDR-009 A)")
    p.add_argument("--diffuse", required=True, help="r.sun diff_rad (SDR-009 A)")
    p.add_argument("--flat")
    p.set_defaults(func=rsun_day)

    p = sub.add_parser(
        "rsum", help="per-cell sums of rasters", allow_abbrev=False, parents=[common]
    )
    p.add_argument(
        "--sum",
        nargs="+",
        action="append",
        required=True,
        metavar="PATH",
        help="OUT IN [IN ...]: write the sum of the INs to OUT (repeatable)",
    )
    p.set_defaults(func=rsum)

    p = sub.add_parser(
        "twi", help="topographic wetness index", allow_abbrev=False, parents=[common]
    )
    p.add_argument("--dem", required=True)
    p.add_argument("--out", required=True)
    p.set_defaults(func=twi)

    p = sub.add_parser(
        "daymet-fetch",
        help="download a year of Daymet files",
        allow_abbrev=False,
        parents=[common],
    )
    p.add_argument("--dem", required=True)
    p.add_argument("--year", type=int, required=True)
    p.add_argument(
        "--file",
        nargs=2,
        action="append",
        required=True,
        metavar=("VAR", "OUT"),
        help="fetch Daymet variable VAR (prcp, tmax, tmin, vp) to OUT (repeatable)",
    )
    p.add_argument("--elevation", help="also write the Daymet cell elevations here")
    p.set_defaults(func=daymet_fetch)

    p = sub.add_parser(
        "eemt-month", help="EEMT for one month", allow_abbrev=False, parents=[common]
    )
    p.add_argument("--dem", required=True)
    p.add_argument("--solar-dir", required=True)
    p.add_argument("--daymet-dir", required=True)
    p.add_argument("--twi")
    p.add_argument("--year", type=int, required=True)
    p.add_argument("--month", type=_month, required=True)
    p.add_argument(
        "--product",
        nargs=2,
        action="append",
        required=True,
        metavar=("NAME", "OUT"),
        help="write product NAME (EEMT_Trad, EEMT_Topo) to OUT (repeatable)",
    )
    p.set_defaults(func=eemt_month)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Entry point of ``eemt-task``; returns the task's exit status."""
    args = build_parser().parse_args(argv)
    if args.expect_code is not None:
        problem = check_code(args.expect_code)
        if problem is not None:
            print(f"eemt-task {args.task}: {problem}", file=sys.stderr)
            return EXIT_CODE_MISMATCH
    return int(args.func(args))


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
