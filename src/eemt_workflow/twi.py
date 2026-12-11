# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: topographic wetness index, SDR-016 A (option A2).

``lambda = ln(a / max(tan(beta), 0.001))`` with

* ``a`` the specific catchment area in metres, ``a = n c_x c_y / w`` with ``w = c_x``
  (the pseudo-specific form; ``eemt_core`` ``specific_catchment_area``), where ``n`` is
  the GRASS ``r.watershed`` multiple-flow-direction accumulation in cells (``-a``:
  positive values also where flow may enter from outside the DEM);
* ``beta`` the local slope angle with a true tangent, from the Horn gradient of the DEM
  with its real cell sizes (``eemt_core.terrain``; the outer ring of cells, which has
  no 3 x 3 window, is NaN);
* the flat-cell rule of SDR-016 A: the 0.001 gradient floor (``twi_floored``).

The routing runs in GRASS through ``grass --tmp-project <dem> --exec`` (CONTRACT-W2);
everything after the accumulation is ``eemt_core``. Replaces the numpy D8 count of
scripts/eemt_smoke_test.py (total area, 10 m hard-coded, no pit handling; F-C-154,
F-C-155) and pinaleno/scripts/precompute_twi.sh (degree ``tan`` of a radian slope,
total area; F-C-227, F-C-235).

Command line: ``python -m eemt_workflow.twi --dem DEM.tif --out twi.tif``.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from numpy.typing import NDArray

from eemt_core.equations import specific_catchment_area, twi_floored
from eemt_core.terrain import horn_gradient, slope_from_gradient
from eemt_workflow import raster

__all__ = [
    "accumulation",
    "compute_twi",
    "ensure_twi",
    "main",
    "twi_from_accumulation",
]

#: Method label recorded in the sidecar of a computed TWI.
METHOD = "SDR-016 A: r.watershed -a MFD, specific catchment area, true slope tangent"

_SCRIPT = """\
r.in.gdal input="$EEMT_DEM" output=dem --quiet
g.region raster=dem
r.watershed -a elevation=dem accumulation=acc memory=1000 --quiet
r.out.gdal input=acc output="$EEMT_ACC" format=GTiff type=Float64 \
    createopt=COMPRESS=LZW --quiet
"""


def accumulation(dem: Path, workdir: Path) -> NDArray[np.float64]:
    """MFD flow accumulation [cells] of ``dem`` from GRASS ``r.watershed -a``."""
    grass = shutil.which("grass")
    if grass is None:
        raise RuntimeError(
            "GRASS GIS ('grass') is not on PATH; run in the workflow image"
        )
    acc = workdir / "accumulation.tif"
    env = dict(os.environ, EEMT_DEM=str(Path(dem).resolve()), EEMT_ACC=str(acc))
    cmd = [
        grass,
        "--tmp-project",
        str(Path(dem).resolve()),
        "--exec",
        "bash",
        "-euo",
        "pipefail",
        "-c",
        _SCRIPT,
    ]
    res = subprocess.run(cmd, env=env, cwd=workdir, capture_output=True, text=True)
    if res.returncode != 0 or not acc.exists():
        raise RuntimeError(
            f"r.watershed failed (exit {res.returncode}): {res.stderr.strip()[-2000:]}"
        )
    values, _ = raster.read(acc)
    return values


def twi_from_accumulation(
    acc_cells: NDArray[np.float64], dem: NDArray[np.float64], grid: raster.Grid
) -> NDArray[np.float64]:
    """TWI from an accumulation in cells and the DEM on ``grid`` (all ``eemt_core``).

    Raises:
        raster.CrsError: ``grid`` is not in a projected CRS in metres (the gradient
            and the catchment area take its cell size as metres).
    """
    raster.require_metre_crs(grid, "the DEM grid")
    p, q = horn_gradient(dem, grid.dx, grid.dy)
    beta = slope_from_gradient(p, q).beta_rad
    a = specific_catchment_area(acc_cells, grid.dx, grid.dy, grid.dx)
    return np.asarray(twi_floored(a, beta), dtype=np.float64)


def compute_twi(dem: Path, out: Path, *, workdir: Path | None = None) -> Path:
    """Write the SDR-016 A wetness index of ``dem`` to ``out`` (GeoTIFF, NaN as -9999).

    ``workdir`` holds the GRASS output (a temporary directory by default). A DEM not
    in a projected CRS in metres is refused (:class:`eemt_workflow.raster.CrsError`)
    before GRASS runs."""
    z, grid = raster.read(dem)
    raster.require_metre_crs(grid, f"DEM {dem}")
    if workdir is None:
        with tempfile.TemporaryDirectory(prefix="eemt-twi-") as td:
            acc = accumulation(Path(dem), Path(td))
    else:
        Path(workdir).mkdir(parents=True, exist_ok=True)
        acc = accumulation(Path(dem), Path(workdir))
    if acc.shape != z.shape:
        raise RuntimeError(f"accumulation shape {acc.shape} != DEM {z.shape}")
    return raster.write(out, twi_from_accumulation(acc, z, grid), grid)


def _sha256(path: Path) -> str:
    import hashlib

    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_twi(dem: Path, out: Path) -> Path:
    """``out`` holding the TWI of ``dem``: reused only when its sidecar ``<out>.json``
    names the same DEM (sha256), code version and method; otherwise recomputed. A TWI
    of another DEM or of older code is never reused silently (F-C-175)."""
    import json

    from eemt_workflow import __version__

    out = Path(out)
    side = out.with_name(out.name + ".json")
    want = {
        "dem_sha256": _sha256(Path(dem)),
        "eemt_workflow": __version__,
        "method": METHOD,
    }
    if out.exists() and side.exists():
        try:
            if json.loads(side.read_text()) == want:
                return out
        except ValueError:
            pass
    side.unlink(missing_ok=True)
    compute_twi(Path(dem), out)
    side.write_text(json.dumps(want, indent=1, sort_keys=True) + "\n")
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="python -m eemt_workflow.twi",
        description="Topographic wetness index (SDR-016 A: r.watershed MFD, "
        "specific catchment area, true slope tangent, 0.001 floor).",
    )
    ap.add_argument("--dem", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--workdir", type=Path, default=None)
    ap.add_argument(
        "--reuse",
        action="store_true",
        help="keep --out if its sidecar names the same DEM and code",
    )
    args = ap.parse_args(argv)
    try:
        if args.reuse:
            ensure_twi(args.dem, args.out)
        else:
            compute_twi(args.dem, args.out, workdir=args.workdir)
    except raster.CrsError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    print(f"wrote {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
