#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Check Daymet access and Daymet files for the EEMT workflow (a diagnostic, not a
pytest module: it defines no ``test_*`` functions).

Checks, each reported PASS or FAIL:

* ``single-pixel`` (unless ``--offline``): fetch one year of the Daymet cell under
  ``--lat``/``--lon`` from the public single-pixel service with
  ``eemt_workflow.daymet.fetch``; the response must be that cell, 365 days, and every
  variable within a physical range.
* ``earthdata`` (only with ``--earthdata``): fetch the same cell through the NASA
  Earthdata OPeNDAP backend (``EARTHDATA_TOKEN``, or the netrc entry the ``requests``
  library finds; this script never opens or prints a netrc file).
* ``files`` (with ``--daymet-dir``): every ``{var}_{year}.nc`` and ``elevation.nc``
  there reads as a complete Daymet file on contiguous grid cells.

The exit status is 1 when any check failed or when nothing was checked, else 0.

    python3 scripts/test_daymet_access.py --lat 40.018 --lon -105.48 --year 2020
    python3 scripts/test_daymet_access.py --offline --daymet-dir tests/fixtures/daymet
"""

from __future__ import annotations

import argparse
import tempfile
from collections.abc import Sequence
from pathlib import Path

import numpy as np

from eemt_workflow import daymet as D

#: Plausible ranges of the daily values (sanity, not science).
RANGES = {
    "tmin": (-70.0, 50.0),
    "tmax": (-60.0, 60.0),
    "prcp": (0.0, 1000.0),
    "vp": (0.0, 10000.0),
}


def _cell_box(lat: float, lon: float) -> tuple[float, float, float, float]:
    x, y = D.lcc_forward(lon, lat)
    c, r = D.grid_index(x, y)
    cx, cy = D.X0_M + D.STEP_M * int(c), D.Y0_M - D.STEP_M * int(r)
    return (cx - 100.0, cy - 100.0, cx + 100.0, cy + 100.0)


def _check_values(path: Path) -> list[str]:
    d = D.read(path)
    lo, hi = RANGES[d.var]
    v = d.values
    bad = []
    if np.isnan(v).any():
        bad.append(f"{path.name}: {int(np.isnan(v).sum())} missing values")
    if np.nanmin(v) < lo or np.nanmax(v) > hi:
        bad.append(f"{path.name}: values outside [{lo}, {hi}]")
    return bad


def check_backend(backend: str, lat: float, lon: float, year: int) -> list[str]:
    """Problems found fetching one cell-year with ``backend`` (empty: PASS)."""
    problems: list[str] = []
    with tempfile.TemporaryDirectory(prefix="daymet-check-") as td:
        for var in D.VARIABLES:
            try:
                out = D.fetch(
                    var,
                    year,
                    _cell_box(lat, lon),
                    Path(td) / f"{var}.nc",
                    backend=backend,
                    buffer_cells=0,
                )
                problems += _check_values(out)
            except Exception as exc:  # noqa: BLE001 - every failure is reported
                problems.append(f"{var}: {exc}")
    return problems


def check_files(daymet_dir: Path) -> tuple[int, list[str]]:
    """``(files checked, problems)`` for the Daymet files in ``daymet_dir``."""
    files = sorted(daymet_dir.glob("*_[0-9][0-9][0-9][0-9].nc"))
    problems: list[str] = []
    for f in files:
        try:
            problems += _check_values(f)
        except Exception as exc:  # noqa: BLE001
            problems.append(f"{f.name}: {exc}")
    if (daymet_dir / "elevation.nc").exists():
        try:
            D.read_elevation(daymet_dir)
        except Exception as exc:  # noqa: BLE001
            problems.append(f"elevation.nc: {exc}")
    return len(files), problems


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="test_daymet_access.py",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--lat", type=float, default=40.018)
    ap.add_argument("--lon", type=float, default=-105.48)
    ap.add_argument("--year", type=int, default=2020)
    ap.add_argument(
        "--offline", action="store_true", help="skip the single-pixel check"
    )
    ap.add_argument(
        "--earthdata",
        action="store_true",
        help="also check the Earthdata OPeNDAP backend",
    )
    ap.add_argument("--daymet-dir", type=Path, default=None)
    args = ap.parse_args(argv)

    results: list[tuple[str, list[str]]] = []
    if not args.offline:
        results.append(
            (
                "single-pixel",
                check_backend("single-pixel", args.lat, args.lon, args.year),
            )
        )
    if args.earthdata:
        results.append(
            ("earthdata", check_backend("earthdata", args.lat, args.lon, args.year))
        )
    if args.daymet_dir is not None:
        n, problems = check_files(args.daymet_dir)
        if n == 0:
            problems = [f"no {{var}}_{{year}}.nc files in {args.daymet_dir}"] + problems
        results.append((f"files ({n})", problems))
    if not results:
        print("FAIL nothing checked (use --daymet-dir, or drop --offline)")
        return 1
    for name, problems in results:
        print(f"{'PASS' if not problems else 'FAIL'} {name}")
        for p in problems:
            print(f"     {p}")
    return 1 if any(p for _, p in results) else 0


if __name__ == "__main__":
    raise SystemExit(main())
