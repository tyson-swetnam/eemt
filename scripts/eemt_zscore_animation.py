#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Animated map of monthly EEMT z-scores (one frame per year and month).

Reads ``<input-dir>/<year>/eemt/EEMT_<Trad|Topo>_<mon>_<year>.tif`` and writes
``eemt_<product>_zscore_<start>_<end>.gif`` (and ``.mp4`` with ``--mp4``) to
``--output-dir``. The computation lives in :mod:`eemt_workflow.report_animation`.

Needs NumPy, GDAL (``osgeo``), Matplotlib and Pillow: all in the notebook
environment (``notebooks/conda-lock.yml``), not in the workflow image. ``--mp4``
also needs an ``ffmpeg`` executable.

Example::

    python3 scripts/eemt_zscore_animation.py --input-dir runs/gordon_gulch \\
        --output-dir runs/gordon_gulch --start-year 1980 --end-year 2024

Exit status: 0 when every requested file was written, 1 on any failure (no output
is reported as written unless it was), 2 for a usage error.
"""

from __future__ import annotations

import argparse
import sys
import tempfile
from pathlib import Path

try:
    from eemt_workflow import report, report_animation
except ImportError:  # running from a source checkout without installing the package
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
    from eemt_workflow import report, report_animation


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--input-dir", type=Path, required=True)
    p.add_argument("--output-dir", type=Path, required=True)
    p.add_argument("--start-year", type=int, default=1980)
    p.add_argument("--end-year", type=int, default=2024)
    p.add_argument("--product", choices=sorted(report.PRODUCTS), default="trad")
    p.add_argument("--site", default=None, help="site name for the frame titles")
    p.add_argument("--enso", choices=("legacy", "oni", "none"), default="legacy")
    p.add_argument("--fps", type=float, default=3.0)
    p.add_argument("--width-px", type=int, default=1920)
    p.add_argument("--height-px", type=int, default=1080)
    p.add_argument("--mp4", action="store_true", help="also write an MP4 (ffmpeg)")
    p.add_argument("--ffmpeg", default="ffmpeg", help="ffmpeg executable")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.end_year < args.start_year:
        print("error: --end-year is before --start-year", file=sys.stderr)
        return 2
    years = list(range(args.start_year, args.end_year + 1))
    try:
        stack = report_animation.load_stack(args.input_dir, years, args.product)
    except (FileNotFoundError, ValueError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    n_present = int(stack.present.sum())
    n_years = int(stack.present.any(axis=1).sum())
    print(
        f"Loaded {n_present} of {stack.present.size} monthly rasters "
        f"({n_years} of {len(years)} years have at least one)"
    )
    for yi, y in enumerate(years):
        absent = [report.MONTHS[m] for m in range(12) if not stack.present[yi, m]]
        if absent and len(absent) < 12:
            print(f"  {y}: missing {', '.join(absent)}")
        elif absent:
            print(f"  {y}: no rasters")
    an = report_animation.anomalies(stack)
    if args.enso == "legacy":
        phases = report.classify_enso_legacy(years)
    elif args.enso == "oni":
        try:
            phases = report.classify_enso_oni(years, report.ONI_DJF_NOAA_CPC)
        except KeyError as e:
            print(f"error: {e}", file=sys.stderr)
            return 2
    else:
        phases = {}
    stem = f"eemt_{args.product}_zscore_{args.start_year}_{args.end_year}"
    written: list[Path] = []
    try:
        with tempfile.TemporaryDirectory(prefix="eemt_frames_") as td:
            frames = report_animation.render_frames(
                stack,
                an,
                Path(td),
                product=args.product,
                site=args.site,
                phases=phases,
                width_px=args.width_px,
                height_px=args.height_px,
            )
            gif = args.output_dir / f"{stem}.gif"
            written.append(report_animation.write_gif(frames, gif, args.fps))
            if args.mp4:
                mp4 = args.output_dir / f"{stem}.mp4"
                written.append(
                    report_animation.write_mp4(Path(td), mp4, args.fps, args.ffmpeg)
                )
    except (OSError, RuntimeError, ValueError) as e:
        print(f"error: {e}", file=sys.stderr)
        for p in written:
            print(f"written before the failure: {p}", file=sys.stderr)
        return 1
    for p in written:
        print(f"Written: {p} ({p.stat().st_size / 2**20:.1f} MiB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
