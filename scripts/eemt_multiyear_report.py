#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Multi-year EEMT summary report: annual statistics, ENSO groups, trend.

Reads the per-year CSV of each year under ``--input-dir`` (the drivers' canonical
``<year>/monthly_stats_<year>.csv``, ``monthly_stats_<year>.csv`` or
``yearly_stats/stats_<year>.csv`` with their ``eemt_provenance_<year>.json``; or the
legacy ``<year>/monthly_stats.csv``) and writes ``multiyear_summary_report.txt`` and
``multiyear_annual_stats.csv`` to ``--output-dir``. The computation lives in
:mod:`eemt_workflow.report`; see its docstring for the schemas and conventions.

Example::

    python3 scripts/eemt_multiyear_report.py --input-dir runs/gordon_gulch \\
        --output-dir runs/gordon_gulch --start-year 1980 --end-year 2024 \\
        --site "Gordon Gulch"

Exit status: 0 when the report was written, 1 when fewer than ``--min-years`` years
are complete (nothing is written), 2 for a usage error, 3 when the years come from
different schemas or run configurations and ``--allow-mixed`` is not given (nothing is
written).
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

try:
    from eemt_workflow import report
except ImportError:  # running from a source checkout without installing the package
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
    from eemt_workflow import report

REPORT_NAME = "multiyear_summary_report.txt"
CSV_NAME = "multiyear_annual_stats.csv"


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--input-dir", type=Path, required=True, help="per-year CSV tree")
    p.add_argument("--output-dir", type=Path, required=True, help="where to write")
    p.add_argument("--start-year", type=int, default=1980)
    p.add_argument("--end-year", type=int, default=2024)
    p.add_argument(
        "--product",
        choices=sorted(report.PRODUCTS),
        default="trad",
        help="EEMT product to summarise (default trad)",
    )
    p.add_argument("--site", default=None, help="site name for the title (optional)")
    p.add_argument(
        "--enso",
        choices=("legacy", "oni", "none"),
        default="legacy",
        help="ENSO classification: legacy year lists (default), DJF ONI rule, or none",
    )
    p.add_argument(
        "--oni-table",
        type=Path,
        default=None,
        help="NOAA oni.ascii.txt or CSV year,oni_djf (implies --enso oni)",
    )
    p.add_argument("--min-years", type=int, default=5, help="minimum complete years")
    p.add_argument(
        "--allow-mixed",
        action="store_true",
        help="combine years of different schemas or run configurations (the report "
        "lists each group and carries a warning)",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    enso = "oni" if args.oni_table is not None else args.enso
    try:
        oni = report.read_oni_table(args.oni_table) if args.oni_table else None
        r = report.multiyear_report(
            args.input_dir,
            start_year=args.start_year,
            end_year=args.end_year,
            product=args.product,
            site=args.site,
            enso=enso,
            oni=oni,
            allow_mixed=args.allow_mixed,
        )
    except report.MixedProvenance as e:
        print(f"error: {e}", file=sys.stderr)
        return 3
    except (KeyError, ValueError, OSError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    n = len(r.annual)
    print(f"Complete years: {n}")
    if r.loaded.missing:
        print(f"Missing: {', '.join(map(str, r.loaded.missing))}")
    for y, why in sorted(r.loaded.incomplete.items()):
        print(f"Incomplete: {y}: {why}")
    if n < args.min_years:
        print(
            f"error: {n} complete years, at least {args.min_years} needed; "
            "nothing written",
            file=sys.stderr,
        )
        return 1
    text = report.render_report(r)
    table = report.render_annual_csv(r)
    report.write_text_atomic(args.output_dir / REPORT_NAME, text)
    report.write_text_atomic(args.output_dir / CSV_NAME, table)
    print(f"Report: {args.output_dir / REPORT_NAME}")
    print(f"CSV: {args.output_dir / CSV_NAME}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
