#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Remove old job data of the EEMT web app.

One function, :func:`cleanup`, used by this command line and by
``POST /api/cleanup``. Both open the database the app uses (same
:class:`settings.Settings`), so they always see the same jobs.

Policy (active jobs, and jobs whose container is not known to be gone, are
never touched):

- completed jobs older than ``success_retention_days``: their results
  directory and ZIP are removed; the job row (its configuration) is kept;
- failed and cancelled jobs older than ``failed_retention_hours``: results,
  ZIP and the job row are removed;
- an upload is removed once no job still needs it (an active job, or a job
  whose own data is not yet due) and it is older than
  ``failed_retention_hours``; abandoned uploads go the same way;
- a results directory or ZIP named by a job id with no job row (left by a
  crash or an earlier version) is removed once it is older than
  ``failed_retention_hours``; a temporary ZIP (``.<id>.zip.*.tmp``) once it is
  older than a day (a younger one may be a build in progress).

Paths are built only from validated 32-hex ids under the data directory; a
row with any other id is reported, never used as a path. Files go first and
the row last, so a failed deletion leaves the job listed for the next run.

Usage::

    python cleanup_jobs.py --data-dir DIR [--db-path PATH] [--apply]
        [--success-retention-days 7] [--failed-retention-hours 12]

Without ``--apply`` it only reports what it would remove. Defaults for the
retention periods come from ``EEMT_SUCCESS_RETENTION_DAYS`` and
``EEMT_FAILED_RETENTION_HOURS``; options given on the command line win. Exit
status: 0 done, 1 some items could not be removed, 2 usage error. It writes
nothing but the deletions (report on stdout, messages on stderr), and, on a
database of an earlier version, the schema change the app makes at start-up.
"""

from __future__ import annotations

import argparse
import json
import logging
import os
import re
import shutil
import sys
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from datetime import UTC, datetime, timedelta
from pathlib import Path

from settings import Settings
from store import ACTIVE, JobStatus, JobStore, is_id, parse_time

logger = logging.getLogger("eemt.cleanup")

DEFAULT_SUCCESS_DAYS = 7
DEFAULT_FAILED_HOURS = 12
# Entries of results/ that belong to a job: its directory and its ZIP.
_RESULT_ENTRY = re.compile(r"^([0-9a-f]{32})(\.zip)?$")
# A ZIP being written (app._dir_zip): kept for this long.
_ZIP_TMP = re.compile(r"^\.[0-9a-f]{32}\.zip\..+\.tmp$")
ZIP_TMP_GRACE = timedelta(days=1)


@dataclass
class CleanupReport:
    dry_run: bool
    success_retention_days: float
    failed_retention_hours: float
    results_removed: list[str] = field(default_factory=list)
    jobs_deleted: list[str] = field(default_factory=list)
    uploads_deleted: list[str] = field(default_factory=list)
    orphans_removed: list[str] = field(default_factory=list)
    bytes_freed: int = 0
    errors: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


def _size(path: Path) -> int:
    if path.is_symlink() or not path.exists():
        return 0
    if path.is_file():
        return path.stat().st_size
    return sum(
        p.stat().st_size for p in path.rglob("*") if p.is_file() and not p.is_symlink()
    )


def _rmtree(path: Path) -> None:
    """Remove a results directory; a symlink is unlinked, never followed."""
    if path.is_symlink() or path.is_file():
        path.unlink()
    elif path.exists():
        shutil.rmtree(path)


def cleanup(
    settings: Settings,
    *,
    success_retention_days: float = DEFAULT_SUCCESS_DAYS,
    failed_retention_hours: float = DEFAULT_FAILED_HOURS,
    apply: bool = False,
    now: datetime | None = None,
) -> CleanupReport:
    """Apply the retention policy (see the module docstring)."""
    now = now or datetime.now(UTC)
    success_cutoff = now - timedelta(days=success_retention_days)
    failed_cutoff = now - timedelta(hours=failed_retention_hours)
    report = CleanupReport(not apply, success_retention_days, failed_retention_hours)
    store = JobStore(settings.db_path)
    if not settings.db_path.is_file():
        report.errors.append(f"no job database at {settings.db_path}")
        return report
    # A database the current app has not opened yet (an upgrade, with the
    # cleanup run first) gains the container_gone column here, with the rows
    # whose container may still run marked unconfirmed. Idempotent; the same
    # schema change the app makes at start-up, also on a dry run.
    store.init()

    def remove_files(job_id: str) -> bool:
        targets = [
            settings.results_dir / job_id,
            settings.results_dir / f"{job_id}.zip",
        ]
        ok = True
        for target in targets:
            if not (target.exists() or target.is_symlink()):
                continue
            report.bytes_freed += _size(target)
            if apply:
                try:
                    _rmtree(target)
                except OSError as exc:
                    report.errors.append(f"{target}: {exc}")
                    ok = False
        return ok

    still_needed: set[str] = set()
    for job in store.list():
        job_id, status = job["id"], job["status"]
        upload_id = job.get("upload_id")
        done_at = parse_time(job.get("completed_at"))
        if not is_id(job_id):
            report.errors.append(f"job row with an invalid id skipped: {job_id!r}")
            continue
        if status in ACTIVE or done_at is None or not job.get("container_gone", 1):
            # Still running, or its container may be (a cancel whose stop failed,
            # a restart whose leftover container was not yet removed).
            if upload_id:
                still_needed.add(upload_id)
            continue
        if status == JobStatus.COMPLETED:
            if done_at >= success_cutoff:
                if upload_id:
                    still_needed.add(upload_id)
                continue
            if (settings.results_dir / job_id).exists() or (
                settings.results_dir / f"{job_id}.zip"
            ).exists():
                if remove_files(job_id):
                    report.results_removed.append(job_id)
            continue
        # failed or cancelled
        if done_at >= failed_cutoff:
            if upload_id:
                still_needed.add(upload_id)
            continue
        if remove_files(job_id):
            report.results_removed.append(job_id)
            report.jobs_deleted.append(job_id)
            if apply:
                store.delete(job_id)
        elif upload_id:
            still_needed.add(upload_id)

    _remove_orphans(settings, store, report, failed_cutoff, now, apply)

    for up in store.list_uploads():
        upload_id = up["id"]
        if upload_id in still_needed:
            continue
        created = parse_time(up.get("created_at"))
        if created is not None and created >= failed_cutoff:
            continue
        if not is_id(upload_id):
            report.errors.append(
                f"upload row with an invalid id skipped: {upload_id!r}"
            )
            continue
        path = settings.uploads_dir / f"{upload_id}.tif"
        report.bytes_freed += _size(path)
        if apply:
            try:
                path.unlink(missing_ok=True)
            except OSError as exc:
                report.errors.append(f"{path}: {exc}")
                continue
            store.delete_upload(upload_id)
        report.uploads_deleted.append(upload_id)
    return report


def _remove_orphans(
    settings: Settings,
    store: JobStore,
    report: CleanupReport,
    cutoff: datetime,
    now: datetime,
    apply: bool,
) -> None:
    """Results entries of jobs that have no row any more (see the policy)."""
    try:
        entries = sorted(settings.results_dir.iterdir())
    except FileNotFoundError:
        return
    for path in entries:
        m = _RESULT_ENTRY.match(path.name)
        if m:
            if store.get(m.group(1)) is not None:
                continue
            due = cutoff
        elif _ZIP_TMP.match(path.name):
            due = now - ZIP_TMP_GRACE
        else:
            continue  # not ours
        try:
            mtime = datetime.fromtimestamp(path.lstat().st_mtime, UTC)
        except FileNotFoundError:
            continue
        if mtime >= due:
            continue
        report.bytes_freed += _size(path)
        if apply:
            try:
                _rmtree(path)
            except OSError as exc:
                report.errors.append(f"{path}: {exc}")
                continue
        report.orphans_removed.append(path.name)


def _env_number(name: str, default: float) -> float:
    value = os.environ.get(name)
    if value is None or value == "":
        return default
    try:
        return float(value)
    except ValueError:
        raise SystemExit(
            f"cleanup_jobs: {name} must be a number, got {value!r}"
        ) from None


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="cleanup_jobs.py",
        description="Remove old EEMT web job data (dry run unless --apply).",
    )
    p.add_argument(
        "--data-dir",
        type=Path,
        required=True,
        help="the web app's data directory (EEMT_DATA_DIR); required",
    )
    p.add_argument(
        "--db-path", type=Path, help="job database (default: DATA_DIR/jobs.db)"
    )
    p.add_argument(
        "--success-retention-days",
        type=float,
        help=f"keep completed job results this long (default {DEFAULT_SUCCESS_DAYS}, "
        "or EEMT_SUCCESS_RETENTION_DAYS)",
    )
    p.add_argument(
        "--failed-retention-hours",
        type=float,
        help=f"keep failed/cancelled jobs this long (default {DEFAULT_FAILED_HOURS}, "
        "or EEMT_FAILED_RETENTION_HOURS)",
    )
    p.add_argument("--apply", action="store_true", help="delete (default: report only)")
    p.add_argument("-v", "--verbose", action="store_true")
    return p


def main(argv: Sequence[str] | None = None, *, now: datetime | None = None) -> int:
    args = build_parser().parse_args(argv)
    logging.basicConfig(
        level=logging.DEBUG if args.verbose else logging.INFO,
        format="%(levelname)s %(name)s: %(message)s",
        stream=sys.stderr,
    )
    settings = Settings.for_data_dir(args.data_dir, db_path=args.db_path)
    days = args.success_retention_days
    if days is None:
        days = _env_number("EEMT_SUCCESS_RETENTION_DAYS", DEFAULT_SUCCESS_DAYS)
    hours = args.failed_retention_hours
    if hours is None:
        hours = _env_number("EEMT_FAILED_RETENTION_HOURS", DEFAULT_FAILED_HOURS)
    report = cleanup(
        settings,
        success_retention_days=days,
        failed_retention_hours=hours,
        apply=args.apply,
        now=now,
    )
    json.dump(report.to_dict(), sys.stdout, indent=2)
    sys.stdout.write("\n")
    if not args.apply:
        logger.info("dry run: nothing was removed (use --apply)")
    for err in report.errors:
        logger.error("%s", err)
    return 1 if report.errors else 0


if __name__ == "__main__":
    sys.exit(main())
