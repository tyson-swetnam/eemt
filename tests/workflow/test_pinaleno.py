# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""pinaleno/scripts/pinaleno_dispatcher.sh with its test hooks: a stub year CLI
(EEMT_PYTHON), fake /proc/loadavg and /proc/meminfo, EEMT_NPROC, TICK=0, MAX_TICKS."""

from __future__ import annotations

import os
import stat
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
DISPATCHER = REPO / "pinaleno" / "scripts" / "pinaleno_dispatcher.sh"

STUB = r"""#!/usr/bin/env bash
set -euo pipefail
cli=$1; shift
year="" out=""
while [ $# -gt 0 ]; do
    case $1 in --year) year=$2 ;; --output-dir) out=$2 ;; esac
    shift
done
echo "start $year" >> "$STUB_LOG"
sleep 0.3
mkdir -p "$out"
printf 'month\n' > "$out/monthly_stats_${year}.csv"
for f in ${FAIL_YEARS:-}; do [ "$f" = "$year" ] && exit 1; done
exit 0
"""


def _setup(
    tmp: Path,
    *,
    load: str = "1.00 1.00 1.00 1/100 1",
    mem_kb: str = "99999999",
    **extra: str,
) -> dict[str, str]:
    stub = tmp / "python3"
    stub.write_text(STUB)
    stub.chmod(stub.stat().st_mode | stat.S_IEXEC)
    (tmp / "loadavg").write_text(load + "\n")
    (tmp / "meminfo").write_text(f"MemTotal: 1 kB\nMemAvailable: {mem_kb} kB\n")
    (tmp / "dem.tif").write_bytes(b"x")
    (tmp / "twi.tif").write_bytes(b"x")
    env = {
        "PATH": os.environ["PATH"],
        "HOME": str(tmp),
        "EEMT_DEM": str(tmp / "dem.tif"),
        "EEMT_SOLAR_DIR": str(tmp / "solar"),
        "EEMT_DAYMET_DIR": str(tmp / "daymet"),
        "EEMT_OUTPUT_DIR": str(tmp / "out"),
        "EEMT_TWI": str(tmp / "twi.tif"),
        "EEMT_PYTHON": str(stub),
        "PROC_LOADAVG": str(tmp / "loadavg"),
        "PROC_MEMINFO": str(tmp / "meminfo"),
        "EEMT_NPROC": "16",
        "STUB_LOG": str(tmp / "stub.log"),
        "MAX_TICKS": "200",
    }
    env.update(extra)
    return env


def _run(env: dict[str, str], *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["bash", str(DISPATCHER), *args],
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )


def _starts(tmp: Path) -> list[str]:
    log = tmp / "stub.log"
    return log.read_text().split()[1::2] if log.exists() else []


def test_failed_year_is_not_relaunched_and_does_not_block(tmp_path: Path) -> None:
    """F-C-238: a failing year runs once, later years still run, the exit status is 1
    and the per-year log is appended (not overwritten)."""
    env = _setup(tmp_path, FAIL_YEARS="2002")
    r = _run(env, "2001", "2004", "2", "1", "1", "0")
    assert r.returncode == 1, r.stderr
    starts = _starts(tmp_path)
    assert sorted(starts) == ["2001", "2002", "2003", "2004"]
    state = tmp_path / "out" / "dispatcher"
    assert (state / "2002.rc").read_text().strip() == "1"
    assert (state / "2004.rc").read_text().strip() == "0"
    assert (tmp_path / "out" / "yearly_stats" / "stats_2003.csv").exists()
    assert "failed or pending years: 2002:1" in r.stderr
    log = tmp_path / "out" / "logs" / "eemt_2002.log"
    log.write_text("earlier run\n")
    _run(env, "2002", "2002", "1", "1", "1", "0")
    assert log.read_text().startswith("earlier run")


def test_own_workers_counted_by_pid(tmp_path: Path) -> None:
    """F-C-239: the limit counts this dispatcher's workers (PIDs it started); with
    MAX_OWN = 1 no two years overlap, whatever other processes run on the host."""
    env = _setup(tmp_path)
    r = _run(env, "2010", "2012", "1", "1", "1", "0")
    assert r.returncode == 0, r.stderr
    assert "all years complete" in r.stderr
    launched = [ln for ln in r.stderr.splitlines() if "launched year=" in ln]
    finished = [ln for ln in r.stderr.splitlines() if "finished year=" in ln]
    assert len(launched) == 3 and len(finished) == 3
    order = [
        ln.split()[3]
        for ln in r.stderr.splitlines()
        if "launched year=" in ln or "finished year=" in ln
    ]
    assert order == [
        "year=2010",
        "year=2010",
        "year=2011",
        "year=2011",
        "year=2012",
        "year=2012",
    ]
    assert "pgrep" not in DISPATCHER.read_text()


def test_gates_fail_closed(tmp_path: Path) -> None:
    """F-C-240: an unreadable load or memory figure holds the launch (fails closed)."""
    env = _setup(tmp_path, load="garbage", MAX_TICKS="3")
    r = _run(env, "2001", "2001", "1", "1", "1", "0")
    assert r.returncode == 1
    assert _starts(tmp_path) == []
    assert "unreadable-load" in r.stderr
    env = _setup(tmp_path, mem_kb="", MAX_TICKS="3")
    assert _run(env, "2001", "2001", "1", "1", "1", "0").returncode == 1
    assert _starts(tmp_path) == []


def test_resource_gates_hold(tmp_path: Path) -> None:
    env = _setup(tmp_path, load="15.5 1 1 1/1 1", MAX_TICKS="3")
    r = _run(env, "2001", "2001", "1", "4", "1", "0")
    assert r.returncode == 1 and "reason=cores" in r.stderr
    env = _setup(tmp_path, mem_kb="1048576", MAX_TICKS="3")  # 1 GB
    r = _run(env, "2001", "2001", "1", "1", "40", "0")
    assert r.returncode == 1 and "ram" in r.stderr


def test_arguments_and_roots(tmp_path: Path) -> None:
    env = _setup(tmp_path)
    r = _run(env, "2001", "2001", "x")
    assert r.returncode == 2 and "MAX_OWN" in r.stderr
    r = _run({"PATH": os.environ["PATH"]})
    assert r.returncode == 2 and "PINALENO_ROOT" in r.stderr
    text = DISPATCHER.read_text()
    assert "/home/" not in text and "/opt/tswetnam" not in text
    assert "--keep-cache" not in text and "--skip-existing" in text
