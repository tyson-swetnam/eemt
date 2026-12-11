# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Work Queue loopback: a real pipeline slice through a Makeflow manager and a
separate ``work_queue_worker`` process, inside the workflow image.

The manager is ``eemt-workflow solar --batch-type wq`` with a password file made by
``eemt-workflow wq-password init`` (mode 0600). The slice is prep + days 1..31 +
the January sums (test-only ``--test-days``). The worker runs in its own scratch
directory, so a rule that reads a file it did not declare fails there. The negative
test gives the worker a different password: no task may run and the manager is
stopped by SIGTERM, ending with a non-zero status.
"""

from __future__ import annotations

import signal
import stat
import subprocess
import time
from pathlib import Path

import numpy as np
import pytest

pytestmark = [pytest.mark.container, pytest.mark.grass, pytest.mark.slow]

DAYS = ",".join(str(d) for d in range(1, 32))


def wait_for(path: Path, timeout: float, proc: subprocess.Popen) -> str:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if path.exists() and path.read_text().strip():
            return path.read_text().strip()
        if proc.poll() is not None:
            raise AssertionError(f"manager exited early with {proc.returncode}")
        time.sleep(0.2)
    raise AssertionError(f"{path} did not appear within {timeout} s")


def password(path: Path) -> Path:
    res = subprocess.run(
        ["eemt-workflow", "wq-password", "init", str(path)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert stat.S_IMODE(path.stat().st_mode) == 0o600
    assert path.read_text().strip() not in res.stdout + res.stderr
    return path


def manager(dem: Path, out: Path, pw: Path, log: Path) -> subprocess.Popen:
    return subprocess.Popen(
        ["eemt-workflow", "solar", "--dem", str(dem), "--output", str(out)]
        + ["--batch-type", "wq", "--password-file", str(pw)]
        + ["--project-name", "eemt-loopback", "--test-days", DAYS],
        stdout=log.open("w"),
        stderr=subprocess.STDOUT,
    )


def worker(port: str, pw: Path, workdir: Path, log: Path) -> subprocess.Popen:
    workdir.mkdir()
    return subprocess.Popen(
        ["work_queue_worker", f"--password={pw}", f"--workdir={workdir}"]
        + ["--single-shot", "--timeout=120", "--cores=4", "127.0.0.1", port],
        stdout=log.open("w"),
        stderr=subprocess.STDOUT,
    )


def test_real_slice_through_a_loopback_worker(
    installed, dem: Path, tmp_path: Path
) -> None:
    pw = password(tmp_path / "secret" / "wq-password")
    out = tmp_path / "manager"
    mgr = manager(dem, out, pw, tmp_path / "manager.log")
    try:
        port = wait_for(out / "_workflow" / "wq.port", 60, mgr)
        wrk = worker(port, pw, tmp_path / "worker", tmp_path / "worker.log")
        rc = mgr.wait(timeout=1500)
        wrk.wait(timeout=180)
    finally:
        for p in [mgr, *([wrk] if "wrk" in locals() else [])]:
            if p.poll() is None:
                p.kill()
    logs = (tmp_path / "manager.log").read_text()[-3000:]
    assert rc == 0, logs
    daily = sorted((out / "global" / "daily").iterdir())
    assert len(daily) == 31 * 4  # total, hours, beam, diffuse
    assert len(list((out / "flat" / "daily").iterdir())) == 31
    jan = out / "global" / "monthly" / "total_sun_jan_sum.tif"
    assert jan.is_file()
    assert (out / "flat" / "monthly" / "flat_total_sun_jan_sum.tif").is_file()
    for kind in ("beam", "diff"):
        assert (out / "global" / "monthly" / f"{kind}_sun_jan_sum.tif").is_file()
    # The sum the worker computed equals the sum of the 31 files it fetched back.
    from osgeo import gdal

    gdal.UseExceptions()
    total = gdal.Open(str(jan)).ReadAsArray().astype("float64")
    days = [
        gdal.Open(str(out / "global" / "daily" / f"total_sun_day_{d}.tif"))
        .ReadAsArray()
        .astype("float64")
        for d in range(1, 32)
    ]
    np.testing.assert_allclose(total, np.sum(days, axis=0), rtol=1e-5, equal_nan=True)
    # Tasks ran in the worker's sandbox, not in the manager's directory.
    assert not list(out.glob("**/.*.part-*"))
    assert "wq.port" in {p.name for p in (out / "_workflow").iterdir()}


def test_wrong_password_runs_nothing(installed, dem: Path, tmp_path: Path) -> None:
    pw = password(tmp_path / "a" / "pw")
    wrong = password(tmp_path / "b" / "pw")
    out = tmp_path / "manager"
    mgr = manager(dem, out, pw, tmp_path / "manager.log")
    wrk = None
    try:
        port = wait_for(out / "_workflow" / "wq.port", 60, mgr)
        wrk = worker(port, wrong, tmp_path / "worker", tmp_path / "worker.log")
        time.sleep(30)
        assert mgr.poll() is None  # still waiting for an authenticated worker
        assert not list((out / "global" / "daily").iterdir())
        assert not (out / "_workflow" / "slope_dec.tif").exists()
        mgr.send_signal(signal.SIGTERM)
        rc = mgr.wait(timeout=120)
    finally:
        for p in (mgr, wrk):
            if p is not None and p.poll() is None:
                p.kill()
    assert rc != 0
    assert not list((out / "global" / "daily").iterdir())
