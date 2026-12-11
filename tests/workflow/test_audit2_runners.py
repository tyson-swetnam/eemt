# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""F-C-573: the multi-year runners can pass --zref-source, and the Daymet download
says up front when it cannot write elevation.nc.

The SEAZ, 16 km and Pinaleno windows exceed the 121 cells of the single-pixel service,
so their Earthdata downloads carry no elevation.nc and the year CLI's default
--zref-source daymet (SDR-046 A) cannot run. Which source to use for them is an owner
decision (F-C-545); these tests check only that the existing options can be passed
and are named. Stub year CLIs, no GDAL, no network.
"""

from __future__ import annotations

import os
import stat
import subprocess
from pathlib import Path

import pytest

from eemt_workflow import daymet as D

REPO = Path(__file__).resolve().parents[2]
RUN_ALL = REPO / "scripts" / "run_all_years.sh"
DISPATCHER = REPO / "pinaleno" / "scripts" / "pinaleno_dispatcher.sh"
README = REPO / "pinaleno" / "notes" / "README.md"

STUB = r"""#!/usr/bin/env bash
set -euo pipefail
if [ "$1" = -m ]; then exit 0; fi
cli=$1; shift
echo "$*" >> "$STUB_LOG"
year="" out=""
while [ $# -gt 0 ]; do
    case $1 in --year) year=$2 ;; --output-dir) out=$2 ;; esac
    shift
done
mkdir -p "$out"
printf 'month\n' > "$out/monthly_stats_${year}.csv"
echo "$year: EEMT_Trad mean=1.000, EEMT_Topo mean=2.000 MJ m-2 yr-1"
"""


def _env(tmp: Path, **extra: str) -> dict[str, str]:
    stub = tmp / "python3"
    stub.write_text(STUB)
    stub.chmod(stub.stat().st_mode | stat.S_IEXEC)
    (tmp / "dem.tif").write_bytes(b"x")
    (tmp / "twi.tif").write_bytes(b"x")
    (tmp / "loadavg").write_text("1.00 1.00 1.00 1/100 1\n")
    (tmp / "meminfo").write_text("MemTotal: 1 kB\nMemAvailable: 99999999 kB\n")
    env = {
        "PATH": os.environ["PATH"],
        "HOME": str(tmp),
        "EEMT_DEM": str(tmp / "dem.tif"),
        "EEMT_SOLAR_DIR": str(tmp / "solar"),
        "EEMT_DAYMET_DIR": str(tmp / "daymet"),
        "EEMT_OUTPUT_DIR": str(tmp / "out"),
        "EEMT_TWI": str(tmp / "twi.tif"),
        "EEMT_PYTHON": str(stub),
        "STUB_LOG": str(tmp / "stub.log"),
        "PROC_LOADAVG": str(tmp / "loadavg"),
        "PROC_MEMINFO": str(tmp / "meminfo"),
        "EEMT_NPROC": "16",
        "MAX_TICKS": "200",
        "START_YEAR": "2001",
        "END_YEAR": "2002",
    }
    env.update(extra)
    return env


def _run(script: Path, env: dict[str, str], *args: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["bash", str(script), *args],
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )


def _calls(tmp: Path) -> list[str]:
    return (tmp / "stub.log").read_text().splitlines()


def test_dispatcher_passes_zref_source_and_extra_args(tmp_path: Path) -> None:
    """Before: the dispatcher built the year command from fixed arguments."""
    env = _env(
        tmp_path,
        EEMT_ZREF_SOURCE="dem-block-mean",
        EEMT_EXTRA_ARGS="--lapse-rate 0.0065",
    )
    r = _run(DISPATCHER, env, "2001", "2002", "2", "1", "1", "0")
    assert r.returncode == 0, r.stderr
    calls = _calls(tmp_path)
    assert len(calls) == 2
    for c in calls:
        assert "--zref-source dem-block-mean --lapse-rate 0.0065" in c


def test_dispatcher_default_passes_no_zref_source(tmp_path: Path) -> None:
    r = _run(DISPATCHER, _env(tmp_path), "2001", "2001", "1", "1", "1", "0")
    assert r.returncode == 0, r.stderr
    assert "--zref-source" not in _calls(tmp_path)[0]


@pytest.mark.parametrize("script", [RUN_ALL, DISPATCHER], ids=lambda p: p.name)
def test_bad_zref_source_is_refused(script: Path, tmp_path: Path) -> None:
    r = _run(script, _env(tmp_path, EEMT_ZREF_SOURCE="station"))
    assert r.returncode == 2
    assert "EEMT_ZREF_SOURCE must be daymet or dem-block-mean" in r.stderr


def test_run_all_years_passes_zref_source(tmp_path: Path) -> None:
    env = _env(tmp_path, EEMT_ZREF_SOURCE="dem-block-mean", EEMT_EXTRA_ARGS="--force")
    r = _run(RUN_ALL, env, "1")
    assert r.returncode == 0, r.stderr
    for c in _calls(tmp_path):
        assert c.endswith("--zref-source dem-block-mean --force")


def test_runner_docs_name_the_option() -> None:
    for path in (RUN_ALL, DISPATCHER):
        text = path.read_text()
        assert "EEMT_ZREF_SOURCE" in text and "dem-block-mean" in text
    readme = README.read_text()
    assert "EEMT_ZREF_SOURCE=dem-block-mean" in readme
    assert "F-C-545" in readme


def test_download_warns_when_no_elevation_will_be_written(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    """A window over 121 cells goes to earthdata, which writes no elevation.nc: said
    before anything is downloaded."""
    seen = {}

    def fake_download(**kw: object) -> list[str]:
        seen.update(kw)
        return []

    monkeypatch.setattr(D, "download", fake_download)
    monkeypatch.setattr(D, "bbox_window", lambda *a, **k: D.Window(100, 119, 200, 219))
    rc = D.download_main(
        [
            "--bbox",
            "-110",
            "32",
            "-109",
            "33",
            "--out-dir",
            str(tmp_path),
            "--year",
            "2020",
        ],
        prog="t",
    )
    assert rc == 0 and seen["backend"] == "auto"
    out = capsys.readouterr().out
    assert "(400 cells)" in out
    assert "WARNING: the earthdata backend writes no elevation.nc" in out
    assert "--zref-source dem-block-mean" in out


def test_download_single_pixel_window_has_no_warning(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture
) -> None:
    monkeypatch.setattr(D, "download", lambda **kw: [])
    monkeypatch.setattr(D, "bbox_window", lambda *a, **k: D.Window(100, 106, 200, 206))
    rc = D.download_main(
        [
            "--bbox",
            "-110",
            "32",
            "-109",
            "33",
            "--out-dir",
            str(tmp_path),
            "--year",
            "2020",
        ],
        prog="t",
    )
    assert rc == 0
    assert "WARNING" not in capsys.readouterr().out
