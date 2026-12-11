# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Shell runners: scripts/run_{all_years,seaz_eemt,16km_eemt,seaz_solar}.sh and the
Pinaleno wrappers. Orchestration is tested with stub ``python``/``grass`` executables
(no GRASS needed); one test runs real GRASS r.sun for one day (marker ``grass``)."""

from __future__ import annotations

import os
import re
import shutil
import stat
import subprocess
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
SCRIPTS = REPO / "scripts"
PIN = REPO / "pinaleno" / "scripts"
SHELL = [
    SCRIPTS / "run_seaz_solar.sh",
    PIN / "run_pinaleno_solar.sh",
    PIN / "_pinaleno_env.sh",
    SCRIPTS / "run_all_years.sh",
    SCRIPTS / "run_seaz_eemt.sh",
    SCRIPTS / "run_16km_eemt.sh",
    PIN / "run_pinaleno_eemt.sh",
    PIN / "run_pinaleno_eemt_all.sh",
    PIN / "run_pinaleno_eemt_streaming.sh",
    PIN / "pinaleno_dispatcher.sh",
    PIN / "precompute_twi.sh",
    PIN / "download_dem_10m.sh",
    PIN / "download_dem_1m_lidar.sh",
]


def test_every_runner_is_listed() -> None:
    listed = sorted(SHELL)
    assert listed == sorted(list(SCRIPTS.glob("run_*.sh")) + list(PIN.glob("*.sh")))


STUB_PYTHON = r"""#!/usr/bin/env bash
# stub of "python3 <year CLI> args" and "python3 -m eemt_workflow.twi ..."
set -euo pipefail
if [ "$1" = -m ]; then
    while [ $# -gt 0 ]; do [ "$1" = --out ] && touch "$2"; shift; done
    exit 0
fi
cli=$1; shift
year="" out=""
args="$*"
while [ $# -gt 0 ]; do
    case $1 in --year) year=$2 ;; --output-dir) out=$2 ;; esac
    shift
done
echo "$(date +%s.%N) start $year $(basename "$cli") $args" >> "$STUB_LOG"
sleep "${STUB_SLEEP:-0.2}"
mkdir -p "$out"
printf 'month\n' > "$out/monthly_stats_${year}.csv"
echo "$(date +%s.%N) end $year" >> "$STUB_LOG"
for f in ${FAIL_YEARS:-}; do [ "$f" = "$year" ] && exit 1; done
echo "$year: EEMT_Trad mean=1.000, EEMT_Topo mean=2.000 MJ m-2 yr-1"
"""


def _exe(path: Path, text: str) -> Path:
    path.write_text(text)
    path.chmod(path.stat().st_mode | stat.S_IEXEC)
    return path


def _env(tmp: Path, **extra: str) -> dict[str, str]:
    (tmp / "dem.tif").write_bytes(b"x")
    env = {
        "PATH": os.environ["PATH"],
        "HOME": str(tmp),
        "EEMT_DEM": str(tmp / "dem.tif"),
        "EEMT_SOLAR_DIR": str(tmp / "solar"),
        "EEMT_DAYMET_DIR": str(tmp / "daymet"),
        "EEMT_OUTPUT_DIR": str(tmp / "out"),
        "EEMT_PYTHON": str(_exe(tmp / "python3", STUB_PYTHON)),
        "STUB_LOG": str(tmp / "stub.log"),
    }
    env.update(extra)
    return env


def _run(
    script: Path, env: dict[str, str], *args: str, timeout: float = 120
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["bash", str(script), *args],
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _max_concurrency(log: Path) -> int:
    events = []
    for line in log.read_text().splitlines():
        t, kind = line.split()[:2]
        events.append((float(t), 1 if kind == "start" else -1))
    n = best = 0
    for _, d in sorted(events, key=lambda e: (e[0], e[1])):
        n += d
        best = max(best, n)
    return best


# ----------------------------------------------------------------------- hygiene


@pytest.mark.parametrize("path", SHELL, ids=lambda p: p.name)
def test_shell_hygiene(path: Path) -> None:
    """F-C-171, F-C-237, F-C-245, F-C-168, F-C-167, F-C-177, F-C-224: strict mode,
    no hard-wired user or data paths, no Python written to /tmp, no step in minutes."""
    text = path.read_text()
    assert subprocess.run(["bash", "-n", str(path)]).returncode == 0
    if not path.name.startswith("_"):
        assert "set -euo pipefail" in text, path
    assert "/home/" not in text and "/opt/tswetnam" not in text, path
    assert "/tmp/" not in text and "PYEOF" not in text, path
    assert not re.search(r"^\s*STEP=15", text, re.M), path
    assert "sys.path" not in text and "eemt_smoke_test as est" not in text, path


# --------------------------------------------------------------- run_all_years.sh


def test_all_years_requires_paths(tmp_path: Path) -> None:
    r = _run(SCRIPTS / "run_all_years.sh", {"PATH": os.environ["PATH"]})
    assert r.returncode == 2 and "EEMT_DEM" in r.stderr


def test_all_years_runs_bounded_and_reports_failures(tmp_path: Path) -> None:
    """F-C-152, F-C-166, F-C-169, F-C-170, F-C-171, F-C-172: every year runs once in at
    most MAX_PARALLEL processes, a failed year makes the exit status 1 and is listed,
    the completion count comes from this run (a stale stats file does not count)."""
    env = _env(
        tmp_path,
        START_YEAR="2001",
        END_YEAR="2006",
        FAIL_YEARS="2003",
        EEMT_TWI=str(tmp_path / "twi.tif"),
    )
    stale = tmp_path / "out" / "yearly_stats"
    stale.mkdir(parents=True)
    (stale / "stats_2003.csv").write_text("x\n" * 13)
    r = _run(SCRIPTS / "run_all_years.sh", env, "2")
    assert r.returncode == 1, r.stderr
    assert "completed: 5/6 years" in r.stdout
    assert "failed years: 2003" in r.stderr
    log = tmp_path / "stub.log"
    starts = [ln.split()[2] for ln in log.read_text().splitlines() if " start " in ln]
    assert sorted(starts) == [str(y) for y in range(2001, 2007)]  # 2001 not twice
    assert _max_concurrency(log) <= 2
    line = next(ln for ln in log.read_text().splitlines() if " start 2004 " in ln)
    assert "eemt_smoke_test.py" in line
    for flag in (
        "--skip-existing",
        "--mode monthly",
        "--quiet",
        f"--twi {tmp_path / 'twi.tif'}",
        f"--output-dir {tmp_path / 'out' / '2004'}",
    ):
        assert flag in line
    assert (stale / "stats_2004.csv").exists()
    assert "1.000" in r.stdout  # per-year summary lines


def test_all_years_all_ok_runs_report_and_computes_twi_once(tmp_path: Path) -> None:
    env = _env(
        tmp_path,
        START_YEAR="2010",
        END_YEAR="2011",
        EEMT_REPORT_CMD=f"touch {tmp_path / 'report.done'}",
    )
    r = _run(SCRIPTS / "run_all_years.sh", env)
    assert r.returncode == 0, r.stderr
    assert (tmp_path / "out" / "inputs" / "twi.tif").exists()
    assert (tmp_path / "report.done").exists()


def test_all_years_rejects_bad_parallel(tmp_path: Path) -> None:
    r = _run(SCRIPTS / "run_all_years.sh", _env(tmp_path), "many")
    assert r.returncode == 2 and "MAX_PARALLEL" in r.stderr


@pytest.mark.parametrize(
    "script,cli",
    [
        (SCRIPTS / "run_seaz_eemt.sh", "seaz_eemt_streaming.py"),
        (SCRIPTS / "run_16km_eemt.sh", "eemt_smoke_test.py"),
    ],
)
def test_dataset_wrappers(tmp_path: Path, script: Path, cli: str) -> None:
    env = _env(
        tmp_path, START_YEAR="2020", END_YEAR="2020", EEMT_TWI=str(tmp_path / "twi.tif")
    )
    r = _run(script, env)
    assert r.returncode == 0, r.stderr
    log = (tmp_path / "stub.log").read_text()
    assert cli in log
    # SDR-015 C: monthly is the default basis; EEMT_MODE=daily selects the daily one
    assert "--mode monthly" in log and "--mode daily" not in log
    env.update(EEMT_MODE="daily", START_YEAR="2021", END_YEAR="2021")
    assert _run(script, env).returncode == 0
    assert "--mode daily" in (tmp_path / "stub.log").read_text()


@pytest.mark.parametrize(
    "name",
    [
        "run_pinaleno_eemt.sh",
        "run_pinaleno_eemt_all.sh",
        "run_pinaleno_eemt_streaming.sh",
    ],
)
def test_pinaleno_runners_share_one_model(tmp_path: Path, name: str) -> None:
    """F-C-244, F-C-246, F-C-247, F-C-248: the three Pinaleno runners run the same
    year CLI with a configurable root, and report failures in their exit status."""
    root = tmp_path / "pin"
    (root / "dem").mkdir(parents=True)
    (root / "dem" / "pinaleno_dem_10m.tif").write_bytes(b"x")
    env = _env(
        tmp_path,
        START_YEAR="1999",
        END_YEAR="2000",
        FAIL_YEARS="2000",
        PINALENO_ROOT=str(root),
    )
    for k in ("EEMT_DEM", "EEMT_SOLAR_DIR", "EEMT_DAYMET_DIR", "EEMT_OUTPUT_DIR"):
        env.pop(k)
    r = _run(PIN / name, env, "3")
    assert r.returncode == 1
    log = (tmp_path / "stub.log").read_text()
    assert "eemt_pinaleno_year.py" in log and str(root / "eemt" / "1999") in log
    assert "--label Pinaleno" in log
    assert "--mode monthly" in log  # SDR-015 C default basis
    r = _run(PIN / name, {"PATH": os.environ["PATH"]})
    assert r.returncode == 2 and "PINALENO_ROOT" in r.stderr


# --------------------------------------------------------------- run_seaz_solar.sh

FAKE_GRASS = r"""#!/usr/bin/env bash
# fake "grass --tmp-project X --exec cmd...": run cmd with stub GRASS modules
if [ "$1" = --version ]; then echo "GRASS fake"; exit 0; fi
while [ "$1" != --exec ]; do shift; done
shift
export PATH="$STUBS:$PATH"
exec "$@"
"""
STUB_MODULE = r"""#!/usr/bin/env bash
name=$(basename "$0")
for a in "$@"; do
    case $a in
        day=*) [ "${a#day=}" = "${FAIL_DAY:-0}" ] && [ "$name" = r.sun ] && exit 1 ;;
        output=*) [ "$name" = r.out.gdal ] && echo fake > "${a#output=}" ;;
        step=*) echo "${a#step=}" >> "$STEP_LOG" ;;
        input=*) [ "$name" = r.series ] \
            && echo "$EEMT_OUT $EEMT_FILES" >> "$SERIES_LOG" ;;
    esac
done
exit 0
"""


def _fake_grass(tmp: Path) -> dict[str, str]:
    stubs = tmp / "stubs"
    stubs.mkdir()
    for m in (
        "r.in.gdal",
        "g.region",
        "r.slope.aspect",
        "r.mapcalc",
        "r.sun",
        "r.out.gdal",
        "r.series",
    ):
        _exe(stubs / m, STUB_MODULE)
    env = _env(tmp)
    env.update(
        GRASS=str(_exe(tmp / "grass", FAKE_GRASS)),
        STUBS=str(stubs),
        STEP_LOG=str(tmp / "step.log"),
        SERIES_LOG=str(tmp / "series.log"),
        MAX_PARALLEL="16",
        NPROCS="1",
    )
    return env


def test_solar_step_is_hours_and_validated(tmp_path: Path) -> None:
    """F-C-177, F-C-224 (SDR-017 A): r.sun gets step=0.25 (hours) by default; a
    minutes value such as 15 is rejected with a message naming hours."""
    env = _fake_grass(tmp_path)
    env["EEMT_SOLAR_DAYS"] = "1 2"
    r = _run(SCRIPTS / "run_seaz_solar.sh", env)
    assert r.returncode == 0, r.stderr
    assert set((tmp_path / "step.log").read_text().split()) == {"0.25"}
    prov = (tmp_path / "solar" / "solar_provenance.json").read_text()
    assert '"step_hours": 0.25' in prov and '"linke": 1.9' in prov
    env["STEP_HOURS"] = "15"
    r = _run(SCRIPTS / "run_seaz_solar.sh", env)
    assert r.returncode == 2 and "hours" in r.stderr
    env["STEP_HOURS"] = "0.25"
    env["MAX_PARALLEL"] = "eight"
    assert _run(SCRIPTS / "run_seaz_solar.sh", env).returncode == 2


def test_solar_full_year_month_tables(tmp_path: Path) -> None:
    """SDR-018 A, F-B-023: monthly sums over all 365 days with the non-leap table
    (May includes day 151) and the Daymet leap table (Feb 32..60, Dec 336..365)."""
    env = _fake_grass(tmp_path)
    r = _run(SCRIPTS / "run_seaz_solar.sh", env, timeout=300)
    assert r.returncode == 0, r.stderr
    series = {
        ln.split()[0]: ln.split()[1:]
        for ln in (tmp_path / "series.log").read_text().splitlines()
    }
    out = tmp_path / "solar"

    def days(path: Path) -> list[int]:
        files = series[str(path) + ".tmp.tif"]
        return [int(re.search(r"_(\d+)\.tif$", f).group(1)) for f in files]

    assert days(out / "global/monthly/total_sun_may_sum.tif") == list(range(121, 152))
    assert days(out / "flat/monthly_leap/flat_total_sun_feb_sum.tif") == list(
        range(32, 61)
    )
    assert days(out / "global/monthly_leap/total_sun_dec_sum.tif") == list(
        range(336, 366)
    )
    assert (out / "global/monthly_leap/hours_sun_jan_sum.tif").exists()
    # the pipeline layout (SDR-009 A): S_topo = beam_sun + diff_sun, each summed
    assert days(out / "global/monthly/beam_sun_may_sum.tif") == list(range(121, 152))
    assert days(out / "global/monthly_leap/diff_sun_feb_sum.tif") == list(range(32, 61))
    for d in (1, 365):
        for name in ("total", "hours", "beam", "diff"):
            assert (out / f"global/daily/{name}_sun_day_{d}.tif").exists()


def test_solar_failure_and_provenance(tmp_path: Path) -> None:
    """F-C-202, F-C-203, F-C-243: a failed day makes the exit status 1 and no monthly
    sum is built; a directory with outputs of other parameters (or without
    provenance, as the step=15 trees) is refused (exit 3)."""
    env = _fake_grass(tmp_path)
    env["FAIL_DAY"] = "100"
    r = _run(SCRIPTS / "run_seaz_solar.sh", env, timeout=300)
    assert r.returncode == 1 and "day 100: FAILED" in r.stderr
    assert not (tmp_path / "solar" / "global" / "monthly").exists()
    env.pop("FAIL_DAY")
    env["LINKE"] = "3.0"
    r = _run(SCRIPTS / "run_seaz_solar.sh", env)
    assert r.returncode == 3 and "another run" in r.stderr
    (tmp_path / "solar" / "solar_provenance.json").unlink()
    env["LINKE"] = "1.9"
    r = _run(SCRIPTS / "run_seaz_solar.sh", env)
    assert r.returncode == 3 and "no " in r.stderr and "solar_provenance" in r.stderr


def test_solar_force_partial_days_never_mixes_runs(tmp_path: Path) -> None:
    """CONTRACT-W2 caches: FORCE=1 with a partial day list on a directory of another
    run (other Linke value) deletes that run's solar GeoTIFFs first, so old days are
    never left beside new ones (and never summed into a month with them)."""
    env = _fake_grass(tmp_path)
    env["EEMT_SOLAR_DAYS"] = "1 2"
    assert _run(SCRIPTS / "run_seaz_solar.sh", env).returncode == 0
    out = tmp_path / "solar"
    stale = out / "global/monthly/total_sun_jan_sum.tif"
    stale.parent.mkdir(parents=True, exist_ok=True)
    stale.write_text("old")
    assert (out / "global/daily/beam_sun_day_2.tif").exists()
    env.update(LINKE="3.0", FORCE="1", EEMT_SOLAR_DAYS="1")
    r = _run(SCRIPTS / "run_seaz_solar.sh", env)
    assert r.returncode == 0, r.stderr
    assert "deleting the solar GeoTIFFs" in r.stdout
    assert (out / "global/daily/beam_sun_day_1.tif").exists()
    for name in ("total", "hours", "beam", "diff"):
        assert not (out / f"global/daily/{name}_sun_day_2.tif").exists()
    assert not (out / "flat/daily/flat_total_sun_day_2.tif").exists()
    assert not stale.exists()
    assert '"linke": 3.0' in (out / "solar_provenance.json").read_text()
    # same parameters again: FORCE recomputes the listed day and deletes nothing
    env["EEMT_SOLAR_DAYS"] = "2"
    r = _run(SCRIPTS / "run_seaz_solar.sh", env)
    assert r.returncode == 0 and "deleting" not in r.stdout
    assert (out / "global/daily/beam_sun_day_1.tif").exists()


def test_pinaleno_solar_wrapper(tmp_path: Path) -> None:
    root = tmp_path / "pin"
    (root / "dem").mkdir(parents=True)
    (root / "dem" / "pinaleno_dem_10m.tif").write_bytes(b"x")
    env = _fake_grass(tmp_path)
    env.update(PINALENO_ROOT=str(root), EEMT_SOLAR_DAYS="5")
    for k in ("EEMT_DEM", "EEMT_SOLAR_DIR", "EEMT_DAYMET_DIR", "EEMT_OUTPUT_DIR"):
        env.pop(k)
    r = _run(PIN / "run_pinaleno_solar.sh", env)
    assert r.returncode == 0, r.stderr
    assert (root / "solar/10m/dem/global/daily/total_sun_day_5.tif").exists()


@pytest.mark.grass
@pytest.mark.skipif(shutil.which("grass") is None, reason="no GRASS")
def test_solar_real_grass_one_day(tmp_path: Path) -> None:
    """Real r.sun on a 12 x 12 crop of mcn_10m, day 172: with step = 0.25 h the
    insolation time is the length of the sunlit day (about 14.5 h on open ground),
    not the 0 or 15 h of the legacy step=15 call (F-C-177, F-C-224); S_flat > 0."""
    osgeo = pytest.importorskip("osgeo.gdal")  # noqa: F841
    import numpy as np

    from eemt_workflow import raster as R

    d, g = R.read(REPO / "sol" / "examples" / "mcn_10m.tif")
    x0, dx, _, y0, _, dy = g.transform
    sub = d[100:112, 100:112]
    R.write(
        tmp_path / "tiny.tif",
        sub,
        R.Grid((x0 + 100 * dx, dx, 0.0, y0 + 100 * dy, 0.0, dy), sub.shape, g.crs_wkt),
    )
    env = dict(
        os.environ,
        EEMT_DEM=str(tmp_path / "tiny.tif"),
        EEMT_SOLAR_DIR=str(tmp_path / "s"),
        EEMT_SOLAR_DAYS="172",
    )
    r = subprocess.run(
        ["bash", str(SCRIPTS / "run_seaz_solar.sh")],
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stderr
    h, _ = R.read(tmp_path / "s/global/daily/hours_sun_day_172.tif")
    f, _ = R.read(tmp_path / "s/flat/daily/flat_total_sun_day_172.tif")
    assert np.nanmax(h) == pytest.approx(14.5, abs=0.3)
    assert len(np.unique(h[np.isfinite(h)])) > 2
    assert np.all(f > 9000.0)
    # total_sun is r.sun glob_rad (beam + diffuse + reflected; SDR-009 A takes
    # S_topo = beam_sun + diff_sun): on tilted cells with albedo 0.2 the reflected
    # part is positive, so glob_rad exceeds beam + diffuse there.
    t, _ = R.read(tmp_path / "s/global/daily/total_sun_day_172.tif")
    b, _ = R.read(tmp_path / "s/global/daily/beam_sun_day_172.tif")
    df, _ = R.read(tmp_path / "s/global/daily/diff_sun_day_172.tif")
    ok = np.isfinite(t) & np.isfinite(b) & np.isfinite(df)
    assert ok.sum() > 50
    assert np.all(t[ok] >= b[ok] + df[ok] - 0.05)
    assert np.max(t[ok] - (b[ok] + df[ok])) > 1.0
    prov = (tmp_path / "s" / "solar_provenance.json").read_text()
    assert (
        '"schema": "eemt-solar-provenance/2"' in prov and "beam_sun + diff_sun" in prov
    )


def test_precompute_twi_calls_the_sdr016_module(tmp_path: Path) -> None:
    """F-C-227, F-C-235 (SDR-016 A): precompute_twi.sh no longer computes the index
    in r.mapcalc (degree tan of a radian slope, total area): it calls
    python -m eemt_workflow.twi --reuse on the DEM."""
    root = tmp_path / "pin"
    (root / "dem").mkdir(parents=True)
    (root / "dem" / "pinaleno_dem_10m.tif").write_bytes(b"x")
    log = tmp_path / "py.log"
    stub = _exe(tmp_path / "py", f'#!/usr/bin/env bash\necho "$*" >> {log}\n')
    env = {
        "PATH": os.environ["PATH"],
        "PINALENO_ROOT": str(root),
        "EEMT_PYTHON": str(stub),
    }
    r = _run(PIN / "precompute_twi.sh", env)
    assert r.returncode == 0, r.stderr
    call = log.read_text().split()
    assert call[:2] == ["-m", "eemt_workflow.twi"] and "--reuse" in call
    assert call[call.index("--out") + 1] == str(root / "eemt" / "inputs" / "twi.tif")
    text = (PIN / "precompute_twi.sh").read_text()
    assert "r.mapcalc" not in text and "tan(" not in text


def test_dem_download_stops_on_a_failed_tile(tmp_path: Path) -> None:
    """F-C-257: a failed tile stops the script (exit 1) before the mosaic; no partial
    file is left under the tile name."""
    bin_ = tmp_path / "bin"
    bin_.mkdir()
    log = tmp_path / "calls.log"
    _exe(
        bin_ / "curl",
        f"""#!/usr/bin/env bash
echo "curl $*" >> {log}
out=""; url=""
while [ $# -gt 0 ]; do case $1 in -o) out=$2; shift;; http*) url=$1;; esac; shift; done
case $url in *n34w110*) echo partial > "$out"; exit 22;; esac
echo tile > "$out"
""",
    )
    for tool in ("gdalinfo", "gdalbuildvrt", "gdalwarp"):
        _exe(bin_ / tool, f'#!/usr/bin/env bash\necho "{tool} $*" >> {log}\n')
    env = {"PATH": f"{bin_}:{os.environ['PATH']}", "PINALENO_ROOT": str(tmp_path / "p")}
    r = _run(PIN / "download_dem_10m.sh", env)
    assert r.returncode == 1 and "download failed" in r.stderr
    calls = log.read_text()
    assert "gdalbuildvrt" not in calls and "gdalwarp" not in calls
    tiles = tmp_path / "p" / "dem" / "tiles"
    assert not (tiles / "USGS_13_n34w110.tif").exists()
    assert not list(tiles.glob("*.part"))
