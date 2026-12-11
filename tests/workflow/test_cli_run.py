# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eemt-workflow solar`` run logic with a stub ``makeflow`` (no GRASS, no GDAL):
exit-code propagation, the Makeflow command line, progress lines, provenance refusal,
injection-safe argument passing, signal forwarding and the legacy shim."""

from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

import numpy as np
import pytest
from test_makeflow import option, parse_makeflow, rsun_rules

from eemt_workflow import cli, layout

pytestmark = pytest.mark.workflow

REPO = Path(__file__).resolve().parents[2]
SHIM = REPO / "sol" / "sol" / "run-workflow"

STUB = """#!/bin/sh
# Stub makeflow: records its argv and working directory; unless $STUB_FAIL is set it
# creates every declared output and logs all rules complete; then exits $STUB_RC.
printf '%s\\n' "$@" > "$STUB_ARGS"
pwd > "$STUB_CWD"
for a in "$@"; do mf="$a"; done
log="$mf.makeflowlog"
total=$(grep -c ' : ' "$mf")
printf '# STARTED 1\\n1 0 1 1 1 1 0 0 0 %s\\n' "$total" > "$log"
if [ -n "${STUB_SLEEP:-}" ]; then
    trap 'echo TERM > "$STUB_ARGS.signal"; exit 143' TERM
    sleep "$STUB_SLEEP" & wait $!
fi
if [ -n "${STUB_FAIL:-}" ]; then
    printf '2 0 3 1 0 0 0 1 0 %s\\n# COMPLETED 3\\n' "$total" >> "$log"
    exit "${STUB_RC:-0}"
fi
grep ' : ' "$mf" | sed 's/ : .*//' | tr ' ' '\\n' | while read -r f; do
    [ -n "$f" ] && mkdir -p "$(dirname "$f")" && : > "$f"
done
printf '2 0 2 1 0 0 %s 0 0 %s\\n# COMPLETED 3\\n' "$total" "$total" >> "$log"
exit "${STUB_RC:-0}"
"""


@pytest.fixture
def stub(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    bindir = tmp_path / "bin"
    bindir.mkdir()
    mf = bindir / "makeflow"
    mf.write_text(STUB)
    mf.chmod(0o755)
    monkeypatch.setenv("PATH", f"{bindir}{os.pathsep}{os.environ['PATH']}")
    monkeypatch.setenv("STUB_ARGS", str(tmp_path / "args"))
    monkeypatch.setenv("STUB_CWD", str(tmp_path / "cwd"))
    monkeypatch.setattr(cli, "inspect_dem", lambda p: None)
    monkeypatch.setattr(cli, "daymet_fetch_problem", lambda p: None)
    return tmp_path


@pytest.fixture
def dem(tmp_path: Path) -> Path:
    path = tmp_path / "in" / "dem.tif"
    path.parent.mkdir()
    path.write_bytes(b"II*\x00fake dem")
    return path


def run(argv: list[str]) -> int:
    return cli.main(argv)


def stub_args(stub: Path) -> list[str]:
    return (stub / "args").read_text().splitlines()


@pytest.mark.parametrize("rc", [0, 1, 3])
def test_exit_status_is_makeflows(stub: Path, dem: Path, monkeypatch, rc: int) -> None:
    """F-C-003, F-C-038, F-C-091, F-C-309: the exit status is Makeflow's."""
    monkeypatch.setenv("STUB_RC", str(rc))
    out = stub / f"out{rc}"
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == rc
    sidecar = json.loads((out / layout.PROVENANCE).read_text())
    assert sidecar["status"] == ("complete" if rc == 0 else "failed")


def test_failed_rule_fails_the_run_although_makeflow_exits_0(
    stub: Path, dem: Path, monkeypatch, capsys
) -> None:
    """Makeflow 7.17.6 exits 0 after giving up on a failed rule; the run must not
    (F-C-003, F-C-309)."""
    monkeypatch.setenv("STUB_FAIL", "1")
    out = stub / "out"
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 1
    assert "did not complete" in capsys.readouterr().err
    assert json.loads((out / layout.PROVENANCE).read_text())["status"] == "failed"


def test_missing_output_fails_the_run(stub: Path, dem: Path, monkeypatch) -> None:
    out = stub / "out"
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 0
    (out / layout.daily_total(200)).unlink()
    assert (
        cli.check_outcome(
            out,
            cli.makeflow.solar_rules(cli.makeflow.SolarParams(0.25, 1.9, 0.2)),
            out / f"{layout.WORK_MAKEFLOW}.makeflowlog",
        )
        == 1
    )


def test_makeflow_not_installed(tmp_path: Path, dem: Path, monkeypatch) -> None:
    monkeypatch.setattr(cli, "inspect_dem", lambda p: None)
    monkeypatch.setenv("PATH", str(tmp_path / "empty"))
    assert run(["solar", "--dem", str(dem), "--output", str(tmp_path / "o")]) == 127


def test_local_makeflow_command(stub: Path, dem: Path) -> None:
    out = stub / "out"
    assert (
        run(["solar", "--dem", str(dem), "--output", str(out), "--num-threads", "3"])
        == 0
    )
    assert stub_args(stub) == [
        "--batch-type=local",
        "--do-not-save-failed-output",
        "--local-cores=3",
        layout.WORK_MAKEFLOW,
    ]
    assert Path((stub / "cwd").read_text().strip()) == out
    assert (out / layout.WORK_DEM).read_bytes() == dem.read_bytes()


def test_wq_makeflow_command(stub: Path, dem: Path) -> None:
    pw = stub / "pw"
    assert cli.main(["wq-password", "init", str(pw)]) == 0
    out = stub / "out"
    argv = ["solar", "--dem", str(dem), "--output", str(out), "--batch-type", "wq"]
    assert run(argv + ["--password-file", str(pw), "--project-name", "p1"]) == 0
    assert stub_args(stub) == [
        "--batch-type=wq",
        "--do-not-save-failed-output",
        f"--password={pw}",
        f"--port-file={layout.WORK}/wq.port",
        "--project-name=p1",
        layout.WORK_MAKEFLOW,
    ]
    out2 = stub / "out2"
    argv = ["solar", "--dem", str(dem), "--output", str(out2), "--batch-type", "wq"]
    assert run(argv + ["--password-file", str(pw), "--port", "9123"]) == 0
    args = stub_args(stub)
    assert "--port=9123" in args and not any(a.startswith("--port-file") for a in args)


def _advertises(args: list[str]) -> list[str]:
    """Makeflow options that give the manager a project name, which makes it
    advertise itself (host, port, working directory) to the catalog server."""
    return [
        a
        for a in args
        if a in ("-N", "--project-name") or a.startswith(("-N", "--project-name"))
    ]


def test_wq_default_command_advertises_nothing(stub: Path, dem: Path) -> None:
    """F-C-543: without --project-name the manager gets no project name, so
    Makeflow (CCTools 7.17.6) sends nothing to catalog.cse.nd.edu; workers connect
    by host and port."""
    pw = stub / "pw"
    assert cli.main(["wq-password", "init", str(pw)]) == 0
    for extra in ([], ["--port", "9123"]):
        out = stub / f"out{len(extra)}"
        argv = ["solar", "--dem", str(dem), "--output", str(out), "--batch-type", "wq"]
        assert run(argv + ["--password-file", str(pw), *extra]) == 0
        assert _advertises(stub_args(stub)) == []
    ns = cli.build_parser().parse_args(
        ["solar", "--dem", str(dem), "--output", "o", "--batch-type", "wq"]
        + ["--password-file", str(pw)]
    )
    assert ns.project_name is None
    assert _advertises(cli.makeflow_command(ns, "x.mf", "p")) == []


def test_project_name_is_opt_in_and_announced(stub: Path, dem: Path, capsys) -> None:
    """F-C-543: an explicit --project-name is passed through, with a warning that
    the manager is then published on the catalog server."""
    pw = stub / "pw"
    assert cli.main(["wq-password", "init", str(pw)]) == 0
    argv = ["solar", "--dem", str(dem), "--output", str(stub / "o"), "--batch-type"]
    assert run(argv + ["wq", "--password-file", str(pw), "--project-name", "p"]) == 0
    assert _advertises(stub_args(stub)) == ["--project-name=p"]
    assert "catalog" in capsys.readouterr().err
    with pytest.raises(SystemExit):
        cli.build_parser().parse_args(["solar", "--help"])
    assert "catalog" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("catalog_host", "named"),
    [
        # CCTools 7.17.6 default: "Advertising manager status to the catalog
        # server(s) at catalog.cse.nd.edu,backup-catalog.cse.nd.edu" (audit log)
        (None, ["catalog.cse.nd.edu", "backup-catalog.cse.nd.edu"]),
        ("cat.example.org:9097", ["cat.example.org:9097"]),
    ],
)
def test_project_name_warning_names_every_catalog_server(
    stub: Path, dem: Path, capsys, monkeypatch, catalog_host, named
) -> None:
    """F-C-543: the opt-in warning names every server Makeflow advertises to: by
    default both the primary and the backup catalog, else $CATALOG_HOST."""
    if catalog_host is None:
        monkeypatch.delenv("CATALOG_HOST", raising=False)
    else:
        monkeypatch.setenv("CATALOG_HOST", catalog_host)
    pw = stub / "pw"
    assert cli.main(["wq-password", "init", str(pw)]) == 0
    capsys.readouterr()
    argv = ["solar", "--dem", str(dem), "--output", str(stub / "o"), "--batch-type"]
    assert run(argv + ["wq", "--password-file", str(pw), "--project-name", "p"]) == 0
    warning = [ln for ln in capsys.readouterr().err.splitlines() if "catalog" in ln]
    assert len(warning) == 1
    servers = warning[0].rsplit(" ", 1)[1].split(",")
    assert servers == named
    with pytest.raises(SystemExit):
        cli.build_parser().parse_args(["solar", "--help"])
    assert "backup-catalog.cse.nd.edu" in " ".join(capsys.readouterr().out.split())


@pytest.mark.parametrize(
    ("batch", "lock", "warned"),
    [("wq", False, True), ("wq", True, False), ("local", False, False)],
)
def test_wq_without_toolchain_lock_warns_the_check_is_partial(
    stub: Path, dem: Path, capsys, monkeypatch, batch, lock, warned
) -> None:
    """F-C-546 residual: outside the image there is no conda lock, so manager and
    workers both record toolchain_lock_sha256 "none" and --expect-code cannot tell
    their GRASS, GDAL or CCTools builds apart. A Work Queue run says so; inside the
    image (lock present) and in local batch mode (one host) it does not."""
    prefix = stub / "prefix" / "env"
    if lock:
        (prefix.parent / "share" / "eemt").mkdir(parents=True)
        (prefix.parent / "share" / "eemt" / "conda-lock.yml").write_text("lock\n")
    monkeypatch.setenv("EEMT_PREFIX", str(prefix))
    argv = ["solar", "--dem", str(dem), "--output", str(stub / "o")]
    if batch == "wq":
        pw = stub / "pw"
        assert cli.main(["wq-password", "init", str(pw)]) == 0
        argv += ["--batch-type", "wq", "--password-file", str(pw)]
    capsys.readouterr()
    assert run(argv) == 0
    side = json.loads((stub / "o" / layout.PROVENANCE).read_text())
    assert (side["code"]["toolchain_lock_sha256"] == "none") is not lock
    err = capsys.readouterr().err
    assert ("no toolchain lock" in err) is warned
    if warned:
        assert str(prefix.parent / "share" / "eemt" / "conda-lock.yml") in err
        assert "manager's image" in err


def test_progress_lines(stub: Path, dem: Path, capsys) -> None:
    assert run(["solar", "--dem", str(dem), "--output", str(stub / "o")]) == 0
    events = [
        json.loads(line.split(" ", 1)[1])
        for line in capsys.readouterr().out.splitlines()
        if line.startswith(cli.PROGRESS_PREFIX)
    ]
    assert events[0] == {"stage": "generate", "done": 1, "total": 1}
    makeflow_events = [e for e in events if e["stage"] == "makeflow"]
    assert makeflow_events[-1]["done"] == 365 + 12 + 1
    assert all(e["total"] == 365 + 12 + 1 for e in makeflow_events)


def test_hostile_dem_name_never_reaches_the_makeflow_file(stub: Path) -> None:
    """F-C-005, F-C-047, F-C-093: the DEM is copied to a fixed name."""
    name = "a b;touch pwned`id`$(id).tif"
    hostile = stub / name
    hostile.write_bytes(b"dem")
    out = stub / "out dir;x"
    assert run(["solar", "--dem", str(hostile), "--output", str(out)]) == 0
    text = (out / layout.WORK_MAKEFLOW).read_text()
    assert "pwned" not in text and "out dir" not in text and "`" not in text
    assert (out / layout.WORK_DEM).read_bytes() == b"dem"
    assert not (stub / "pwned").exists()


def test_tiff_suffix_and_case_are_accepted(stub: Path) -> None:
    """F-C-017, F-C-087, F-C-095: the suffix does not matter."""
    for name in ("x.tiff", "X.TIF"):
        dem = stub / name
        dem.write_bytes(b"dem")
        assert (
            run(["solar", "--dem", str(dem), "--output", str(stub / f"o-{name}")]) == 0
        )


def test_output_that_is_a_file_is_refused(stub: Path, dem: Path) -> None:
    assert run(["solar", "--dem", str(dem), "--output", str(dem)]) == 2


def test_rerun_with_other_parameters_is_refused(stub: Path, dem: Path, capsys) -> None:
    """F-C-007: a tree of one parameter set is never extended with another."""
    out = stub / "out"
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 0
    mf = (out / layout.WORK_MAKEFLOW).read_text()
    rc = run(["solar", "--dem", str(dem), "--output", str(out), "--linke", "3.0"])
    assert rc == 2
    assert "refusing" in capsys.readouterr().err
    assert (out / layout.WORK_MAKEFLOW).read_text() == mf  # nothing rewritten
    # the same parameters resume
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 0


def test_output_holding_only_the_web_job_log_runs(stub: Path, dem: Path) -> None:
    """The web app writes eemt-job.log into the job's output directory before the
    container runs eemt-workflow (web-interface/app.py, workflow_manager.py bind
    mount); the run must start, not be refused as files of unknown origin."""
    out = stub / "out"
    out.mkdir()
    (out / layout.JOB_LOG).write_text("web app log\n")
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 0
    assert (out / layout.JOB_LOG).read_text() == "web app log\n"
    assert (out / layout.PROVENANCE).is_file()


def test_missing_dem_is_refused(tmp_path: Path, capsys) -> None:
    rc = run(["solar", "--dem", str(tmp_path / "nope.tif"), "--output", str(tmp_path)])
    assert rc == 2
    assert "DEM not found" in capsys.readouterr().err
    assert not (tmp_path / layout.WORK).exists()


def test_test_days_restrict_the_rules(stub: Path, dem: Path) -> None:
    out = stub / "out"
    argv = ["solar", "--dem", str(dem), "--output", str(out), "--test-days", "3,1,2"]
    assert run(argv) == 0
    rules = parse_makeflow((out / layout.WORK_MAKEFLOW).read_text())
    assert sorted(int(option(r.argv, "-d")) for r in rsun_rules(rules)) == [1, 2, 3]
    assert json.loads((out / layout.PROVENANCE).read_text())["parameters"]["days"] == [
        1,
        2,
        3,
    ]


def test_linke_range_is_1_to_8() -> None:
    """CONTRACT-W2: --linke validated to [1.0, 8.0] (SDR-069 A)."""
    base = ["solar", "--dem", "d.tif", "--output", "o"]
    parser = cli.build_parser()
    for bad in ("0.5", "0.99", "8.01"):
        with pytest.raises(SystemExit):
            parser.parse_args([*base, "--linke", bad])
    for good in ("1", "1.0", "8"):
        assert parser.parse_args([*base, "--linke", good]).linke == float(good)


def test_sigterm_is_forwarded_to_makeflow(stub: Path, dem: Path) -> None:
    """F-C-129: as PID 1 the launcher must pass docker stop's SIGTERM on."""
    env = dict(os.environ, STUB_SLEEP="60", PYTHONPATH=str(REPO / "src"))
    code = (
        "import sys; from eemt_workflow import cli; "
        "cli.inspect_dem = lambda p: None; sys.exit(cli.main(sys.argv[1:]))"
    )
    proc = subprocess.Popen(
        [
            sys.executable,
            "-c",
            code,
            "solar",
            "--dem",
            str(dem),
            "--output",
            str(stub / "o"),
        ],
        env=env,
    )
    deadline = time.monotonic() + 20
    while not (stub / "args").exists() and time.monotonic() < deadline:
        time.sleep(0.1)
    time.sleep(0.5)
    started = time.monotonic()
    proc.send_signal(signal.SIGTERM)
    rc = proc.wait(timeout=20)
    assert time.monotonic() - started < 10
    assert rc == 143
    assert (stub / "args.signal").read_text().strip() == "TERM"


# --- legacy shim (sol/sol/run-workflow) ----------------------------------------------


def shim(
    argv: list[str], env: dict[str, str], cwd: Path | None = None
) -> subprocess.CompletedProcess[str]:
    """Run sol/sol/run-workflow; ``cwd`` is where its default output
    (``sol_<DEM stem>``) goes, so it must be writable when no -O is given."""
    return subprocess.run(
        [sys.executable, str(SHIM), *argv],
        env=env,
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=60,
    )


def test_shim_refuses_bare_step(tmp_path: Path) -> None:
    env = dict(os.environ, PYTHONPATH=str(REPO / "src"))
    res = shim(["--step", "15", str(tmp_path / "d.tif")], env)
    assert res.returncode != 0
    assert "--step-minutes" in res.stderr


def test_shim_gpu_engine_command(tmp_path: Path) -> None:
    bindir = tmp_path / "bin"
    bindir.mkdir()
    rsun = bindir / "rsun"
    rsun.write_text(
        '#!/bin/sh\nprintf "%s\\n" "$@" > "$RSUN_ARGS"\n'
        'printf "%s" "$RAYON_NUM_THREADS" > "$RSUN_ARGS.threads"\nexit 5\n'
    )
    rsun.chmod(0o755)
    env = dict(
        os.environ,
        PYTHONPATH=str(REPO / "src"),
        PATH=f"{bindir}{os.pathsep}{os.environ['PATH']}",
        RSUN_ARGS=str(tmp_path / "rsun-args"),
    )
    dem = tmp_path / "d.tif"
    dem.write_bytes(b"x")
    res = shim(["--engine", "gpu", "-O", str(tmp_path / "o"), str(dem)], env)
    assert res.returncode == 5, res.stderr  # rsun's failure is the exit status
    assert not (tmp_path / "o" / "global" / "monthly").exists()
    args = (tmp_path / "rsun-args").read_text().splitlines()
    assert args[:1] == ["compute"]
    # F-C-012: --num_threads reaches rsun's CPU backend (Rayon); default 4
    assert (tmp_path / "rsun-args.threads").read_text() == "4"
    argv = [
        "--engine",
        "gpu",
        "--num_threads",
        "7",
        "-O",
        str(tmp_path / "o"),
        str(dem),
    ]
    assert shim(argv, env).returncode == 5
    assert (tmp_path / "rsun-args.threads").read_text() == "7"
    assert args[args.index("--step") + 1] == "0.25"  # hours (SDR-017)
    res = shim(["--engine", "gpu", "--step-minutes", "3", str(dem)], env, tmp_path)
    assert res.returncode == 5, res.stderr
    assert (tmp_path / "sol_d").is_dir()  # default output in the working directory
    args = (tmp_path / "rsun-args").read_text().splitlines()
    assert args[args.index("--step") + 1] == "0.05"


# A stub rsun that writes the day-1 global raster where `rsun compute` writes it
# (rsun-cli write_outputs: <out>/global/daily/total_sun_day_{d}.tif, the path of
# layout.daily_total) and leaves a marker that it ran.
GPU_STUB = """#!/bin/sh
while [ $# -gt 0 ]; do
    [ "$1" = --output-dir ] && out="$2"
    shift
done
mkdir -p "$out/global/daily"
printf GPU > "$out/global/daily/total_sun_day_1.tif"
: > "$RSUN_RAN"
exit 0
"""


def gpu_env(tmp_path: Path) -> dict[str, str]:
    bindir = tmp_path / "gpu-bin"
    bindir.mkdir(exist_ok=True)
    rsun = bindir / "rsun"
    rsun.write_text(GPU_STUB)
    rsun.chmod(0o755)
    return dict(
        os.environ,
        PYTHONPATH=str(REPO / "src"),
        PATH=f"{bindir}{os.pathsep}{os.environ['PATH']}",
        RSUN_RAN=str(tmp_path / "rsun-ran"),
    )


def test_gpu_engine_refuses_a_grass_tree(stub: Path, dem: Path) -> None:
    """F-C-544: --engine gpu checks the provenance sidecar like the pipeline, so it
    can never overwrite the dailies of a GRASS (Makeflow) tree."""
    out = stub / "out"
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 0
    sidecar = (out / layout.PROVENANCE).read_text()
    day1 = out / layout.daily_total(1)
    before = day1.read_bytes()
    env = gpu_env(stub)
    step30 = ["--engine", "gpu", "--step-minutes", "30", "-O", str(out), str(dem)]
    res = shim(step30, env)
    assert res.returncode == 2, res.stderr
    assert "refusing" in res.stderr and "workflow" in res.stderr
    assert not (stub / "rsun-ran").exists()  # refused before rsun runs
    assert day1.read_bytes() == before
    assert (out / layout.PROVENANCE).read_text() == sidecar


def test_gpu_tree_has_its_own_provenance(stub: Path, dem: Path) -> None:
    """F-C-544: the GPU engine writes a sidecar (workflow solar-gpu, step, Linke,
    albedo, DEM sha256, rsun binary sha256); the Makeflow pipeline then refuses to
    write into that tree, and a GPU rerun with other parameters is refused."""
    out = stub / "gpu"
    env = gpu_env(stub)
    res = shim(["--engine", "gpu", "-O", str(out), str(dem)], env)
    # the stub writes day 1 only, so the run is incomplete (status failed); the
    # complete run is test_shim_gpu_engine_writes_the_pipeline_layout (needs GDAL)
    assert res.returncode == 1, res.stderr
    assert (out / layout.daily_total(1)).read_text() == "GPU"
    side = json.loads((out / layout.PROVENANCE).read_text())
    assert side["workflow"] == "solar-gpu" and side["status"] == "failed"
    assert side["parameters"]["step_hours"] == 0.25
    assert side["parameters"]["linke"] == 1.9
    assert side["inputs"]["dem"] == cli.provenance.sha256_file(dem)
    rsun = Path(env["PATH"].split(os.pathsep)[0]) / "rsun"
    assert side["code"]["rsun_sha256"] == cli.provenance.sha256_file(rsun)
    # the same run again resumes (same key): not refused, rsun runs again
    (stub / "rsun-ran").unlink()
    res = shim(["--engine", "gpu", "-O", str(out), str(dem)], env)
    assert res.returncode == 1 and "refusing" not in res.stderr
    assert (stub / "rsun-ran").exists()
    # the Makeflow pipeline refuses the GPU tree
    assert run(["solar", "--dem", str(dem), "--output", str(out)]) == 2
    assert not (out / layout.WORK_MAKEFLOW).exists()
    # another step is refused, and rsun does not run
    (stub / "rsun-ran").unlink()
    step30 = ["--engine", "gpu", "--step-minutes", "30", "-O", str(out), str(dem)]
    res = shim(step30, env)
    assert res.returncode == 2 and "parameters" in res.stderr
    assert not (stub / "rsun-ran").exists()


@pytest.mark.parametrize("writes", ["nothing", "day 1"])
def test_gpu_run_without_every_output_is_not_complete(tmp_path: Path, writes) -> None:
    """F-C-544 follow-up: rsun exiting 0 is not success. ``rsun-cli
    --no-default-features`` computes nothing and exits 0 (INTERFACES, S1); like the
    Makeflow path (check_outcome), the GPU run fails and its sidecar says failed
    unless the 365 daily totals and insolation times and the 24 monthly sums exist."""
    env = gpu_env(tmp_path)
    if writes == "nothing":
        (tmp_path / "gpu-bin" / "rsun").write_text('#!/bin/sh\n: > "$RSUN_RAN"\n')
    dem = tmp_path / "d.tif"
    dem.write_bytes(b"x")
    out = tmp_path / "o"
    res = shim(["--engine", "gpu", "-O", str(out), str(dem)], env)
    assert (tmp_path / "rsun-ran").exists()
    assert res.returncode == 1, res.stderr
    assert "rsun exited 0 but" in res.stderr and "missing" in res.stderr
    assert json.loads((out / layout.PROVENANCE).read_text())["status"] == "failed"


def test_gpu_expected_outputs_are_the_pipeline_layout() -> None:
    want = [layout.daily_total(d) for d in layout.DAYS]
    want += [layout.daily_hours(d) for d in layout.DAYS]
    want += [layout.monthly_total(m) for m in range(1, 13)]
    want += [layout.monthly_hours(m) for m in range(1, 13)]
    assert cli.gpu_expected_outputs() == want
    assert len(want) == 2 * 365 + 24


def test_gpu_engine_refuses_files_of_unknown_origin(tmp_path: Path) -> None:
    out = tmp_path / "o"
    (out / "global" / "daily").mkdir(parents=True)
    (out / "global" / "daily" / "total_sun_day_1.tif").write_text("OLD")
    dem = tmp_path / "d.tif"
    dem.write_bytes(b"x")
    res = shim(["--engine", "gpu", "-O", str(out), str(dem)], gpu_env(tmp_path))
    assert res.returncode == 2
    assert (out / "global" / "daily" / "total_sun_day_1.tif").read_text() == "OLD"
    assert not (tmp_path / "rsun-ran").exists()


@pytest.mark.parametrize(
    ("bad", "message"),
    [
        (["--step-minutes", "0"], "--step-minutes"),
        (["--step-minutes", "900"], "--step-minutes"),
        (["--step-minutes", "nan"], "--step-minutes"),
        (["--linke_value", "0.5"], "--linke"),
        (["--linke_value", "8.5"], "--linke"),
        (["--albedo_value", "1.5"], "--albedo"),
        (["--num_threads", "0"], "at least 1"),
    ],
)
def test_shim_validates_like_the_cli(tmp_path: Path, bad, message) -> None:
    """The GPU engine gets the same ranges as eemt-workflow (step 1-60 minutes,
    Linke [1, 8], albedo [0, 1]); a bad value is refused before rsun runs."""
    bindir = tmp_path / "bin"
    bindir.mkdir()
    rsun = bindir / "rsun"
    rsun.write_text('#!/bin/sh\ntouch "$RSUN_ARGS"\nexit 0\n')
    rsun.chmod(0o755)
    env = dict(
        os.environ,
        PYTHONPATH=str(REPO / "src"),
        PATH=f"{bindir}{os.pathsep}{os.environ['PATH']}",
        RSUN_ARGS=str(tmp_path / "rsun-ran"),
    )
    dem = tmp_path / "d.tif"
    dem.write_bytes(b"x")
    res = shim(["--engine", "gpu", "-O", str(tmp_path / "o"), *bad, str(dem)], env)
    assert res.returncode == 2
    assert message in res.stderr
    assert not (tmp_path / "rsun-ran").exists()


@pytest.mark.parametrize(
    "kwargs",
    [
        {"step_minutes": 0.0},
        {"step_minutes": 900.0},
        {"linke": 0.5},
        {"albedo": -0.1},
    ],
)
def test_gpu_rsun_command_checks_ranges(kwargs) -> None:
    args = {"step_minutes": 15.0, "linke": 1.9, "albedo": 0.2} | kwargs
    with pytest.raises(ValueError):
        cli.gpu_rsun_command("rsun", Path("d.tif"), Path("o"), **args)


@pytest.mark.parametrize(
    ("argv", "expected"),
    [
        ([], "0.25"),
        (["--step-minutes", "3"], "0.05"),
        (["--step-minutes", "60"], "1.0"),
    ],
)
def test_rsun_step_is_hours(stub: Path, dem: Path, argv, expected: str) -> None:
    """F-C-001, F-C-039, F-C-090 (SDR-017 A): minutes are converted once, so the
    default 15 minutes is r.sun step=0.25 in every daily rule."""
    out = stub / "out"
    assert run(["solar", "--dem", str(dem), "--output", str(out), *argv]) == 0
    rules = rsun_rules(parse_makeflow((out / layout.WORK_MAKEFLOW).read_text()))
    assert {option(r.argv, "-s") for r in rules} == {expected}
    params = json.loads((out / layout.PROVENANCE).read_text())["parameters"]
    assert params["step_hours"] == float(expected)


# --- eemt-workflow eemt ------------------------------------------------------------


def daymet_dir(tmp_path: Path, years: list[int]) -> Path:
    d = tmp_path / "daymet in"
    d.mkdir()
    for y in years:
        for v in layout.DAYMET_VARS:
            (d / f"{v}_{y}.nc").write_bytes(f"{v}{y}".encode())
    (d / "elevation.nc").write_bytes(b"elevation")
    return d


def test_every_task_checks_the_managers_code(stub: Path, dem: Path) -> None:
    """F-C-546: every eemt-task rule carries the digest of the code version recorded
    in the sidecar, so a worker running other code refuses the task."""
    from eemt_workflow import provenance

    for workflow, extra in (("solar", []), ("eemt", ["--start-year", "2020"])):
        out = stub / f"out-{workflow}"
        argv = [workflow, "--dem", str(dem), "--output", str(out), *extra]
        if workflow == "eemt":
            argv += [
                "--end-year",
                "2020",
                "--daymet-dir",
                str(daymet_dir(stub, [2020])),
            ]
        assert run(argv) == 0
        side = json.loads((out / layout.PROVENANCE).read_text())
        digest = provenance.code_digest(side["code"])
        rules = parse_makeflow((out / layout.WORK_MAKEFLOW).read_text())
        assert rules
        for r in rules:
            assert r.argv[0] == "eemt-task"
            assert r.argv[2:4] == ["--expect-code", digest], r.argv[:4]


def test_eemt_with_staged_daymet(stub: Path, dem: Path) -> None:
    """F-C-034, F-C-035, F-C-037, F-C-044..F-C-046, F-C-092: the EEMT workflow is
    generated and run in local mode; staged Daymet files replace the downloads."""
    out = stub / "out"
    src = daymet_dir(stub, [2020])
    argv = ["eemt", "--dem", str(dem), "--output", str(out)]
    argv += ["--start-year", "2020", "--end-year", "2020", "--daymet-dir", str(src)]
    assert run(argv) == 0
    assert stub_args(stub)[0] == "--batch-type=local"
    rules = parse_makeflow((out / layout.WORK_MAKEFLOW).read_text())
    tasks = [r.argv[1] for r in rules]
    assert tasks.count("eemt-month") == 12 and "daymet-fetch" not in tasks
    assert tasks.count("rsum") == 24  # 2020 is a leap year
    assert (out / layout.daymet_file("vp", 2020)).read_bytes() == b"vp2020"
    sidecar = json.loads((out / layout.PROVENANCE).read_text())
    assert sidecar["parameters"]["years"] == [2020]
    assert layout.daymet_file("tmax", 2020) in sidecar["inputs"]
    # SDR-046 A reference elevation: staged and hashed like the variables
    assert (out / layout.daymet_elevation()).read_bytes() == b"elevation"
    assert layout.daymet_elevation() in sidecar["inputs"]
    assert {option(r.argv, "-s") for r in rsun_rules(rules)} == {"0.25"}  # F-C-039


def test_eemt_without_daymet_dir_fetches(stub: Path, dem: Path) -> None:
    out = stub / "out"
    argv = ["eemt", "--dem", str(dem), "--output", str(out)]
    assert run(argv + ["--start-year", "2019", "--end-year", "2020"]) == 0
    rules = parse_makeflow((out / layout.WORK_MAKEFLOW).read_text())
    fetches = [r for r in rules if r.argv[1] == "daymet-fetch"]
    assert len(fetches) == 2 and all(r.local for r in fetches)


def test_eemt_fetch_mode_refused_without_cell_elevations(
    stub: Path, dem: Path, monkeypatch, capsys
) -> None:
    """Pipeline note 12 / SDR-046 A: when the Daymet backend for the DEM cannot
    provide elevation.nc, fetch mode is refused at generation time, before any rule
    runs or anything is written."""
    monkeypatch.setattr(
        cli, "daymet_fetch_problem", lambda p: "256 cells ... elevation.nc (SDR-046 A)"
    )
    out = stub / "out"
    argv = ["eemt", "--dem", str(dem), "--output", str(out)]
    assert run(argv + ["--start-year", "2020", "--end-year", "2020"]) == 2
    assert "elevation.nc (SDR-046 A)" in capsys.readouterr().err
    assert not out.exists() and not (stub / "args").exists()
    # staged Daymet files skip the check
    src = daymet_dir(stub, [2020])
    staged = argv + ["--daymet-dir", str(src), "--start-year", "2020"]
    assert run(staged + ["--end-year", "2020"]) == 0


def test_daymet_fetch_problem_follows_the_fetch_plan(monkeypatch) -> None:
    """cli.daymet_fetch_problem projects the DEM like eemt-task daymet-fetch and asks
    eemt_workflow.daymet whether the backend gives elevation.nc (no network)."""
    from eemt_workflow import daymet, task_cli

    def box(win):
        x, y = daymet.cell_centres(win)
        return (x[0] - 400, y[-1] - 400, x[-1] + 400, y[0] + 400)

    small = daymet.Window(5671, 5673, 3984, 3986)  # 3 x 3, + 2-cell buffer = 7 x 7
    monkeypatch.setattr(task_cli, "dem_bbox_lcc", lambda dem: box(small))
    assert cli.daymet_fetch_problem(Path("d.tif")) is None
    big = daymet.Window(5600, 5615, 3950, 3965)  # 16 x 16, + buffer = 20 x 20
    monkeypatch.setattr(task_cli, "dem_bbox_lcc", lambda dem: box(big))
    msg = cli.daymet_fetch_problem(Path("d.tif"))
    assert msg is not None and "400 cells" in msg and "--daymet-dir" in msg


def test_eemt_missing_daymet_file_is_refused(stub: Path, dem: Path, capsys) -> None:
    src = daymet_dir(stub, [2020])
    (src / "vp_2020.nc").unlink()
    out = stub / "out"
    argv = ["eemt", "--dem", str(dem), "--output", str(out), "--daymet-dir", str(src)]
    assert run(argv + ["--start-year", "2020", "--end-year", "2020"]) == 2
    assert "vp_2020.nc" in capsys.readouterr().err
    assert not out.exists()


def test_eemt_missing_daymet_elevation_is_refused(
    stub: Path, dem: Path, capsys
) -> None:
    """drivers.monthly needs daymet/elevation.nc (SDR-046 A); a staged directory
    without it is refused before anything is written."""
    src = daymet_dir(stub, [2020])
    (src / "elevation.nc").unlink()
    out = stub / "out"
    argv = ["eemt", "--dem", str(dem), "--output", str(out), "--daymet-dir", str(src)]
    assert run(argv + ["--start-year", "2020", "--end-year", "2020"]) == 2
    assert "elevation.nc" in capsys.readouterr().err
    assert not out.exists()


def test_eemt_years_are_required_and_ordered() -> None:
    """F-C-089: no silent 1980..today default; Daymet starts in 1980."""
    base = ["eemt", "--dem", "d.tif", "--output", "o"]
    for extra in ([], ["--start-year", "1979", "--end-year", "1980"]):
        with pytest.raises(SystemExit):
            cli.build_parser().parse_args(base + extra)
    with pytest.raises(SystemExit):
        cli.build_parser().parse_args(
            base + ["--start-year", "2021", "--end-year", "2020"]
        )


def test_eemt_shim(monkeypatch: pytest.MonkeyPatch) -> None:
    """F-C-049, F-C-050, F-C-051: eemt/eemt/run-workflow maps onto the CLI."""
    import importlib.machinery
    import importlib.util

    loader = importlib.machinery.SourceFileLoader(
        "eemt_run_workflow", str(REPO / "eemt" / "eemt" / "run-workflow")
    )
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    calls: list[list[str]] = []
    monkeypatch.setattr(module.cli, "main", lambda argv: calls.append(argv) or 0)
    assert module.main(["-s", "2020", "-e", "2020", "../x/mcn_10m.tif"]) == 0
    argv = calls[0]
    assert argv[:5] == ["eemt", "--dem", "../x/mcn_10m.tif", "--output", "eemt_mcn_10m"]
    assert argv[argv.index("--linke") + 1] == "1.9"
    with pytest.raises(SystemExit):
        module.main(["../x/mcn_10m.tif"])  # years required
    with pytest.raises(SystemExit):
        module.main(["-s", "2020", "-e", "2020", "--step", "15", "d.tif"])


# --- GPU engine: layout and monthly sums (F-C-012) -----------------------------------

RSUN_STUB = """#!/usr/bin/env python3
# Stub rsun compute: writes rsun's output tree for days 1-365 (2 x 3 grid):
# glob_rad = day number (NaN at pixel (0, 0) on day 40), insol_time = 1 h.
import sys
from pathlib import Path

import numpy as np
from eemt_workflow import raster

argv = sys.argv[1:]
out = Path(argv[argv.index("--output-dir") + 1])
grid = raster.Grid((500000.0, 10.0, 0.0, 4000000.0, 0.0, -10.0), (2, 3),
                   raster.crs_wkt("EPSG:32613"))
for d in range(1, 366):
    g = np.full((2, 3), float(d))
    if d == 40:
        g[0, 0] = np.nan
    raster.write(out / "global" / "daily" / f"total_sun_day_{d}.tif", g, grid)
    raster.write(out / "insol" / "daily" / f"hours_sun_day_{d}.tif",
                 np.ones((2, 3)), grid)
"""


@pytest.mark.grass
def test_shim_gpu_engine_writes_the_pipeline_layout(tmp_path: Path) -> None:
    """F-C-012: after rsun, the insolation files are in the pipeline layout and the
    twelve monthly sums of the CPU pipeline's (non-leap) month table exist: glob_rad
    Jan = 1 + ... + 31 = 496, May (days 121..151) = 4216, Dec (335..365) = 10850;
    insol_time Feb = 28 h; the NaN of day 40 makes the February sum NaN at (0, 0)."""
    pytest.importorskip("osgeo.gdal")
    from eemt_workflow import raster

    bindir = tmp_path / "bin"
    bindir.mkdir()
    rsun = bindir / "rsun"
    rsun.write_text(RSUN_STUB.replace("#!/usr/bin/env python3", f"#!{sys.executable}"))
    rsun.chmod(0o755)
    env = dict(
        os.environ,
        PYTHONPATH=str(REPO / "src"),
        PATH=f"{bindir}{os.pathsep}{os.environ['PATH']}",
    )
    dem = tmp_path / "d.tif"
    dem.write_bytes(b"x")
    out = tmp_path / "o"
    res = shim(["--engine", "gpu", "-O", str(out), str(dem)], env)
    assert res.returncode == 0, res.stderr
    assert "24 monthly sums" in res.stdout
    assert json.loads((out / layout.PROVENANCE).read_text())["status"] == "complete"
    assert not (out / "insol").exists()
    assert (out / layout.daily_hours(365)).is_file()

    def px(path: str) -> np.ndarray:
        return raster.read(out / path)[0]

    jan, may, dec = (px(layout.monthly_total(m)) for m in (1, 5, 12))
    assert jan[1, 2] == 496.0 and may[0, 1] == sum(range(121, 152)) == 4216.0
    assert dec[1, 1] == sum(range(335, 366)) == 10850.0
    feb = px(layout.monthly_total(2))
    assert np.isnan(feb[0, 0]) and feb[0, 1] == sum(range(32, 60))
    assert px(layout.monthly_hours(2))[1, 0] == 28.0
    want = {layout.monthly_total(m) for m in range(1, 13)}
    want |= {layout.monthly_hours(m) for m in range(1, 13)}
    got = {p.relative_to(out).as_posix() for p in (out / "global/monthly").iterdir()}
    assert got == want


@pytest.mark.grass
def test_gpu_monthly_sums_skip_incomplete_months(tmp_path: Path) -> None:
    pytest.importorskip("osgeo.gdal")
    from eemt_workflow import raster

    grid = raster.Grid(
        (500000.0, 10.0, 0.0, 4000000.0, 0.0, -10.0),
        (1, 2),
        raster.crs_wkt("EPSG:32613"),
    )
    for d in range(1, 60):  # January complete, February missing day 59
        if d != 59:
            raster.write(tmp_path / layout.daily_total(d), np.full((1, 2), 2.0), grid)
    written = cli.gpu_monthly_sums(tmp_path)
    assert written == [tmp_path / layout.monthly_total(1)]
    assert raster.read(written[0])[0].tolist() == [[62.0, 62.0]]


@pytest.mark.grass
def test_gpu_monthly_sums_are_the_core_monthly_sum(tmp_path: Path, monkeypatch) -> None:
    """The sums come from eemt_core.aggregate.monthly_sum (row time.monthly_sum) on the
    non-leap calendar, not from arithmetic in the CLI; row blocks of one cell give the
    same rasters as one block, with distinct per-pixel day values (no row or column
    flip can pass: pixel (r, c) on day d holds d + 1000 r + 100 c)."""
    pytest.importorskip("osgeo.gdal")
    from eemt_core import aggregate
    from eemt_core.calendar import Calendar
    from eemt_workflow import raster

    grid = raster.Grid(
        (500000.0, 10.0, 0.0, 4000000.0, 0.0, -10.0),
        (3, 2),
        raster.crs_wkt("EPSG:32613"),
    )
    r, c = np.mgrid[0:3, 0:2]
    for d in range(1, 32):  # January only
        raster.write(tmp_path / layout.daily_total(d), d + 1000.0 * r + 100.0 * c, grid)
    calls: list[tuple[int, tuple[int, ...], int]] = []
    real = aggregate.monthly_sum

    def spy(calendar, daily, month, axis=0):
        calls.append((int(calendar), np.shape(daily), int(month)))
        return real(calendar, daily, month, axis)

    monkeypatch.setattr(aggregate, "monthly_sum", spy)
    (one,) = cli.gpu_monthly_sums(tmp_path)
    whole = raster.read(one)[0]
    assert calls == [(int(Calendar.NONLEAP), (365, 3, 2), 1)]
    # sum_{d=1}^{31} (d + 1000 r + 100 c) = 496 + 31 (1000 r + 100 c)
    assert whole.tolist() == (496.0 + 31.0 * (1000.0 * r + 100.0 * c)).tolist()
    calls.clear()
    (again,) = cli.gpu_monthly_sums(tmp_path, block_cells=1)
    assert len(calls) == 3 and {k[1] for k in calls} == {(365, 1, 2)}
    assert np.array_equal(raster.read(again)[0], whole)
    with pytest.raises(ValueError):
        cli.gpu_monthly_sums(tmp_path, block_cells=0)


def test_gpu_environment() -> None:
    assert cli.gpu_environment(3)["RAYON_NUM_THREADS"] == "3"
    with pytest.raises(ValueError):
        cli.gpu_environment(0)
