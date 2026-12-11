# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""DockerCliBackend against a stub ``docker`` executable (no daemon)."""

from __future__ import annotations

import asyncio
from pathlib import Path

import pytest
from fakes import stub_calls, write_stub_docker
from web_helpers import WEB

pytestmark = pytest.mark.web

JOB = "0123456789abcdef0123456789abcdef"


@pytest.fixture
def stub(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    d = write_stub_docker(tmp_path / "stub")
    monkeypatch.setenv("STUB_DOCKER_DIR", str(d))
    return d


def make_backend(stub: Path, **kw):
    from containers.workflow_manager import DockerCliBackend

    kw.setdefault("instance", "inst1")
    kw.setdefault("user", "1234:5678")
    return DockerCliBackend("eemt:3.0.0", docker=str(stub / "bin" / "docker"), **kw)


def spec(tmp_path: Path, **kw):
    from containers.workflow_manager import JobSpec

    values = dict(
        job_id=JOB,
        workflow="solar",
        dem_path=tmp_path / "uploads" / f"{'a' * 32}.tif",
        output_dir=tmp_path / "results" / JOB,
        step_minutes=15.0,
        linke=3.0,
        albedo=0.2,
        num_threads=4,
    )
    values.update(kw)
    return JobSpec(**values)


def test_run_args(stub: Path, tmp_path: Path) -> None:
    """F-C-313, F-C-329, F-C-326: --user, clamped --cpus, labels, exact image."""
    b = make_backend(stub, max_cpus=2)
    args = b.run_args(spec(tmp_path, num_threads=64))
    assert args[:2] == ["run", "--detach"]
    assert args[args.index("--name") + 1] == f"eemt-job-{JOB}"
    assert args[args.index("--user") + 1] == "1234:5678"
    assert args[args.index("--cpus") + 1] == "2"
    labels = [args[i + 1] for i, a in enumerate(args) if a == "--label"]
    assert labels == [
        "org.eemt.managed-by=eemt-web",
        "org.eemt.instance=inst1",
        f"org.eemt.job-id={JOB}",
    ]
    mounts = [args[i + 1] for i, a in enumerate(args) if a == "--mount"]
    assert mounts[0].endswith(f"dst=/data/input/{'a' * 32}.tif,readonly")
    assert "eemt:3.0.0" in args
    assert "--rm" not in args  # the exit status must survive until `docker wait`


def test_status_is_checked_on_every_call(stub: Path) -> None:
    """F-C-325: availability is not frozen at construction; F-C-326 exact image."""
    b = make_backend(stub)
    (stub / "version_rc").write_text("1")
    first = b.status()
    (stub / "version_rc").write_text("0")
    (stub / "image_rc").write_text("1")
    second = b.status()
    (stub / "image_rc").write_text("0")
    third = b.status()
    assert not first.available
    assert second.available and not second.image_present
    assert third.available and third.image_present
    inspect = [c for c in stub_calls(stub) if c[:2] == ["image", "inspect"]]
    assert all(c[-1] == "eemt:3.0.0" for c in inspect)


def test_missing_docker_cli_is_reported(tmp_path: Path) -> None:
    from containers.workflow_manager import BackendError, DockerCliBackend

    b = DockerCliBackend("eemt:3.0.0", instance="i", docker=str(tmp_path / "nope"))
    assert not b.status().available
    with pytest.raises(BackendError):
        b.submit(spec(tmp_path))


def test_submit_follow_wait_remove(stub: Path, tmp_path: Path) -> None:
    b = make_backend(stub)
    (stub / "logs.txt").write_text('a\n::eemt-progress:: {"done": 1, "total": 2}\nb\n')
    (stub / "exit_code").write_text("3\n")
    b.submit(spec(tmp_path))

    async def run():
        lines = [line async for line in b.follow(JOB)]
        return lines, await b.wait(JOB)

    lines, code = asyncio.run(run())
    assert lines == ["a", '::eemt-progress:: {"done": 1, "total": 2}', "b"]
    assert code == 3
    b.remove(JOB)
    calls = stub_calls(stub)
    assert calls[-1] == ["rm", "--force", f"eemt-job-{JOB}"]


def test_remove_reports_a_failed_docker_rm(stub: Path) -> None:
    """F-C-553: the app marks a job's container gone once remove() returns, so
    a `docker rm --force` that failed (daemon unreachable, removal refused)
    must raise; only "No such container" means it is already gone."""
    from containers.workflow_manager import BackendError

    b = make_backend(stub)
    (stub / "rm_rc").write_text("1")
    (stub / "rm_stderr").write_text("Cannot connect to the Docker daemon\n")
    with pytest.raises(BackendError, match="docker rm failed"):
        b.remove(JOB)
    (stub / "rm_stderr").write_text(f"Error: No such container: eemt-job-{JOB}\n")
    b.remove(JOB)  # already gone


def test_failed_docker_run_raises(stub: Path, tmp_path: Path) -> None:
    from containers.workflow_manager import BackendError

    (stub / "run_rc").write_text("125")
    with pytest.raises(BackendError):
        make_backend(stub).submit(spec(tmp_path))


def test_list_jobs_selects_by_eemt_labels_only(stub: Path) -> None:
    """Restart clean-up must never see other containers on a shared daemon."""
    (stub / "ps.txt").write_text(f"{JOB}\n")
    assert make_backend(stub).list_jobs() == [JOB]
    (call,) = [c for c in stub_calls(stub) if c[0] == "ps"]
    filters = [call[i + 1] for i, a in enumerate(call) if a == "--filter"]
    assert filters == [
        "label=org.eemt.managed-by=eemt-web",
        "label=org.eemt.instance=inst1",
    ]


def test_no_docker_sdk_socket_or_mock_paths() -> None:
    """F-C-294, F-C-320, F-C-321, F-C-322: the Docker CLI is the only path."""
    source = (WEB / "containers" / "workflow_manager.py").read_text()
    for needle in ("import docker", "import requests", "docker.sock", "mock"):
        assert needle not in source, needle


def test_instance_id_is_stable_per_database(tmp_path: Path) -> None:
    from containers.workflow_manager import instance_id

    a = instance_id(tmp_path / "a" / "jobs.db")
    assert a == instance_id(tmp_path / "a" / "jobs.db")
    assert a != instance_id(tmp_path / "b" / "jobs.db")
