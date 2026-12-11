# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Execution backends of the EEMT web app.

:class:`ExecutionBackend` is the interface the app uses to run one workflow job:
start it, stream its output, wait for its exit status, stop it, remove what is left,
and list the jobs this app instance still has running (orphans after a restart). The
job's status is decided by the app from the exit status alone; output lines are only
logged and scanned for ``::eemt-progress::`` events.

:class:`DockerCliBackend` is the only implementation here. It drives the ``docker``
command line (the web image ships the static Docker CLI and mounts the host socket).
Every container it starts is named ``eemt-job-<job id>`` and labelled with
``org.eemt.managed-by=eemt-web``, ``org.eemt.instance=<instance>`` and
``org.eemt.job-id=<job id>``; listing and clean-up select containers by those labels
only, so containers of other services on the same daemon are never touched. There is
no Docker SDK, raw-socket or simulated fallback: when Docker is unavailable a
job fails.
"""

from __future__ import annotations

import asyncio
import os
import subprocess
from abc import ABC, abstractmethod
from collections.abc import AsyncIterator, Sequence
from dataclasses import dataclass, field
from pathlib import Path

MANAGED_BY = "org.eemt.managed-by"
INSTANCE = "org.eemt.instance"
JOB_ID = "org.eemt.job-id"
WORKFLOWS = ("solar", "eemt")


class BackendError(RuntimeError):
    """The backend could not start or control a job."""


@dataclass(frozen=True)
class JobSpec:
    """Everything a backend needs to start one workflow run.

    ``dem_path`` and ``output_dir`` are absolute paths on the machine whose Docker
    daemon runs the job (compose mounts the data directory at the same absolute path
    inside the web container, so the two agree).
    """

    job_id: str
    workflow: str
    dem_path: Path
    output_dir: Path
    step_minutes: float
    linke: float
    albedo: float
    num_threads: int
    start_year: int | None = None
    end_year: int | None = None

    def __post_init__(self) -> None:
        if self.workflow not in WORKFLOWS:
            raise ValueError(f"unknown workflow {self.workflow!r}")
        if self.workflow == "eemt" and (
            self.start_year is None or self.end_year is None
        ):
            raise ValueError("eemt jobs need start_year and end_year")


@dataclass(frozen=True)
class BackendStatus:
    """``image_present`` is None when the backend cannot check it in advance
    (Kubernetes: the kubelet pulls the image when a job starts)."""

    available: bool
    image: str
    image_present: bool | None
    detail: str = ""
    info: dict[str, str] = field(default_factory=dict)


def container_dem_path(spec: JobSpec) -> str:
    return f"/data/input/{spec.dem_path.name}"


def workflow_command(spec: JobSpec) -> list[str]:
    """The ``eemt-workflow`` command run inside the workflow image for ``spec``.

    The contract is src/eemt_workflow/cli.py (tests/web/test_backend_contract.py
    parses this list with its parser). The time step is passed in minutes as
    ``--step-minutes``; the CLI converts it once to the decimal hours r.sun reads
    (SDR-017). Numbers are written with ``repr`` so they round-trip exactly.
    """
    cmd = [
        "eemt-workflow",
        spec.workflow,
        "--dem",
        container_dem_path(spec),
        "--output",
        "/data/output",
        "--step-minutes",
        repr(float(spec.step_minutes)),
        "--linke",
        repr(float(spec.linke)),
        "--albedo",
        repr(float(spec.albedo)),
        "--num-threads",
        str(spec.num_threads),
        "--job-id",
        spec.job_id,
    ]
    if spec.workflow == "eemt":
        cmd += ["--start-year", str(spec.start_year), "--end-year", str(spec.end_year)]
    return cmd


class ExecutionBackend(ABC):
    """How the web app runs workflow jobs. Blocking methods are called from a
    worker thread (``asyncio.to_thread``); ``follow`` and ``wait`` are async."""

    @abstractmethod
    def status(self) -> BackendStatus:
        """Can jobs run now? Evaluated on every call, never cached."""

    @abstractmethod
    def submit(self, spec: JobSpec) -> None:
        """Start the job; raise :class:`BackendError` if it cannot be started."""

    @abstractmethod
    def follow(self, job_id: str) -> AsyncIterator[str]:
        """Output lines of the job (logs and progress events) until it exits."""

    @abstractmethod
    async def wait(self, job_id: str) -> int:
        """Exit status of the finished job (the job's only success criterion)."""

    @abstractmethod
    def cancel(self, job_id: str) -> bool:
        """Stop the job: True once it is stopped, False if the backend has no such
        job (not created yet, or already removed). Raises BackendError when the
        job may still be running (the stop was refused or could not be sent)."""

    @abstractmethod
    def remove(self, job_id: str) -> None:
        """Delete whatever the finished job left in the backend (container, Job).

        Returns only once nothing of the job can still run or write; raises
        BackendError otherwise (the app retries and keeps the job's results).
        """

    @abstractmethod
    def list_jobs(self) -> list[str]:
        """Ids of the jobs this app instance has in the backend, running or not."""


class DockerCliBackend(ExecutionBackend):
    """Run each job as one detached ``docker run`` of the workflow image."""

    def __init__(
        self,
        image: str,
        *,
        instance: str,
        user: str | None = None,
        memory: str = "8g",
        max_cpus: int | None = None,
        docker: str = "docker",
        timeout: float = 30.0,
    ) -> None:
        self.image = image
        self.instance = instance
        self.user = user or f"{os.getuid()}:{os.getgid()}"
        self.memory = memory
        self.max_cpus = max_cpus or os.cpu_count() or 1
        self.docker = docker
        self.timeout = timeout

    # --- helpers -----------------------------------------------------------------

    @staticmethod
    def container_name(job_id: str) -> str:
        return f"eemt-job-{job_id}"

    def _cli(
        self, *args: str, timeout: float | None = None
    ) -> subprocess.CompletedProcess[str]:
        try:
            return subprocess.run(
                [self.docker, *args],
                capture_output=True,
                text=True,
                timeout=timeout or self.timeout,
                check=False,
            )
        except FileNotFoundError:
            raise BackendError(f"docker CLI not found ({self.docker})") from None
        except subprocess.TimeoutExpired:
            raise BackendError(f"docker {args[0]} timed out") from None

    def run_args(self, spec: JobSpec) -> list[str]:
        """Arguments of ``docker run`` for ``spec`` (without the ``docker`` itself)."""
        cpus = max(1, min(spec.num_threads, self.max_cpus))
        args = [
            "run",
            "--detach",
            # An init process as PID 1 forwards `docker stop`'s SIGTERM to the
            # workflow; a bare PID 1 ignores it and is killed only after --time.
            "--init",
            "--name",
            self.container_name(spec.job_id),
            "--label",
            f"{MANAGED_BY}=eemt-web",
            "--label",
            f"{INSTANCE}={self.instance}",
            "--label",
            f"{JOB_ID}={spec.job_id}",
            "--user",
            self.user,
            "--cpus",
            str(cpus),
            "--memory",
            self.memory,
            "--env",
            "PYTHONUNBUFFERED=1",
            "--mount",
            f"type=bind,src={spec.dem_path},dst={container_dem_path(spec)},readonly",
            "--mount",
            f"type=bind,src={spec.output_dir},dst=/data/output",
            self.image,
        ]
        return args + workflow_command(spec)

    # --- interface ---------------------------------------------------------------

    def status(self) -> BackendStatus:
        try:
            version = self._cli(
                "version", "--format", "{{.Server.Version}}", timeout=10
            )
        except BackendError as exc:
            return BackendStatus(False, self.image, False, str(exc))
        if version.returncode != 0:
            detail = (version.stderr or version.stdout).strip()[:300]
            return BackendStatus(
                False, self.image, False, detail or "docker unavailable"
            )
        image = self._cli(
            "image", "inspect", "--format", "{{.Id}}", self.image, timeout=10
        )
        present = image.returncode == 0
        return BackendStatus(
            True,
            self.image,
            present,
            "" if present else f"image {self.image} not found",
            {"server_version": version.stdout.strip()},
        )

    def submit(self, spec: JobSpec) -> None:
        result = self._cli(*self.run_args(spec), timeout=120)
        if result.returncode != 0:
            raise BackendError(
                f"docker run failed ({result.returncode}): "
                f"{result.stderr.strip()[:500]}"
            )

    async def follow(self, job_id: str) -> AsyncIterator[str]:
        proc = await asyncio.create_subprocess_exec(
            self.docker,
            "logs",
            "--follow",
            self.container_name(job_id),
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.STDOUT,
        )
        assert proc.stdout is not None
        try:
            while line := await proc.stdout.readline():
                yield line.decode("utf-8", errors="replace").rstrip("\r\n")
        finally:
            if proc.returncode is None:
                proc.kill()
            await proc.wait()

    async def wait(self, job_id: str) -> int:
        proc = await asyncio.create_subprocess_exec(
            self.docker,
            "wait",
            self.container_name(job_id),
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        out, err = await proc.communicate()
        if proc.returncode != 0:
            raise BackendError(
                f"docker wait failed: {err.decode(errors='replace')[:300]}"
            )
        return int(out.decode().strip().splitlines()[-1])

    def cancel(self, job_id: str) -> bool:
        result = self._cli(
            "stop", "--time", "10", self.container_name(job_id), timeout=60
        )
        if result.returncode == 0:
            return True
        if "no such container" in result.stderr.lower():
            return False
        raise BackendError(
            f"docker stop failed ({result.returncode}): {result.stderr.strip()[:300]}"
        )

    def remove(self, job_id: str) -> None:
        """``docker rm --force``; BackendError unless the container is gone."""
        result = self._cli("rm", "--force", self.container_name(job_id))
        if result.returncode == 0 or "no such container" in result.stderr.lower():
            return
        raise BackendError(
            f"docker rm failed ({result.returncode}): {result.stderr.strip()[:300]}"
        )

    def list_jobs(self) -> list[str]:
        result = self._cli(
            "ps",
            "--all",
            "--filter",
            f"label={MANAGED_BY}=eemt-web",
            "--filter",
            f"label={INSTANCE}={self.instance}",
            "--format",
            '{{.Label "' + JOB_ID + '"}}',
        )
        if result.returncode != 0:
            raise BackendError(f"docker ps failed: {result.stderr.strip()[:300]}")
        return [line for line in result.stdout.split() if line]


def instance_id(db_path: Path) -> str:
    """Stable label value for one app instance: derived from its database path."""
    import hashlib

    return hashlib.sha256(str(db_path.resolve()).encode()).hexdigest()[:16]


def docker_backend(
    image: str,
    db_path: Path,
    *,
    user: str | None = None,
    memory: str = "8g",
    docker: str = "docker",
) -> DockerCliBackend:
    return DockerCliBackend(
        image, instance=instance_id(db_path), user=user, memory=memory, docker=docker
    )


__all__: Sequence[str] = (
    "BackendError",
    "BackendStatus",
    "DockerCliBackend",
    "ExecutionBackend",
    "JobSpec",
    "docker_backend",
    "instance_id",
    "workflow_command",
)
