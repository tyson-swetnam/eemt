# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Test doubles: an in-memory execution backend and a stub ``docker`` executable."""

from __future__ import annotations

import asyncio
import json
import sys
import threading
from collections.abc import AsyncIterator, Sequence
from pathlib import Path

from containers.workflow_manager import (
    BackendError,
    BackendStatus,
    ExecutionBackend,
    JobSpec,
)


class FakeBackend(ExecutionBackend):
    """Runs nothing. Each job prints ``lines`` and exits with ``exit_code``.

    With ``hold=True`` a job keeps running after its lines until ``release`` is set
    or it is cancelled (exit status 143, as ``docker stop`` gives).
    """

    def __init__(
        self,
        lines: Sequence[str] = (),
        exit_code: int = 0,
        *,
        available: bool = True,
        image: str = "eemt:test",
        fail_submit: str | None = None,
        hold: bool = False,
    ) -> None:
        self.lines = list(lines)
        self.exit_code = exit_code
        self.available = available
        self.image = image
        self.fail_submit = fail_submit
        self.release = threading.Event()
        if not hold:
            self.release.set()
        self.submitted: list[JobSpec] = []
        self.running: set[str] = set()
        self.stopped: set[str] = set()
        self.removed: list[str] = []
        self.orphans: set[str] = set()
        self.status_calls = 0

    def status(self) -> BackendStatus:
        self.status_calls += 1
        return BackendStatus(self.available, self.image, self.available)

    def submit(self, spec: JobSpec) -> None:
        if self.fail_submit:
            raise BackendError(self.fail_submit)
        self.submitted.append(spec)
        self.running.add(spec.job_id)

    async def follow(self, job_id: str) -> AsyncIterator[str]:
        for line in self.lines:
            yield line
        while not self.release.is_set() and job_id not in self.stopped:
            await asyncio.sleep(0.01)

    async def wait(self, job_id: str) -> int:
        return 143 if job_id in self.stopped else self.exit_code

    def cancel(self, job_id: str) -> bool:
        if job_id in self.running or job_id in self.orphans:
            self.stopped.add(job_id)
            return True
        return False

    def remove(self, job_id: str) -> None:
        self.removed.append(job_id)
        self.running.discard(job_id)
        self.orphans.discard(job_id)

    def list_jobs(self) -> list[str]:
        return sorted(self.running | self.orphans)


STUB = r'''#!{python}
"""Stub docker CLI: records argv, answers from files in $STUB_DOCKER_DIR."""
import json, os, sys
from pathlib import Path

d = Path(os.environ["STUB_DOCKER_DIR"])
args = sys.argv[1:]
with (d / "calls.jsonl").open("a") as fh:
    fh.write(json.dumps(args) + "\n")

def read(name, default=""):
    p = d / name
    return p.read_text() if p.exists() else default

cmd = args[0] if args else ""
if cmd == "version":
    rc = int(read("version_rc", "0"))
    if rc == 0:
        print("27.5.1")
    else:
        print("Cannot connect to the Docker daemon", file=sys.stderr)
    sys.exit(rc)
if cmd == "image":
    sys.exit(int(read("image_rc", "0")))
if cmd == "run":
    sys.exit(int(read("run_rc", "0")))
if cmd == "logs":
    sys.stdout.write(read("logs.txt"))
    sys.exit(0)
if cmd == "wait":
    print(read("exit_code", "0").strip())
    sys.exit(0)
if cmd in ("stop", "rm"):
    sys.stderr.write(read(cmd + "_stderr"))
    sys.exit(int(read(cmd + "_rc", "0")))
if cmd == "ps":
    sys.stdout.write(read("ps.txt"))
    sys.exit(0)
sys.exit(0)
'''


def write_stub_docker(directory: Path) -> Path:
    """Create ``directory/bin/docker``; returns the state directory to configure."""
    bindir = directory / "bin"
    bindir.mkdir(parents=True)
    exe = bindir / "docker"
    exe.write_text(STUB.replace("{python}", sys.executable))
    exe.chmod(0o755)
    return directory


def stub_calls(directory: Path) -> list[list[str]]:
    path = directory / "calls.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines()]
