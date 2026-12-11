# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""A small fake of the Kubernetes API, served over HTTP on 127.0.0.1.

It implements only what ``KubernetesJobBackend`` calls: create/get/list/delete Jobs
in one namespace, list pods by label selector, and the pod log endpoint with
``follow``/``timestamps``/``sinceTime`` (streamed with chunked encoding, as the API
server does). Each created Job gets one pod whose state follows :class:`Script`.
Every request is recorded with its method, path, query, headers and JSON body.
"""

from __future__ import annotations

import json
import threading
from dataclasses import dataclass, field
from datetime import UTC, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import parse_qs, urlsplit

BASE_TIME = datetime(2026, 12, 1, 12, 0, 0, tzinfo=UTC)


def stamp(i: int) -> str:
    """RFC3339Nano time of log line ``i`` (lines 0.25 s apart)."""
    t = BASE_TIME + timedelta(milliseconds=250 * i)
    return t.strftime("%Y-%m-%dT%H:%M:%S.") + f"{t.microsecond * 1000:09d}Z"


@dataclass
class Script:
    """What the pod of the next Job does."""

    lines: list[str] = field(default_factory=list)
    exit_code: int = 0
    # Keep the container running (after its lines) until `release` is set.
    hold: bool = False
    # Container waiting with this reason (e.g. ImagePullBackOff) forever.
    waiting_reason: str | None = None
    # Pod stays Pending and unscheduled.
    unschedulable: bool = False
    # No pod is ever created for the Job.
    no_pod: bool = False
    # The first log request drops the connection after this many lines.
    drop_after: int | None = None


@dataclass
class Recorded:
    method: str
    path: str
    query: dict[str, str]
    headers: dict[str, str]
    body: Any


class FakeKubernetes:
    def __init__(self, namespace: str = "eemt") -> None:
        self.namespace = namespace
        self.script = Script()
        self.release = threading.Event()
        self.jobs: dict[str, dict[str, Any]] = {}
        self.pods: dict[str, dict[str, Any]] = {}
        self.pod_scripts: dict[str, Script] = {}
        self.requests: list[Recorded] = []
        # (method, path prefix) -> status code returned instead of the real answer.
        self.fail: dict[tuple[str, str], int] = {}
        self.log_requests = 0
        # True: deleting a Job leaves its pods terminating (with a
        # deletionTimestamp, their container still running) until
        # end_termination() is called, as the kubelet does during
        # terminationGracePeriodSeconds. False: pods vanish with the Job.
        self.graceful = False
        # True: every log request fails with 503 (kubelet unreachable).
        self.fail_logs = False
        self.lock = threading.Lock()
        fake = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, *args: Any) -> None:
                pass

            def _handle(self) -> None:
                fake._dispatch(self)

            do_GET = do_POST = do_DELETE = _handle

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.server.daemon_threads = True
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    @property
    def url(self) -> str:
        host, port = self.server.server_address[:2]
        return f"http://{host}:{port}"

    def __enter__(self) -> FakeKubernetes:
        self.thread.start()
        return self

    def __exit__(self, *exc: object) -> None:
        self.release.set()
        self.server.shutdown()
        self.server.server_close()

    # --- helpers for tests ----------------------------------------------------

    def calls(self, method: str, contains: str = "") -> list[Recorded]:
        return [r for r in self.requests if r.method == method and contains in r.path]

    def add_job(self, name: str, labels: dict[str, str]) -> None:
        """A Job created by someone else (no pod)."""
        self.jobs[name] = {"metadata": {"name": name, "labels": labels}, "status": {}}

    def end_termination(self) -> None:
        """The kubelet has stopped every terminating pod: they are gone."""
        with self.lock:
            for pod in [
                p for p, v in self.pods.items() if "deletionTimestamp" in v["metadata"]
            ]:
                del self.pods[pod]

    # --- pod state ------------------------------------------------------------

    def _pod_view(self, name: str) -> dict[str, Any]:
        pod = json.loads(json.dumps(self.pods[name]))
        script = self.pod_scripts[name]
        status: dict[str, Any]
        if script.unschedulable:
            status = {
                "phase": "Pending",
                "conditions": [
                    {
                        "type": "PodScheduled",
                        "status": "False",
                        "reason": "Unschedulable",
                        "message": "0/1 nodes are available: 1 Insufficient cpu.",
                    }
                ],
            }
        elif script.waiting_reason:
            status = {
                "phase": "Pending",
                "containerStatuses": [
                    {
                        "name": "workflow",
                        "state": {
                            "waiting": {
                                "reason": script.waiting_reason,
                                "message": 'Back-off pulling image "eemt:9.9.9"',
                            }
                        },
                    }
                ],
            }
        elif script.hold and not self.release.is_set():
            status = {
                "phase": "Running",
                "containerStatuses": [
                    {"name": "workflow", "state": {"running": {"startedAt": "x"}}}
                ],
            }
        else:
            status = {
                "phase": "Succeeded" if script.exit_code == 0 else "Failed",
                "containerStatuses": [
                    {
                        "name": "workflow",
                        "state": {
                            "terminated": {
                                "exitCode": script.exit_code,
                                "reason": "Completed"
                                if script.exit_code == 0
                                else "Error",
                            }
                        },
                    }
                ],
            }
        pod["status"] = status
        return pod

    @staticmethod
    def _matches(labels: dict[str, str], selector: str) -> bool:
        for term in filter(None, selector.split(",")):
            key, _, value = term.partition("=")
            if labels.get(key) != value:
                return False
        return True

    # --- HTTP -----------------------------------------------------------------

    def _send_json(self, h: BaseHTTPRequestHandler, code: int, obj: Any) -> None:
        data = json.dumps(obj).encode()
        h.send_response(code)
        h.send_header("Content-Type", "application/json")
        h.send_header("Content-Length", str(len(data)))
        h.end_headers()
        h.wfile.write(data)

    def _status(self, h: BaseHTTPRequestHandler, code: int, message: str) -> None:
        self._send_json(
            h,
            code,
            {"kind": "Status", "status": "Failure", "code": code, "message": message},
        )

    def _dispatch(self, h: BaseHTTPRequestHandler) -> None:
        parts = urlsplit(h.path)
        query = {k: v[-1] for k, v in parse_qs(parts.query).items()}
        length = int(h.headers.get("Content-Length") or 0)
        raw = h.rfile.read(length) if length else b""
        body = json.loads(raw) if raw else None
        path = parts.path
        with self.lock:
            self.requests.append(
                Recorded(h.command, path, query, dict(h.headers.items()), body)
            )
            for (method, prefix), code in self.fail.items():
                if method == h.command and path.startswith(prefix):
                    self._status(h, code, f"injected failure {code}")
                    return
        ns = self.namespace
        jobs = f"/apis/batch/v1/namespaces/{ns}/jobs"
        pods = f"/api/v1/namespaces/{ns}/pods"
        if path == jobs and h.command == "POST":
            self._create_job(h, body)
        elif path == jobs and h.command == "GET":
            with self.lock:
                items = [
                    j
                    for j in self.jobs.values()
                    if self._matches(
                        j["metadata"].get("labels", {}), query.get("labelSelector", "")
                    )
                ]
            self._send_json(h, 200, {"kind": "JobList", "items": items})
        elif path.startswith(jobs + "/"):
            name = path[len(jobs) + 1 :]
            with self.lock:
                job = self.jobs.get(name)
                if h.command == "DELETE" and job is not None:
                    del self.jobs[name]
                    for pod in [
                        p
                        for p, v in self.pods.items()
                        if v["metadata"]["labels"].get("job-name") == name
                    ]:
                        if self.graceful:
                            self.pods[pod]["metadata"]["deletionTimestamp"] = (
                                "2026-12-01T12:05:00Z"
                            )
                        else:
                            del self.pods[pod]
            if job is None:
                self._status(h, 404, f'jobs.batch "{name}" not found')
            elif h.command == "DELETE":
                self._send_json(h, 200, {"kind": "Status", "status": "Success"})
            else:
                self._send_json(h, 200, job)
        elif path == pods and h.command == "GET":
            with self.lock:
                items = [
                    self._pod_view(p)
                    for p, v in self.pods.items()
                    if self._matches(
                        v["metadata"]["labels"], query.get("labelSelector", "")
                    )
                ]
            self._send_json(h, 200, {"kind": "PodList", "items": items})
        elif path.startswith(pods + "/") and path.endswith("/log"):
            self._log(h, path[len(pods) + 1 : -len("/log")], query)
        else:
            self._status(h, 404, "not found")

    def _create_job(self, h: BaseHTTPRequestHandler, job: dict[str, Any]) -> None:
        name = job["metadata"]["name"]
        with self.lock:
            if name in self.jobs:
                self._status(h, 409, f'jobs.batch "{name}" already exists')
                return
            job = json.loads(json.dumps(job))
            job["status"] = {}
            self.jobs[name] = job
            script = self.script
            if script.no_pod:
                job["status"] = {
                    "conditions": [
                        {
                            "type": "Failed",
                            "status": "True",
                            "reason": "BackoffLimitExceeded",
                            "message": "Job has reached the specified backoff limit",
                        }
                    ]
                }
            else:
                pod = f"{name}-x7k2p"
                labels = dict(job["spec"]["template"]["metadata"]["labels"])
                labels["job-name"] = name
                self.pods[pod] = {
                    "metadata": {
                        "name": pod,
                        "labels": labels,
                        "creationTimestamp": "2026-12-01T12:00:00Z",
                    },
                    "spec": job["spec"]["template"]["spec"],
                }
                self.pod_scripts[pod] = script
        self._send_json(h, 201, job)

    def _log(self, h: BaseHTTPRequestHandler, pod: str, query: dict[str, str]) -> None:
        with self.lock:
            script = self.pod_scripts.get(pod)
            exists = pod in self.pods
            self.log_requests += 1
            first = self.log_requests == 1
        if self.fail_logs:
            self._status(h, 503, "kubelet unreachable")
            return
        if script is None or not exists:
            self._status(h, 404, f'pods "{pod}" not found')
            return
        h.send_response(200)
        h.send_header("Content-Type", "text/plain")
        h.send_header("Transfer-Encoding", "chunked")
        h.end_headers()

        def chunk(data: bytes) -> None:
            h.wfile.write(f"{len(data):x}\r\n".encode() + data + b"\r\n")
            h.wfile.flush()

        since = query.get("sinceTime")
        timestamps = query.get("timestamps") == "true"
        sent = 0
        for i, line in enumerate(script.lines):
            if since is not None and stamp(i)[:19] + "Z" < since:
                continue
            prefix = f"{stamp(i)} " if timestamps else ""
            chunk((prefix + line + "\n").encode())
            sent += 1
            if first and script.drop_after is not None and sent >= script.drop_after:
                h.close_connection = True
                h.wfile.flush()
                h.connection.shutdown(2)  # drop without the final chunk
                return
        while script.hold and not self.release.is_set():
            with self.lock:
                if pod not in self.pods or self.fail_logs:
                    break  # gone, or the open stream drops with the kubelet
            self.release.wait(0.01)
        chunk(b"")
