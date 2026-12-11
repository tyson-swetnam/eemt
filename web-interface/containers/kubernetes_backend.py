# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Kubernetes execution backend: one ``batch/v1`` Job per workflow run.

The web pod talks to the Kubernetes API of its own cluster with plain HTTPS calls
(``requests``): the service-account token is read from its file on every request
(bound tokens are rotated by the kubelet) and the API server's certificate is checked
against the service-account CA. The Helm chart (docker/kubernetes/helm/eemt) grants
the web pod's service account exactly what this module uses, in its own namespace:
``jobs`` (create, get, list, delete), ``pods`` (list) and ``pods/log`` (get).

A job's DEM and output directory live on the shared PersistentVolumeClaim that the
web pod mounts at ``EEMT_DATA_DIR``. The Job pod mounts the same claim twice, with
``subPath``: the uploaded DEM read-only at ``/data/input/<file>`` and the job's result
directory at ``/data/output``, then runs the same ``eemt-workflow`` command as the
Docker backend (:func:`containers.workflow_manager.workflow_command`).

Status comes only from the exit code of the Job pod's ``workflow`` container. A pod
that cannot start (image pull failure, invalid configuration, not scheduled within
the start timeout) fails the job with the reason Kubernetes gives. Cancel deletes the
Job with ``propagationPolicy: Background``, which deletes its pod: the kubelet sends
SIGTERM, which reaches the workflow because the pod shares its process namespace (the
pause container is PID 1, as ``docker run --init`` gives the Docker backend).

Environment (read by :meth:`KubernetesConfig.from_env`; default in brackets):

- ``EEMT_K8S_PVC``: claim mounted at ``EEMT_DATA_DIR`` in the web pod [required]
- ``EEMT_K8S_NAMESPACE``: namespace of the Jobs [the service account's namespace]
- ``EEMT_K8S_NODE_NAME``: pin Job pods to this node (a ReadWriteOnce claim can only
  be used by pods on the node that has it attached) [unset: any node]
- ``EEMT_K8S_MAX_CPUS``: largest CPU request/limit of a Job pod [4]
- ``EEMT_K8S_JOB_TTL_SECONDS``: ``ttlSecondsAfterFinished`` of a Job [3600]
- ``EEMT_K8S_IMAGE_PULL_POLICY``: ``imagePullPolicy`` of the workflow container
  [IfNotPresent]
- ``EEMT_K8S_START_TIMEOUT_SECONDS``: how long a Job pod may stay unstarted [900]
- ``EEMT_K8S_IMAGE_PULL_SECRETS``: comma-separated names of image pull Secrets of
  Job pods (the chart's ``image.pullSecrets``) [none]
- ``EEMT_K8S_TOLERATIONS``: JSON list, ``tolerations`` of Job pods [none]
- ``EEMT_K8S_NODE_SELECTOR``: JSON object, ``nodeSelector`` of Job pods [none]
- ``EEMT_K8S_AFFINITY``: JSON object, ``affinity`` of Job pods; with
  ``EEMT_K8S_NODE_NAME`` the node pin is added to every required node term [none]
- ``EEMT_K8S_FS_GROUP``: ``fsGroup`` of Job pods (the web pod's) [unset]
- ``EEMT_JOB_MEMORY``, ``EEMT_CONTAINER_USER``, ``EEMT_WORKFLOW_IMAGE``,
  ``EEMT_DATA_DIR`` as for the Docker backend (settings.py).
"""

from __future__ import annotations

import asyncio
import copy
import hashlib
import ipaddress
import json
import os
import re
import threading
import time
from collections.abc import AsyncIterator, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import requests

from containers.workflow_manager import (
    BackendError,
    BackendStatus,
    ExecutionBackend,
    JobSpec,
    container_dem_path,
    workflow_command,
)

SERVICE_ACCOUNT_DIR = Path("/var/run/secrets/kubernetes.io/serviceaccount")
CONTAINER = "workflow"
PART_OF = "app.kubernetes.io/part-of"
COMPONENT = "app.kubernetes.io/component"
MANAGED_BY = "app.kubernetes.io/managed-by"
INSTANCE = "org.eemt/instance"
JOB_ID = "org.eemt/job-id"
PULL_POLICIES = ("Always", "IfNotPresent", "Never")
# Waiting reasons after which the container will not start without a change to the
# Job (ErrImagePull alone is retried by the kubelet and becomes ImagePullBackOff).
FATAL_WAITING = frozenset(
    {
        "ImagePullBackOff",
        "InvalidImageName",
        "ErrImageNeverPull",
        "CreateContainerConfigError",
        "CreateContainerError",
        "RunContainerError",
    }
)
# Consecutive failed API calls tolerated while a job is followed.
API_RETRIES = 5
# A log stream idle this long is reopened (the workflow may be silent for a while).
LOG_READ_TIMEOUT = 300.0
_DOCKER_MEMORY = re.compile(r"^(\d+)([bkmg]?)$", re.IGNORECASE)
_K8S_QUANTITY = re.compile(r"^\d+(\.\d+)?(Ki|Mi|Gi|Ti|Pi|Ei|k|M|G|T|P|E)?$")
# A Secret name (DNS subdomain).
_SECRET_NAME = re.compile(r"^[a-z0-9]([-a-z0-9.]{0,251}[a-z0-9])?$")


def memory_quantity(value: str) -> str:
    """A Kubernetes memory quantity from ``EEMT_JOB_MEMORY``.

    The Docker backend's ``docker run --memory`` form (``8g``, ``8G``, ``512m``:
    binary units) is converted (``8Gi``, ``512Mi``); any other Kubernetes quantity
    (``8Gi``, ``1.5Gi``) is kept as given.
    """
    value = value.strip()
    m = _DOCKER_MEMORY.match(value)
    if m:  # first, so that "64k" means KiB as it does for docker
        unit = {"": "", "b": "", "k": "Ki", "m": "Mi", "g": "Gi"}[m.group(2).lower()]
        return m.group(1) + unit
    if _K8S_QUANTITY.match(value):
        return value
    raise BackendError(f"EEMT_JOB_MEMORY is not a memory size: {value!r}")


def _run_as(user: str | None) -> tuple[int, int]:
    if user:
        uid, _, gid = user.partition(":")
        try:
            return int(uid), int(gid or uid)
        except ValueError:
            raise BackendError(
                f"EEMT_CONTAINER_USER must be numeric uid[:gid], got {user!r}"
            ) from None
    return os.getuid(), os.getgid()


def _int_env(env: Mapping[str, str], name: str, default: int, low: int) -> int:
    raw = env.get(name) or str(default)
    try:
        value = int(raw)
    except ValueError:
        raise BackendError(f"{name} must be an integer, got {raw!r}") from None
    if value < low:
        raise BackendError(f"{name} must be >= {low}, got {value}")
    return value


def _json_env(env: Mapping[str, str], name: str, kind: type) -> Any:
    """A JSON value of type ``kind`` (list or dict) from ``name``; empty if unset."""
    raw = (env.get(name) or "").strip()
    if not raw:
        return kind()
    try:
        value = json.loads(raw)
    except ValueError as exc:
        raise BackendError(f"{name} is not valid JSON: {exc}") from None
    if not isinstance(value, kind):
        raise BackendError(f"{name} must be a JSON {kind.__name__}")
    return value


def _tolerations(env: Mapping[str, str]) -> tuple[dict[str, Any], ...]:
    value = _json_env(env, "EEMT_K8S_TOLERATIONS", list)
    if not all(isinstance(t, dict) for t in value):
        raise BackendError("EEMT_K8S_TOLERATIONS must be a JSON list of objects")
    return tuple(value)


def _node_selector(env: Mapping[str, str]) -> dict[str, str]:
    value = _json_env(env, "EEMT_K8S_NODE_SELECTOR", dict)
    if not all(isinstance(v, str) for v in value.values()):
        raise BackendError("EEMT_K8S_NODE_SELECTOR values must be strings")
    return value


def _pull_secrets(env: Mapping[str, str]) -> tuple[str, ...]:
    names = tuple(
        n.strip() for n in (env.get("EEMT_K8S_IMAGE_PULL_SECRETS") or "").split(",")
    )
    names = tuple(n for n in names if n)
    for n in names:
        if not _SECRET_NAME.match(n):
            raise BackendError(
                f"EEMT_K8S_IMAGE_PULL_SECRETS: {n!r} is not a Secret name"
            )
    return names


def _optional_int_env(env: Mapping[str, str], name: str) -> int | None:
    raw = (env.get(name) or "").strip()
    if not raw:
        return None
    return _int_env(env, name, 1, 1)


def _api_server(env: Mapping[str, str]) -> str:
    host = env.get("KUBERNETES_SERVICE_HOST")
    port = env.get("KUBERNETES_SERVICE_PORT") or "443"
    if not host:
        raise BackendError(
            "not running in a Kubernetes pod (KUBERNETES_SERVICE_HOST is unset)"
        )
    try:
        if ipaddress.ip_address(host).version == 6:
            host = f"[{host}]"
    except ValueError:
        pass  # a host name
    return f"https://{host}:{port}"


@dataclass(frozen=True)
class KubernetesConfig:
    """Where and how Job pods are created. Build with :meth:`from_env` in a pod."""

    api_server: str
    namespace: str
    token_file: Path | None
    ca_file: Path | None
    pvc: str
    data_dir: Path
    run_as_user: int
    run_as_group: int
    memory: str = "8Gi"
    max_cpus: int = 4
    ttl_seconds: int = 3600
    image_pull_policy: str = "IfNotPresent"
    node_name: str | None = None
    start_timeout: float = 900.0
    poll_interval: float = 2.0
    # Job pods pull the workflow image with these Secrets and are scheduled with
    # these settings (the chart passes image.pullSecrets, web.tolerations plus
    # jobs.tolerations, jobs.nodeSelector and jobs.affinity).
    image_pull_secrets: tuple[str, ...] = ()
    tolerations: Sequence[Mapping[str, Any]] = ()
    node_selector: Mapping[str, str] = field(default_factory=dict)
    affinity: Mapping[str, Any] = field(default_factory=dict)
    fs_group: int | None = None

    def __post_init__(self) -> None:
        if self.run_as_user == 0:
            raise BackendError(
                "refusing to run workflow pods as root (EEMT_CONTAINER_USER or the "
                "web process's uid is 0)"
            )
        if self.image_pull_policy not in PULL_POLICIES:
            raise BackendError(
                f"EEMT_K8S_IMAGE_PULL_POLICY must be one of {PULL_POLICIES}"
            )
        if not self.pvc:
            raise BackendError("EEMT_K8S_PVC (the shared data claim) is required")
        if not self.namespace:
            raise BackendError("no Kubernetes namespace (set EEMT_K8S_NAMESPACE)")

    @classmethod
    def from_env(
        cls,
        data_dir: Path,
        *,
        memory: str,
        container_user: str | None,
        env: Mapping[str, str] | None = None,
        sa_dir: Path = SERVICE_ACCOUNT_DIR,
    ) -> KubernetesConfig:
        env = os.environ if env is None else env
        namespace = env.get("EEMT_K8S_NAMESPACE") or ""
        if not namespace and (sa_dir / "namespace").is_file():
            namespace = (sa_dir / "namespace").read_text().strip()
        uid, gid = _run_as(container_user)
        return cls(
            api_server=_api_server(env),
            namespace=namespace,
            token_file=sa_dir / "token",
            ca_file=sa_dir / "ca.crt",
            pvc=env.get("EEMT_K8S_PVC") or "",
            data_dir=data_dir,
            run_as_user=uid,
            run_as_group=gid,
            memory=memory_quantity(memory),
            max_cpus=_int_env(env, "EEMT_K8S_MAX_CPUS", 4, 1),
            ttl_seconds=_int_env(env, "EEMT_K8S_JOB_TTL_SECONDS", 3600, 0),
            image_pull_policy=env.get("EEMT_K8S_IMAGE_PULL_POLICY") or "IfNotPresent",
            node_name=env.get("EEMT_K8S_NODE_NAME") or None,
            start_timeout=float(
                _int_env(env, "EEMT_K8S_START_TIMEOUT_SECONDS", 900, 1)
            ),
            image_pull_secrets=_pull_secrets(env),
            tolerations=_tolerations(env),
            node_selector=_node_selector(env),
            affinity=_json_env(env, "EEMT_K8S_AFFINITY", dict),
            fs_group=_optional_int_env(env, "EEMT_K8S_FS_GROUP"),
        )


def _split_timestamp(line: str) -> tuple[str | None, str]:
    """``<RFC3339Nano> <text>`` (``timestamps=true``) -> (stamp, text)."""
    stamp, sep, text = line.partition(" ")
    if sep and stamp[:4].isdigit() and stamp.endswith("Z"):
        return stamp, text
    return None, line


def _iter_lines(response: requests.Response) -> Iterator[bytes]:
    """Lines of a streamed response as they arrive (``\\n``-separated)."""
    pending = b""
    for chunk in response.iter_content(chunk_size=None):
        pending += chunk
        *lines, pending = pending.split(b"\n")
        yield from lines
    if pending:
        yield pending


# End of a log stream, as handed from a _LineReader thread to the event loop.
_EOF = object()
# Lines a _LineReader may read ahead of its consumer.
_READ_AHEAD = 1000


class _LineReader:
    """Reads the lines of a streamed response in a thread of its own.

    A followed pod log may stay silent for minutes; a blocking read in the
    default executor would hold one of its few threads for all that time, and
    with more running jobs than threads every other ``asyncio.to_thread`` call of
    the app (``/health``, cancel, submit, uploads) would queue behind them. Each
    reader is one daemon thread that hands lines to the event loop; it reads at
    most _READ_AHEAD lines ahead of the consumer.
    """

    def __init__(
        self, response: requests.Response, loop: asyncio.AbstractEventLoop
    ) -> None:
        self.response = response
        self.loop = loop
        self.queue: asyncio.Queue[object] = asyncio.Queue()
        self.slots = threading.Semaphore(_READ_AHEAD)
        self.stopped = threading.Event()
        self.thread = threading.Thread(
            target=self._run, name="eemt-k8s-log", daemon=True
        )

    def start(self) -> None:
        self.thread.start()

    def _put(self, item: object) -> bool:
        try:
            self.loop.call_soon_threadsafe(self.queue.put_nowait, item)
        except RuntimeError:  # the event loop is closed
            return False
        return True

    def _run(self) -> None:
        item: object = _EOF
        try:
            for line in _iter_lines(self.response):
                while not self.slots.acquire(timeout=0.5):
                    if self.stopped.is_set():
                        return
                if self.stopped.is_set() or not self._put(line):
                    return
        except Exception as exc:  # handed to the consumer, which decides
            item = exc
        self._put(item)

    async def get(self) -> object:
        """The next line (bytes), _EOF, or the exception that ended the read."""
        item = await self.queue.get()
        if isinstance(item, bytes):
            self.slots.release()
        return item

    def close(self) -> None:
        self.stopped.set()
        self.response.close()


def _stamp_key(stamp: str) -> tuple[str, int]:
    """Sortable key of an RFC3339Nano UTC stamp (fraction compared numerically)."""
    base, _, frac = stamp.rstrip("Z").partition(".")
    return base, int((frac or "0").ljust(9, "0")[:9])


class KubernetesJobBackend(ExecutionBackend):
    """Run each workflow job as one Kubernetes Job in the web pod's namespace."""

    def __init__(
        self,
        image: str,
        config: KubernetesConfig,
        *,
        instance: str,
        session: requests.Session | None = None,
        timeout: float = 30.0,
    ) -> None:
        self.image = image
        self.config = config
        self.instance = instance
        self.session = session or requests.Session()
        self.timeout = timeout
        # job id -> monotonic time its Job was created (or first followed): the
        # start timeout runs from there, once, for follow() and wait() together.
        self._start_clock: dict[str, float] = {}
        # Jobs whose workflow container has been seen running or ended: the
        # start timeout (from the Job's creation) no longer applies to them.
        self._ran: set[str] = set()

    def _start_time(self, job_id: str) -> float:
        return self._start_clock.setdefault(job_id, time.monotonic())

    # --- names and the Job object -----------------------------------------------

    @staticmethod
    def job_name(job_id: str) -> str:
        return f"eemt-job-{job_id}"

    def labels(self, job_id: str) -> dict[str, str]:
        return {
            PART_OF: "eemt",
            COMPONENT: "workflow-job",
            MANAGED_BY: "eemt-web",
            INSTANCE: self.instance,
            JOB_ID: job_id,
        }

    def _selector(self, job_id: str | None = None) -> str:
        parts = [f"{MANAGED_BY}=eemt-web", f"{INSTANCE}={self.instance}"]
        if job_id is not None:
            parts.append(f"{JOB_ID}={job_id}")
        return ",".join(parts)

    def _sub_path(self, path: Path, what: str) -> str:
        try:
            rel = path.resolve().relative_to(self.config.data_dir.resolve())
        except ValueError:
            raise BackendError(
                f"{what} {path} is not on the shared volume ({self.config.data_dir})"
            ) from None
        if not rel.parts or ".." in rel.parts:
            raise BackendError(f"{what} {path} cannot be mounted with subPath")
        return rel.as_posix()

    def job_manifest(self, spec: JobSpec) -> dict[str, Any]:
        """The ``batch/v1`` Job that runs ``spec``."""
        cfg = self.config
        cpus = str(max(1, min(spec.num_threads, cfg.max_cpus)))
        labels = self.labels(spec.job_id)
        pod_spec: dict[str, Any] = {
            "restartPolicy": "Never",
            # Job pods never call the API: no token in them.
            "automountServiceAccountToken": False,
            "enableServiceLinks": False,
            # The pause container becomes PID 1, so SIGTERM on delete reaches the
            # workflow process (a bare PID 1 would ignore it until SIGKILL).
            "shareProcessNamespace": True,
            "terminationGracePeriodSeconds": 30,
            "securityContext": {
                "runAsNonRoot": True,
                "runAsUser": cfg.run_as_user,
                "runAsGroup": cfg.run_as_group,
                "seccompProfile": {"type": "RuntimeDefault"},
            },
            "containers": [
                {
                    "name": CONTAINER,
                    "image": self.image,
                    "imagePullPolicy": cfg.image_pull_policy,
                    # `args`, not `command`: the image's entrypoint stays in front,
                    # exactly as `docker run IMAGE eemt-workflow ...`.
                    "args": workflow_command(spec),
                    "env": [{"name": "PYTHONUNBUFFERED", "value": "1"}],
                    "resources": {
                        "requests": {"cpu": cpus, "memory": cfg.memory},
                        "limits": {"cpu": cpus, "memory": cfg.memory},
                    },
                    "securityContext": {
                        "allowPrivilegeEscalation": False,
                        "capabilities": {"drop": ["ALL"]},
                    },
                    "volumeMounts": [
                        {
                            "name": "data",
                            "mountPath": container_dem_path(spec),
                            "subPath": self._sub_path(spec.dem_path, "DEM"),
                            "readOnly": True,
                        },
                        {
                            "name": "data",
                            "mountPath": "/data/output",
                            "subPath": self._sub_path(
                                spec.output_dir, "output directory"
                            ),
                        },
                    ],
                }
            ],
            "volumes": [
                {"name": "data", "persistentVolumeClaim": {"claimName": cfg.pvc}}
            ],
        }
        if cfg.fs_group is not None:
            pod_spec["securityContext"]["fsGroup"] = cfg.fs_group
            pod_spec["securityContext"]["fsGroupChangePolicy"] = "OnRootMismatch"
        if cfg.image_pull_secrets:
            pod_spec["imagePullSecrets"] = [
                {"name": name} for name in cfg.image_pull_secrets
            ]
        if cfg.tolerations:
            pod_spec["tolerations"] = copy.deepcopy(list(cfg.tolerations))
        if cfg.node_selector:
            pod_spec["nodeSelector"] = dict(cfg.node_selector)
        affinity = self._affinity()
        if affinity:
            pod_spec["affinity"] = affinity
        return {
            "apiVersion": "batch/v1",
            "kind": "Job",
            "metadata": {
                "name": self.job_name(spec.job_id),
                "namespace": cfg.namespace,
                "labels": labels,
            },
            "spec": {
                # The exit status is the result: a failed run is not retried.
                "backoffLimit": 0,
                "ttlSecondsAfterFinished": cfg.ttl_seconds,
                "template": {"metadata": {"labels": labels}, "spec": pod_spec},
            },
        }

    def _affinity(self) -> dict[str, Any]:
        """The configured affinity, with the ReadWriteOnce node pin ANDed into each
        required node selector term (terms are ORed, the parts of a term ANDed)."""
        cfg = self.config
        affinity: dict[str, Any] = copy.deepcopy(dict(cfg.affinity))
        if cfg.node_name:
            pin = {"key": "metadata.name", "operator": "In", "values": [cfg.node_name]}
            node = affinity.setdefault("nodeAffinity", {})
            required = node.setdefault(
                "requiredDuringSchedulingIgnoredDuringExecution", {}
            )
            terms = required.get("nodeSelectorTerms") or [{}]
            required["nodeSelectorTerms"] = [
                {**term, "matchFields": [*(term.get("matchFields") or []), pin]}
                for term in terms
            ]
        return affinity

    # --- HTTP --------------------------------------------------------------------

    def _headers(self) -> dict[str, str]:
        headers = {"Accept": "application/json"}
        if self.config.token_file is not None:
            try:
                token = self.config.token_file.read_text().strip()
            except OSError as exc:
                raise BackendError(f"service-account token unreadable: {exc}") from None
            headers["Authorization"] = f"Bearer {token}"
        return headers

    def _request(
        self,
        method: str,
        path: str,
        *,
        params: Mapping[str, str] | None = None,
        json: Any = None,
        stream: bool = False,
        timeout: float | tuple[float, float | None] | None = None,
    ) -> requests.Response:
        verify: bool | str = (
            str(self.config.ca_file) if self.config.ca_file is not None else True
        )
        try:
            return self.session.request(
                method,
                self.config.api_server + path,
                params=params,
                json=json,
                headers=self._headers(),
                verify=verify,
                stream=stream,
                timeout=timeout or self.timeout,
            )
        except requests.RequestException as exc:
            raise BackendError(f"Kubernetes API unreachable: {exc}") from None

    @staticmethod
    def _error(what: str, response: requests.Response) -> BackendError:
        try:
            message = response.json().get("message", "")
        except ValueError:
            message = response.text
        return BackendError(f"{what} ({response.status_code}): {message[:300]}")

    @property
    def _jobs(self) -> str:
        return f"/apis/batch/v1/namespaces/{self.config.namespace}/jobs"

    @property
    def _pods(self) -> str:
        return f"/api/v1/namespaces/{self.config.namespace}/pods"

    def _get_job(self, job_id: str) -> dict[str, Any] | None:
        r = self._request("GET", f"{self._jobs}/{self.job_name(job_id)}")
        if r.status_code == 404:
            return None
        if r.status_code != 200:
            raise self._error("reading the Job failed", r)
        return r.json()

    def _get_pod(self, job_id: str) -> dict[str, Any] | None:
        """The Job's pod (backoffLimit 0: at most one), newest first if several."""
        r = self._request(
            "GET", self._pods, params={"labelSelector": self._selector(job_id)}
        )
        if r.status_code != 200:
            raise self._error("listing the Job's pods failed", r)
        pods = r.json().get("items") or []
        if not pods:
            return None
        pods.sort(key=lambda p: p["metadata"].get("creationTimestamp", ""))
        return pods[-1]

    def _delete_job(self, job_id: str) -> requests.Response:
        return self._request(
            "DELETE",
            f"{self._jobs}/{self.job_name(job_id)}",
            json={
                "apiVersion": "v1",
                "kind": "DeleteOptions",
                "propagationPolicy": "Background",
            },
        )

    # --- pod state -----------------------------------------------------------------

    @staticmethod
    def _container_state(pod: dict[str, Any]) -> dict[str, Any]:
        for status in (pod.get("status") or {}).get("containerStatuses") or []:
            if status.get("name") == CONTAINER:
                return status.get("state") or {}
        return {}

    @classmethod
    def _exit_code(cls, pod: dict[str, Any] | None) -> int | None:
        if pod is None:
            return None
        terminated = cls._container_state(pod).get("terminated")
        if terminated is None:
            return None
        return int(terminated.get("exitCode", 1))

    @classmethod
    def _start_failure(cls, pod: dict[str, Any] | None) -> str | None:
        """Why the pod cannot start, if Kubernetes has given up on it."""
        if pod is None:
            return None
        waiting = cls._container_state(pod).get("waiting") or {}
        reason = waiting.get("reason", "")
        if reason in FATAL_WAITING:
            return f"{reason}: {waiting.get('message', '')}".strip(": ")
        return None

    @staticmethod
    def _pending_reason(pod: dict[str, Any] | None) -> str:
        if pod is None:
            return "no pod was created"
        for cond in (pod.get("status") or {}).get("conditions") or []:
            if cond.get("type") == "PodScheduled" and cond.get("status") == "False":
                return f"{cond.get('reason', '')}: {cond.get('message', '')}"
        phase = (pod.get("status") or {}).get("phase", "unknown")
        return f"pod phase {phase}"

    # --- interface -----------------------------------------------------------------

    def status(self) -> BackendStatus:
        info = {"backend": "kubernetes", "namespace": self.config.namespace}
        try:
            r = self._request(
                "GET",
                self._jobs,
                params={"labelSelector": self._selector(), "limit": "1"},
                timeout=10,
            )
        except BackendError as exc:
            return BackendStatus(False, self.image, None, str(exc), info)
        if r.status_code != 200:
            return BackendStatus(
                False,
                self.image,
                None,
                str(self._error("Kubernetes API refused listing Jobs", r)),
                info,
            )
        # The API cannot tell whether a node can pull the image: a pull failure
        # fails the job with the kubelet's reason instead.
        return BackendStatus(True, self.image, None, "", info)

    def submit(self, spec: JobSpec) -> None:
        manifest = self.job_manifest(spec)
        self._start_clock[spec.job_id] = time.monotonic()
        r = self._request("POST", self._jobs, json=manifest)
        if r.status_code not in (200, 201):
            raise self._error("creating the Kubernetes Job failed", r)

    async def _poll(self, fn: Any, *args: Any) -> Any:
        """``fn(*args)`` in a thread, retried while the API is briefly unreachable."""
        for attempt in range(API_RETRIES):
            try:
                return await asyncio.to_thread(fn, *args)
            except BackendError:
                if attempt == API_RETRIES - 1:
                    raise
                await asyncio.sleep(self.config.poll_interval)
        raise AssertionError("unreachable")  # pragma: no cover

    async def _started_pod(self, job_id: str) -> dict[str, Any] | None:
        """Wait until the job's container runs or ended; None if it never will."""
        started = self._start_time(job_id)
        while True:
            pod = await self._poll(self._get_pod, job_id)
            state = self._container_state(pod) if pod else {}
            if "running" in state or "terminated" in state:
                self._ran.add(job_id)
                return pod
            if self._start_failure(pod) is not None:
                return None
            if pod is None and await self._poll(self._get_job, job_id) is None:
                return None  # Job deleted (cancelled) before its pod started
            if time.monotonic() - started > self.config.start_timeout:
                return None
            await asyncio.sleep(self.config.poll_interval)

    def _open_log(self, pod: str, since: str | None) -> requests.Response:
        params = {"container": CONTAINER, "follow": "true", "timestamps": "true"}
        if since is not None:
            # sinceTime takes whole seconds; lines up to `since` are skipped below.
            params["sinceTime"] = since.split(".")[0].rstrip("Z") + "Z"
        r = self._request(
            "GET",
            f"{self._pods}/{pod}/log",
            params=params,
            stream=True,
            timeout=(10.0, LOG_READ_TIMEOUT),
        )
        if r.status_code != 200:
            r.close()
            raise self._error("reading the pod log failed", r)
        return r

    async def follow(self, job_id: str) -> AsyncIterator[str]:
        """Stream the workflow container's log until the container ends.

        A dropped or idle connection is reopened (with ``sinceTime``) for as long
        as the container runs; lines already read are skipped by their timestamp.
        """
        try:
            pod = await self._started_pod(job_id)
        except BackendError:
            return  # wait() reports the API failure
        if pod is None:
            return  # wait() reports why
        name = pod["metadata"]["name"]
        last: str | None = None
        failures = 0
        while failures < API_RETRIES:
            try:
                response = await asyncio.to_thread(self._open_log, name, last)
            except BackendError:
                failures += 1
                await asyncio.sleep(self.config.poll_interval)
                continue
            failures = 0
            reader = _LineReader(response, asyncio.get_running_loop())
            reader.start()
            try:
                while True:
                    raw = await reader.get()
                    if raw is _EOF or isinstance(raw, requests.RequestException):
                        break  # ended, dropped or idle: reopen below if it runs
                    if isinstance(raw, BaseException):
                        raise raw
                    assert isinstance(raw, bytes)
                    stamp, text = _split_timestamp(
                        raw.decode("utf-8", errors="replace").rstrip("\r")
                    )
                    if stamp is not None:
                        if last is not None and _stamp_key(stamp) <= _stamp_key(last):
                            continue  # already read before a reconnect
                        last = stamp
                    yield text
            finally:
                reader.close()
            try:
                pod = await asyncio.to_thread(self._get_pod, job_id)
            except BackendError:
                return
            if pod is None or "running" not in self._container_state(pod):
                return
            await asyncio.sleep(self.config.poll_interval)

    async def wait(self, job_id: str) -> int:
        """Exit code of the workflow container; BackendError if it never ran.

        A pod that has never been seen running fails start_timeout after the Job
        was created (the same clock follow() used). Once it ran, the clock starts
        when wait() starts and restarts whenever the pod is seen running, so a
        pod that vanished after a long run gets the time to show its real reason.
        """
        if job_id in self._ran:
            started = time.monotonic()
        else:
            started = self._start_time(job_id)
        while True:
            pod = await self._poll(self._get_pod, job_id)
            code = self._exit_code(pod)
            if code is not None:
                return code
            failure = self._start_failure(pod)
            if failure is not None:
                raise BackendError(f"workflow pod could not start: {failure}")
            job = await self._poll(self._get_job, job_id)
            if job is None:
                raise BackendError(f"Kubernetes Job {self.job_name(job_id)} is gone")
            if pod is None:
                for cond in (job.get("status") or {}).get("conditions") or []:
                    if cond.get("type") == "Failed" and cond.get("status") == "True":
                        raise BackendError(
                            f"Kubernetes Job failed: {cond.get('reason', '')}: "
                            f"{cond.get('message', '')}"
                        )
            if pod is not None and "running" in self._container_state(pod):
                self._ran.add(job_id)
                started = time.monotonic()  # the start timeout covers unstarted pods
            elif time.monotonic() - started > self.config.start_timeout:
                raise BackendError(
                    f"workflow pod did not start within "
                    f"{self.config.start_timeout:g} s ({self._pending_reason(pod)})"
                )
            await asyncio.sleep(self.config.poll_interval)

    def cancel(self, job_id: str) -> bool:
        r = self._delete_job(job_id)
        if r.status_code in (200, 202):
            return True
        if r.status_code == 404:
            return False  # already deleted
        raise self._error("deleting the Kubernetes Job failed", r)

    @classmethod
    def _pod_stopped(cls, pod: dict[str, Any] | None) -> bool:
        """No pod is left, or its workflow container has ended."""
        return pod is None or "terminated" in cls._container_state(pod)

    def remove(self, job_id: str) -> None:
        """Delete the Job; return only once its pod can no longer write.

        Background propagation deletes the Job at once, but its pod keeps
        running for up to terminationGracePeriodSeconds after SIGTERM. Until
        the pod is gone or its container has terminated, this raises
        BackendError, so the app keeps the job's results (and retries).
        """
        r = self._delete_job(job_id)
        if r.status_code not in (200, 202, 404):
            raise self._error("deleting the Kubernetes Job failed", r)
        pod = self._get_pod(job_id)
        if not self._pod_stopped(pod):
            assert pod is not None
            raise BackendError(
                f"pod {pod['metadata'].get('name', '?')} of Kubernetes Job "
                f"{self.job_name(job_id)} has not stopped yet"
            )
        self._start_clock.pop(job_id, None)
        self._ran.discard(job_id)

    def list_jobs(self) -> list[str]:
        """Jobs of this instance, and jobs whose Job is already deleted but
        whose pod has not stopped yet (still terminating)."""
        r = self._request("GET", self._jobs, params={"labelSelector": self._selector()})
        if r.status_code != 200:
            raise self._error("listing Kubernetes Jobs failed", r)
        ids = set()
        for item in r.json().get("items") or []:
            job_id = (item.get("metadata", {}).get("labels") or {}).get(JOB_ID)
            if job_id:
                ids.add(job_id)
        r = self._request("GET", self._pods, params={"labelSelector": self._selector()})
        if r.status_code != 200:
            raise self._error("listing the Jobs' pods failed", r)
        for pod in r.json().get("items") or []:
            job_id = (pod.get("metadata", {}).get("labels") or {}).get(JOB_ID)
            if job_id and not self._pod_stopped(pod):
                ids.add(job_id)
        return sorted(ids)


def instance_id(namespace: str, pvc: str, db_path: Path) -> str:
    """Label value for one app instance: its namespace, claim and database path.

    Two releases in one namespace use different claims, so neither lists (and, at
    start-up, removes) the other's Jobs.
    """
    key = f"{namespace}/{pvc}/{db_path}"
    return hashlib.sha256(key.encode()).hexdigest()[:16]


def kubernetes_backend(
    image: str,
    data_dir: Path,
    db_path: Path,
    *,
    memory: str,
    container_user: str | None,
    env: Mapping[str, str] | None = None,
    sa_dir: Path = SERVICE_ACCOUNT_DIR,
) -> KubernetesJobBackend:
    config = KubernetesConfig.from_env(
        data_dir, memory=memory, container_user=container_user, env=env, sa_dir=sa_dir
    )
    return KubernetesJobBackend(
        image, config, instance=instance_id(config.namespace, config.pvc, db_path)
    )


__all__: Sequence[str] = (
    "KubernetesConfig",
    "KubernetesJobBackend",
    "instance_id",
    "kubernetes_backend",
    "memory_quantity",
)
