# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""KubernetesJobBackend against a fake Kubernetes API (no cluster).

F-C-371: the web pod on Kubernetes has a way to run a workflow: one batch/v1 Job per
run on the shared claim, its status from the container's exit code.
"""

from __future__ import annotations

import asyncio
import dataclasses
from pathlib import Path

import pytest
from k8s_helpers import AUTH, NAMESPACE, PVC, TOKEN, submit, upload, wait_for


def spec_for(config, job_id: str = "a" * 32, **kw):
    from containers.workflow_manager import JobSpec

    data = config.data_dir
    return JobSpec(
        job_id=job_id,
        workflow=kw.pop("workflow", "solar"),
        dem_path=kw.pop("dem_path", data / "uploads" / ("b" * 32 + ".tif")),
        output_dir=kw.pop("output_dir", data / "results" / job_id),
        step_minutes=15.0,
        linke=1.9,
        albedo=0.2,
        num_threads=kw.pop("num_threads", 2),
        **kw,
    )


def run(coro):
    return asyncio.run(coro)


async def collect(backend, job_id: str) -> list[str]:
    return [line async for line in backend.follow(job_id)]


# --- the Job object -----------------------------------------------------------


def test_job_manifest(k8s_backend, k8s_config) -> None:
    from containers.workflow_manager import workflow_command

    spec = spec_for(k8s_config)
    job = k8s_backend.job_manifest(spec)
    assert job["apiVersion"] == "batch/v1" and job["kind"] == "Job"
    meta = job["metadata"]
    assert meta["name"] == "eemt-job-" + "a" * 32
    assert meta["namespace"] == NAMESPACE
    labels = meta["labels"]
    assert labels["app.kubernetes.io/part-of"] == "eemt"
    assert labels["org.eemt/job-id"] == "a" * 32
    assert labels["org.eemt/instance"] == "inst0123456789ab"
    assert job["spec"]["template"]["metadata"]["labels"] == labels
    assert job["spec"]["backoffLimit"] == 0
    assert job["spec"]["ttlSecondsAfterFinished"] == 600

    pod = job["spec"]["template"]["spec"]
    assert pod["restartPolicy"] == "Never"
    assert pod["automountServiceAccountToken"] is False
    assert pod["shareProcessNamespace"] is True
    assert pod["securityContext"]["runAsNonRoot"] is True
    assert pod["securityContext"]["runAsUser"] == 1000
    assert pod["securityContext"]["runAsGroup"] == 1000
    assert pod["securityContext"]["seccompProfile"] == {"type": "RuntimeDefault"}
    assert "affinity" not in pod
    assert pod["volumes"] == [
        {"name": "data", "persistentVolumeClaim": {"claimName": PVC}}
    ]

    (c,) = pod["containers"]
    assert c["image"] == "eemt:3.0.0"
    assert "command" not in c  # the image's entrypoint stays
    assert c["args"] == workflow_command(spec)
    assert c["args"][:2] == ["eemt-workflow", "solar"]
    assert c["securityContext"]["allowPrivilegeEscalation"] is False
    assert c["securityContext"]["capabilities"] == {"drop": ["ALL"]}
    assert c["resources"] == {
        "requests": {"cpu": "2", "memory": "2Gi"},
        "limits": {"cpu": "2", "memory": "2Gi"},
    }
    mounts = {m["mountPath"]: m for m in c["volumeMounts"]}
    dem = mounts["/data/input/" + "b" * 32 + ".tif"]
    assert dem["subPath"] == "uploads/" + "b" * 32 + ".tif"
    assert dem["readOnly"] is True
    assert mounts["/data/output"]["subPath"] == "results/" + "a" * 32
    assert not mounts["/data/output"].get("readOnly")


def test_cpu_request_is_clamped(k8s_backend, k8s_config) -> None:
    job = k8s_backend.job_manifest(spec_for(k8s_config, num_threads=64))
    (c,) = job["spec"]["template"]["spec"]["containers"]
    assert c["resources"]["requests"]["cpu"] == "4"


def test_node_pin_for_a_read_write_once_claim(k8s_config) -> None:
    from containers.kubernetes_backend import KubernetesJobBackend

    cfg = dataclasses.replace(k8s_config, node_name="kind-worker")
    job = KubernetesJobBackend("eemt:3.0.0", cfg, instance="i").job_manifest(
        spec_for(cfg)
    )
    terms = job["spec"]["template"]["spec"]["affinity"]["nodeAffinity"][
        "requiredDuringSchedulingIgnoredDuringExecution"
    ]["nodeSelectorTerms"]
    assert terms == [
        {
            "matchFields": [
                {"key": "metadata.name", "operator": "In", "values": ["kind-worker"]}
            ]
        }
    ]


def test_paths_off_the_shared_volume_are_refused(
    k8s_backend, k8s_config, tmp_path: Path
) -> None:
    from containers.workflow_manager import BackendError

    with pytest.raises(BackendError, match="not on the shared volume"):
        k8s_backend.job_manifest(
            spec_for(k8s_config, dem_path=tmp_path / "elsewhere" / "dem.tif")
        )
    with pytest.raises(BackendError):
        k8s_backend.job_manifest(spec_for(k8s_config, output_dir=k8s_config.data_dir))


def test_eemt_job_args(k8s_backend, k8s_config) -> None:
    spec = spec_for(k8s_config, workflow="eemt", start_year=2020, end_year=2021)
    (c,) = k8s_backend.job_manifest(spec)["spec"]["template"]["spec"]["containers"]
    assert c["args"][:2] == ["eemt-workflow", "eemt"]
    assert c["args"][-4:] == ["--start-year", "2020", "--end-year", "2021"]


@pytest.mark.parametrize(
    ("given", "expected"),
    [
        ("8g", "8Gi"),
        ("512m", "512Mi"),
        ("64k", "64Ki"),
        ("1024", "1024"),
        ("8Gi", "8Gi"),
        ("8G", "8Gi"),
        ("1.5Gi", "1.5Gi"),
    ],
)
def test_memory_quantity(given: str, expected: str) -> None:
    from containers.kubernetes_backend import memory_quantity

    assert memory_quantity(given) == expected


@pytest.mark.parametrize("bad", ["", "lots", "8 g", "-1g", "8gb"])
def test_memory_quantity_rejects(bad: str) -> None:
    from containers.kubernetes_backend import memory_quantity
    from containers.workflow_manager import BackendError

    with pytest.raises(BackendError):
        memory_quantity(bad)


def test_config_refuses_root_and_bad_values(k8s_config) -> None:
    from containers.workflow_manager import BackendError

    with pytest.raises(BackendError, match="root"):
        dataclasses.replace(k8s_config, run_as_user=0)
    with pytest.raises(BackendError):
        dataclasses.replace(k8s_config, image_pull_policy="Sometimes")
    with pytest.raises(BackendError):
        dataclasses.replace(k8s_config, pvc="")


# --- in-cluster configuration ---------------------------------------------------


def _sa_dir(tmp_path: Path) -> Path:
    sa = tmp_path / "serviceaccount"
    sa.mkdir()
    (sa / "token").write_text("tok\n")
    (sa / "ca.crt").write_text("-----BEGIN CERTIFICATE-----\n")
    (sa / "namespace").write_text("science\n")
    return sa


def test_config_from_the_pod_environment(tmp_path: Path) -> None:
    from containers.kubernetes_backend import KubernetesConfig

    sa = _sa_dir(tmp_path)
    env = {
        "KUBERNETES_SERVICE_HOST": "10.96.0.1",
        "KUBERNETES_SERVICE_PORT": "443",
        "EEMT_K8S_PVC": "rel-eemt-data",
        "EEMT_K8S_MAX_CPUS": "8",
        "EEMT_K8S_JOB_TTL_SECONDS": "120",
        "EEMT_K8S_NODE_NAME": "node-1",
        "EEMT_K8S_IMAGE_PULL_POLICY": "Never",
    }
    cfg = KubernetesConfig.from_env(
        tmp_path / "data", memory="8g", container_user="1000:2000", env=env, sa_dir=sa
    )
    assert cfg.api_server == "https://10.96.0.1:443"
    assert cfg.namespace == "science"
    assert cfg.token_file == sa / "token" and cfg.ca_file == sa / "ca.crt"
    assert (cfg.pvc, cfg.max_cpus, cfg.ttl_seconds) == ("rel-eemt-data", 8, 120)
    assert (cfg.run_as_user, cfg.run_as_group) == (1000, 2000)
    assert cfg.memory == "8Gi"
    assert cfg.node_name == "node-1"
    assert cfg.image_pull_policy == "Never"

    env6 = dict(env, KUBERNETES_SERVICE_HOST="fd00::1", EEMT_K8S_NAMESPACE="other")
    cfg6 = KubernetesConfig.from_env(
        tmp_path / "data", memory="8g", container_user="1000", env=env6, sa_dir=sa
    )
    assert cfg6.api_server == "https://[fd00::1]:443"
    assert cfg6.namespace == "other"


def test_config_outside_a_pod_or_without_a_claim(tmp_path: Path) -> None:
    from containers.kubernetes_backend import KubernetesConfig
    from containers.workflow_manager import BackendError

    sa = _sa_dir(tmp_path)
    with pytest.raises(BackendError, match="KUBERNETES_SERVICE_HOST"):
        KubernetesConfig.from_env(
            tmp_path, memory="1g", container_user="1000", env={}, sa_dir=sa
        )
    with pytest.raises(BackendError, match="EEMT_K8S_PVC"):
        KubernetesConfig.from_env(
            tmp_path,
            memory="1g",
            container_user="1000",
            env={"KUBERNETES_SERVICE_HOST": "10.0.0.1"},
            sa_dir=sa,
        )


def test_every_request_carries_the_current_token_and_checks_the_ca(
    k8s_config, tmp_path: Path
) -> None:
    """Bound service-account tokens rotate: the file is read on every request."""
    from containers.kubernetes_backend import KubernetesJobBackend

    class Recorder:
        def __init__(self) -> None:
            self.calls: list[dict] = []

        def request(self, method, url, **kw):
            self.calls.append({"method": method, "url": url, **kw})

            class R:
                status_code = 200

                @staticmethod
                def json():
                    return {"items": []}

            return R()

    ca = tmp_path / "ca.crt"
    cfg = dataclasses.replace(k8s_config, ca_file=ca, api_server="https://k8s:6443")
    rec = Recorder()
    b = KubernetesJobBackend("eemt:3.0.0", cfg, instance="i", session=rec)  # type: ignore[arg-type]
    b.list_jobs()
    cfg.token_file.write_text("sa-token-2\n")
    b.list_jobs()
    # list_jobs lists Jobs, then their pods (a deleted Job's pod may still run).
    assert [c["headers"]["Authorization"] for c in rec.calls] == [
        "Bearer sa-token-1",
        "Bearer sa-token-1",
        "Bearer sa-token-2",
        "Bearer sa-token-2",
    ]
    assert all(c["verify"] == str(ca) for c in rec.calls)
    assert rec.calls[0]["url"] == "https://k8s:6443/apis/batch/v1/namespaces/eemt/jobs"


# --- against the fake API -----------------------------------------------------


def test_submit_creates_the_job(fake, k8s_backend, k8s_config) -> None:
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    (post,) = fake.calls("POST", "/jobs")
    assert post.path == f"/apis/batch/v1/namespaces/{NAMESPACE}/jobs"
    assert post.body == k8s_backend.job_manifest(spec)
    assert post.headers["Authorization"] == "Bearer sa-token-1"


def test_submit_failure_names_the_api_message(fake, k8s_backend, k8s_config) -> None:
    from containers.workflow_manager import BackendError

    fake.fail[("POST", "/apis/batch/v1")] = 403
    with pytest.raises(BackendError, match="403.*injected failure"):
        k8s_backend.submit(spec_for(k8s_config))


@pytest.mark.parametrize("code", [0, 3, 137])
def test_exit_code_is_the_status(fake, k8s_backend, k8s_config, code: int) -> None:
    from fake_api import Script

    fake.script = Script(lines=["one", "two"], exit_code=code)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    assert run(collect(k8s_backend, spec.job_id)) == ["one", "two"]
    assert run(k8s_backend.wait(spec.job_id)) == code


def test_follow_streams_progress_lines(fake, k8s_backend, k8s_config) -> None:
    from fake_api import Script

    lines = [
        "starting",
        '::eemt-progress:: {"stage": "daily", "done": 1, "total": 365}',
        "done",
    ]
    fake.script = Script(lines=lines)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    assert run(collect(k8s_backend, spec.job_id)) == lines
    (log,) = fake.calls("GET", "/log")
    assert log.path.endswith("/pods/eemt-job-" + "a" * 32 + "-x7k2p/log")
    assert log.query["container"] == "workflow"
    assert log.query["follow"] == "true"
    assert log.query["timestamps"] == "true"


def test_follow_reconnects_without_duplicates(fake, k8s_backend, k8s_config) -> None:
    from fake_api import Script

    lines = [f"line {i}" for i in range(8)]
    fake.script = Script(lines=lines, hold=True, drop_after=3)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)

    async def go() -> list[str]:
        got: list[str] = []
        async for line in k8s_backend.follow(spec.job_id):
            got.append(line)
            if len(got) == len(lines):
                fake.release.set()
        return got

    assert run(go()) == lines
    logs = fake.calls("GET", "/log")
    assert len(logs) >= 2
    assert "sinceTime" not in logs[0].query
    assert logs[1].query["sinceTime"] == "2026-12-01T12:00:00Z"


def test_image_pull_failure_fails_with_the_reason(
    fake, k8s_backend, k8s_config
) -> None:
    from containers.workflow_manager import BackendError
    from fake_api import Script

    fake.script = Script(waiting_reason="ImagePullBackOff")
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    assert run(collect(k8s_backend, spec.job_id)) == []
    with pytest.raises(BackendError, match="ImagePullBackOff"):
        run(k8s_backend.wait(spec.job_id))


def test_unscheduled_pod_times_out_with_the_reason(
    fake, k8s_backend, k8s_config
) -> None:
    from containers.workflow_manager import BackendError
    from fake_api import Script

    fake.script = Script(unschedulable=True)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    with pytest.raises(BackendError, match="did not start.*Insufficient cpu"):
        run(k8s_backend.wait(spec.job_id))


def test_start_timeout_is_counted_once_from_submit(
    fake, k8s_backend, k8s_config
) -> None:
    """F-C-556: follow() and wait() run one after the other; an unstarted pod
    fails its job start_timeout after submit, not twice that."""
    import time

    from containers.kubernetes_backend import KubernetesJobBackend
    from containers.workflow_manager import BackendError
    from fake_api import Script

    cfg = dataclasses.replace(k8s_config, start_timeout=2.0)
    backend = KubernetesJobBackend("eemt:3.0.0", cfg, instance="inst0123456789ab")
    fake.script = Script(unschedulable=True)
    spec = spec_for(cfg)
    t0 = time.monotonic()
    backend.submit(spec)
    assert run(collect(backend, spec.job_id)) == []
    with pytest.raises(BackendError, match="did not start within 2 s"):
        run(backend.wait(spec.job_id))
    elapsed = time.monotonic() - t0
    # Counted twice it would be at least 4 s.
    assert 2.0 <= elapsed < 3.5, f"failed {elapsed:.2f} s after submit"


def test_job_failed_without_a_pod(fake, k8s_backend, k8s_config) -> None:
    from containers.workflow_manager import BackendError
    from fake_api import Script

    fake.script = Script(no_pod=True)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    with pytest.raises(BackendError, match="BackoffLimitExceeded"):
        run(k8s_backend.wait(spec.job_id))


def test_cancel_deletes_the_job_in_the_background(
    fake, k8s_backend, k8s_config
) -> None:
    from fake_api import Script

    fake.script = Script(hold=True)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    assert k8s_backend.cancel(spec.job_id) is True
    (delete,) = fake.calls("DELETE")
    assert delete.path.endswith("/jobs/eemt-job-" + "a" * 32)
    assert delete.body["propagationPolicy"] == "Background"
    assert k8s_backend.cancel(spec.job_id) is False  # already gone
    k8s_backend.remove(spec.job_id)  # 404 is fine


def test_cancel_reports_a_failed_delete(fake, k8s_backend, k8s_config) -> None:
    """Only 404 (the Job is already gone) is a quiet False; any other refusal is
    an error, so the app reports it and keeps trying."""
    from containers.workflow_manager import BackendError
    from fake_api import Script

    fake.script = Script(hold=True)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    fake.fail[("DELETE", "/apis/batch/v1/")] = 403
    with pytest.raises(BackendError, match="403"):
        k8s_backend.cancel(spec.job_id)


def test_list_jobs_selects_this_instance_only(fake, k8s_backend, k8s_config) -> None:
    k8s_backend.submit(spec_for(k8s_config, job_id="c" * 32))
    fake.add_job(
        "eemt-job-" + "d" * 32,
        {
            "app.kubernetes.io/managed-by": "eemt-web",
            "org.eemt/instance": "another-release",
            "org.eemt/job-id": "d" * 32,
        },
    )
    fake.add_job("unrelated", {"app": "x"})
    assert k8s_backend.list_jobs() == ["c" * 32]
    query = fake.calls("GET", "/jobs")[-1].query
    assert query["labelSelector"] == (
        "app.kubernetes.io/managed-by=eemt-web,org.eemt/instance=inst0123456789ab"
    )


def test_status(fake, k8s_backend, k8s_config) -> None:
    from containers.kubernetes_backend import KubernetesJobBackend

    ok = k8s_backend.status()
    assert ok.available and ok.image == "eemt:3.0.0"
    assert ok.image_present is None  # cannot be checked through the API
    assert ok.info["backend"] == "kubernetes"

    fake.fail[("GET", "/apis/batch/v1")] = 403
    refused = k8s_backend.status()
    assert not refused.available and "403" in refused.detail

    gone = dataclasses.replace(k8s_config, api_server="http://127.0.0.1:1")
    down = KubernetesJobBackend("eemt:3.0.0", gone, instance="i").status()
    assert not down.available and "unreachable" in down.detail


def test_instance_differs_per_claim_and_namespace() -> None:
    from containers.kubernetes_backend import instance_id

    db = Path("/data/jobs.db")
    ids = {
        instance_id("eemt", "a-eemt-data", db),
        instance_id("eemt", "b-eemt-data", db),
        instance_id("other", "a-eemt-data", db),
    }
    assert len(ids) == 3 and all(len(i) == 16 for i in ids)


# --- the web app on the Kubernetes backend ------------------------------------


@pytest.fixture
def k8s_client(tmp_path: Path, fake, k8s_config):
    from app import create_app
    from containers.kubernetes_backend import KubernetesJobBackend
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(
        k8s_config.data_dir, workflow_image="eemt:3.0.0", api_token=TOKEN
    )
    cfg = dataclasses.replace(k8s_config, data_dir=settings.data_dir)
    backend = KubernetesJobBackend("eemt:3.0.0", cfg, instance="inst0123456789ab")
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        yield c


def test_app_runs_a_job_as_a_kubernetes_job(fake, k8s_client) -> None:
    from fake_api import Script

    fake.script = Script(
        lines=[
            "rendering",
            '::eemt-progress:: {"stage": "daily", "done": 73, "total": 365}',
            "finished",
        ]
    )
    upload_id = upload(k8s_client)
    job_id = submit(k8s_client, upload_id, step_minutes="10")

    def done() -> bool:
        return k8s_client.get(f"/api/jobs/{job_id}").json()["status"] == "completed"

    wait_for(done)
    job = k8s_client.get(f"/api/jobs/{job_id}").json()
    assert job["exit_code"] == 0 and job["progress"] == 100
    logs = k8s_client.get(f"/api/jobs/{job_id}/logs").text
    assert "rendering" in logs and "finished" in logs

    (post,) = fake.calls("POST", "/jobs")
    (c,) = post.body["spec"]["template"]["spec"]["containers"]
    mounts = {m["mountPath"]: m["subPath"] for m in c["volumeMounts"]}
    assert mounts["/data/output"] == f"results/{job_id}"
    assert mounts[f"/data/input/{upload_id}.tif"] == f"uploads/{upload_id}.tif"
    assert c["args"][c["args"].index("--step-minutes") + 1] == "10.0"
    # The finished Job is deleted by the app (ttlSecondsAfterFinished is a backstop).
    wait_for(lambda: bool(fake.calls("DELETE")))
    assert fake.jobs == {}

    status = k8s_client.get("/api/system/status").json()
    assert status["backend"] == "kubernetes"
    assert status["ready"] is True and status["image_exists"] is None


def test_app_failed_exit_code(fake, k8s_client) -> None:
    from fake_api import Script

    fake.script = Script(lines=["boom"], exit_code=2)
    job_id = submit(k8s_client, upload(k8s_client))
    wait_for(lambda: k8s_client.get(f"/api/jobs/{job_id}").json()["status"] == "failed")
    job = k8s_client.get(f"/api/jobs/{job_id}").json()
    assert job["exit_code"] == 2
    assert "status 2" in job["error_message"]


def test_app_image_pull_failure_fails_the_job(fake, k8s_client) -> None:
    from fake_api import Script

    fake.script = Script(waiting_reason="ImagePullBackOff")
    job_id = submit(k8s_client, upload(k8s_client))
    wait_for(lambda: k8s_client.get(f"/api/jobs/{job_id}").json()["status"] == "failed")
    assert (
        "ImagePullBackOff"
        in k8s_client.get(f"/api/jobs/{job_id}").json()["error_message"]
    )


def test_app_cancel_deletes_the_job(fake, k8s_client) -> None:
    from fake_api import Script

    fake.script = Script(lines=["working"], hold=True)
    job_id = submit(k8s_client, upload(k8s_client))
    wait_for(lambda: bool(fake.calls("GET", "/log")))
    r = k8s_client.post(f"/api/jobs/{job_id}/cancel")
    assert r.status_code == 200 and r.json()["container_stopped"] == "True"
    delete = fake.calls("DELETE")[0]
    assert delete.body["propagationPolicy"] == "Background"
    wait_for(lambda: not k8s_client.app.state.tasks)
    assert k8s_client.get(f"/api/jobs/{job_id}").json()["status"] == "cancelled"


def test_app_start_up_removes_jobs_left_by_an_earlier_process(
    tmp_path: Path, fake, k8s_config
) -> None:
    from app import create_app
    from containers.kubernetes_backend import KubernetesJobBackend
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(k8s_config.data_dir, api_token=TOKEN)
    cfg = dataclasses.replace(k8s_config, data_dir=settings.data_dir)
    backend = KubernetesJobBackend("eemt:3.0.0", cfg, instance="inst0123456789ab")
    backend.submit(spec_for(cfg, job_id="e" * 32))
    fake.add_job("foreign", {"app.kubernetes.io/managed-by": "someone-else"})
    with TestClient(create_app(settings, backend), headers=AUTH):
        pass
    assert list(fake.jobs) == ["foreign"]


# --- Job pod scheduling and pull secrets (F-C-551) ------------------------------


def test_config_reads_pull_secrets_and_scheduling(tmp_path: Path) -> None:
    import json

    from containers.kubernetes_backend import KubernetesConfig

    sa = _sa_dir(tmp_path)
    tol = [{"key": "gpu", "operator": "Exists", "effect": "NoSchedule"}]
    env = {
        "KUBERNETES_SERVICE_HOST": "10.96.0.1",
        "EEMT_K8S_PVC": "data",
        "EEMT_K8S_IMAGE_PULL_SECRETS": "regcred, other ,",
        "EEMT_K8S_TOLERATIONS": json.dumps(tol),
        "EEMT_K8S_NODE_SELECTOR": json.dumps({"pool": "batch"}),
        "EEMT_K8S_AFFINITY": json.dumps({"podAffinity": {}}),
        "EEMT_K8S_FS_GROUP": "4000",
    }
    cfg = KubernetesConfig.from_env(
        tmp_path / "data", memory="8g", container_user="1000", env=env, sa_dir=sa
    )
    assert cfg.image_pull_secrets == ("regcred", "other")
    assert list(cfg.tolerations) == tol
    assert dict(cfg.node_selector) == {"pool": "batch"}
    assert dict(cfg.affinity) == {"podAffinity": {}}
    assert cfg.fs_group == 4000


@pytest.mark.parametrize(
    ("name", "value"),
    [
        ("EEMT_K8S_TOLERATIONS", "{not json"),
        ("EEMT_K8S_TOLERATIONS", '{"key": "x"}'),
        ("EEMT_K8S_TOLERATIONS", '["x"]'),
        ("EEMT_K8S_NODE_SELECTOR", '["a"]'),
        ("EEMT_K8S_NODE_SELECTOR", '{"a": 1}'),
        ("EEMT_K8S_AFFINITY", "[]"),
        ("EEMT_K8S_IMAGE_PULL_SECRETS", "Bad_Name"),
        ("EEMT_K8S_FS_GROUP", "x"),
    ],
)
def test_config_rejects_malformed_scheduling(
    tmp_path: Path, name: str, value: str
) -> None:
    from containers.kubernetes_backend import KubernetesConfig
    from containers.workflow_manager import BackendError

    env = {"KUBERNETES_SERVICE_HOST": "10.96.0.1", "EEMT_K8S_PVC": "d", name: value}
    with pytest.raises(BackendError, match=name):
        KubernetesConfig.from_env(
            tmp_path,
            memory="1g",
            container_user="1000",
            env=env,
            sa_dir=_sa_dir(tmp_path),
        )


def test_manifest_carries_pull_secrets_and_scheduling(k8s_config) -> None:
    from containers.kubernetes_backend import KubernetesJobBackend

    tol = ({"key": "gpu", "operator": "Exists"},)
    user_terms = [
        {"matchExpressions": [{"key": "zone", "operator": "In", "values": ["a"]}]},
        {"matchExpressions": [{"key": "zone", "operator": "In", "values": ["b"]}]},
    ]
    affinity = {
        "nodeAffinity": {
            "requiredDuringSchedulingIgnoredDuringExecution": {
                "nodeSelectorTerms": user_terms
            }
        },
        "podAffinity": {"x": 1},
    }
    cfg = dataclasses.replace(
        k8s_config,
        image_pull_secrets=("regcred",),
        tolerations=tol,
        node_selector={"pool": "batch"},
        affinity=affinity,
        fs_group=4000,
        node_name="node-1",
    )
    pod = KubernetesJobBackend("eemt:3.0.0", cfg, instance="i").job_manifest(
        spec_for(cfg)
    )["spec"]["template"]["spec"]
    assert pod["imagePullSecrets"] == [{"name": "regcred"}]
    assert pod["tolerations"] == list(tol)
    assert pod["nodeSelector"] == {"pool": "batch"}
    assert pod["securityContext"]["fsGroup"] == 4000
    assert pod["securityContext"]["fsGroupChangePolicy"] == "OnRootMismatch"
    assert pod["affinity"]["podAffinity"] == {"x": 1}
    # The ReadWriteOnce node pin is ANDed into every required term of the user's
    # node affinity (terms are ORed, the requirements of one term ANDed).
    pin = {"key": "metadata.name", "operator": "In", "values": ["node-1"]}
    terms = pod["affinity"]["nodeAffinity"][
        "requiredDuringSchedulingIgnoredDuringExecution"
    ]["nodeSelectorTerms"]
    assert terms == [dict(t, matchFields=[pin]) for t in user_terms]
    # The configuration itself is not modified by building a manifest.
    assert "matchFields" not in user_terms[0]


# --- the default executor is not held by followers (F-C-549) --------------------


def test_running_jobs_do_not_starve_the_server(tmp_path: Path, fake, k8s_config):
    """F-C-549: each running job's log stream used to park a default-executor
    thread in a blocking read for as long as the job ran. With more running jobs
    than executor threads, /health, cancel, submit and uploads queued behind them
    (and the liveness probe then restarted the web pod). Here the default
    executor has 2 threads and 4 jobs run: every follower must open its log, and
    /health and cancel must answer at once."""
    from concurrent.futures import ThreadPoolExecutor

    import httpx
    from app import create_app
    from containers.kubernetes_backend import KubernetesJobBackend
    from fake_api import Script
    from k8s_helpers import TIFF
    from settings import Settings

    settings = Settings.for_data_dir(k8s_config.data_dir, api_token=TOKEN)
    cfg = dataclasses.replace(k8s_config, data_dir=settings.data_dir, start_timeout=30)
    backend = KubernetesJobBackend("eemt:3.0.0", cfg, instance="inst0123456789ab")
    fake.script = Script(lines=["working"], hold=True)
    app = create_app(settings, backend)
    n_jobs = 4

    async def scenario() -> None:
        loop = asyncio.get_running_loop()
        loop.set_default_executor(ThreadPoolExecutor(max_workers=2))
        transport = httpx.ASGITransport(app=app)
        async with httpx.AsyncClient(
            transport=transport, base_url="http://t", headers=AUTH, timeout=10
        ) as c:
            try:
                r = await c.post(
                    "/api/upload-file", params={"filename": "d.tif"}, content=TIFF
                )
                upload_id = r.json()["upload_id"]
                jobs = []
                for _ in range(n_jobs):
                    r = await c.post(
                        "/api/submit-job",
                        data={"workflow_type": "solar", "upload_id": upload_id},
                    )
                    jobs.append(r.json()["job_id"])
                deadline = loop.time() + 10
                while fake.log_requests < n_jobs and loop.time() < deadline:
                    await asyncio.sleep(0.02)
                assert fake.log_requests >= n_jobs, (
                    f"only {fake.log_requests} of {n_jobs} log streams opened"
                )
                r = await asyncio.wait_for(c.get("/health"), 3)
                assert r.status_code == 200
                r = await asyncio.wait_for(c.post(f"/api/jobs/{jobs[0]}/cancel"), 3)
                assert r.status_code == 200, r.text
            finally:
                fake.release.set()
            await asyncio.wait(list(app.state.tasks), timeout=10)
            statuses = [(await c.get(f"/api/jobs/{j}")).json()["status"] for j in jobs]
        assert statuses == ["cancelled"] + ["completed"] * (n_jobs - 1)

    asyncio.run(scenario())


# --- a deleted Job's pod may still be terminating (F-C-553) ----------------------


def test_remove_waits_until_the_pod_has_stopped(fake, k8s_backend, k8s_config) -> None:
    """Deleting a Job (propagationPolicy Background) removes the Job at once;
    its pod keeps running for up to terminationGracePeriodSeconds. remove()
    reports the job gone only when no pod is left or its container ended, and
    list_jobs() still lists a job whose pod runs without its Job."""
    from containers.workflow_manager import BackendError
    from fake_api import Script

    fake.graceful = True
    fake.script = Script(hold=True)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    assert k8s_backend.cancel(spec.job_id) is True
    assert fake.jobs == {}  # the Job is gone, its pod is not
    with pytest.raises(BackendError, match="has not stopped"):
        k8s_backend.remove(spec.job_id)
    assert k8s_backend.list_jobs() == [spec.job_id]
    fake.end_termination()
    k8s_backend.remove(spec.job_id)
    assert k8s_backend.list_jobs() == []


def test_remove_of_a_finished_job_is_immediate(fake, k8s_backend, k8s_config) -> None:
    """A pod whose container terminated is not writing: gone even while the
    pod object is still being deleted."""
    from fake_api import Script

    fake.graceful = True
    fake.script = Script(exit_code=0)
    spec = spec_for(k8s_config)
    k8s_backend.submit(spec)
    assert run(k8s_backend.wait(spec.job_id)) == 0
    k8s_backend.remove(spec.job_id)
    assert k8s_backend.list_jobs() == []


def test_app_keeps_a_cancelled_job_while_its_pod_terminates(
    fake, k8s_client, monkeypatch: pytest.MonkeyPatch
) -> None:
    """After a cancel, DELETE (and clean-up) must wait until the pod has
    stopped: until then the workflow may still write the results. Here the
    log stream fails (log reads go through the kubelet), so the app stops
    following while the deleted Job's pod still terminates."""
    import time

    import app as app_module
    from fake_api import Script

    monkeypatch.setattr(app_module, "CANCEL_RETRY_SECONDS", (0.05, 0.05))
    settings = k8s_client.app.state.settings
    fake.graceful = True
    fake.script = Script(lines=["working"], hold=True)
    job_id = submit(k8s_client, upload(k8s_client))
    try:
        wait_for(lambda: bool(fake.calls("GET", "/log")))
        fake.fail_logs = True
        r = k8s_client.post(f"/api/jobs/{job_id}/cancel")
        assert r.status_code == 200, r.text
        wait_for(lambda: fake.jobs == {})
        wait_for(lambda: len(fake.calls("DELETE")) >= 2)  # remove() was tried
        time.sleep(0.5)  # many remove attempts at 0.05 s
        assert k8s_client.delete(f"/api/jobs/{job_id}").status_code == 409
        assert k8s_client.get(f"/api/jobs/{job_id}").json()["container_gone"] == 0
        assert (settings.results_dir / job_id).is_dir()
        assert len(fake.calls("DELETE")) >= 3  # remove() is retried
    finally:
        fake.end_termination()  # also on failure: lets the log follower end
    wait_for(
        lambda: k8s_client.get(f"/api/jobs/{job_id}").json()["container_gone"] == 1
    )
    wait_for(lambda: not k8s_client.app.state.tasks)
    assert k8s_client.delete(f"/api/jobs/{job_id}").status_code == 200
    assert not (settings.results_dir / job_id).exists()


def test_app_start_up_waits_for_a_terminating_pod_of_an_earlier_process(
    tmp_path: Path, fake, k8s_config, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An earlier process cancelled a job and stopped: its Job is deleted, its
    pod still terminates. Reconciliation must not mark the row gone yet."""
    import app as app_module
    from app import create_app
    from containers.kubernetes_backend import KubernetesJobBackend
    from fake_api import Script
    from fastapi.testclient import TestClient
    from settings import Settings
    from store import JobStore

    monkeypatch.setattr(app_module, "RECONCILE_RETRY_SECONDS", (0.05, 0.05))
    settings = Settings.for_data_dir(k8s_config.data_dir, api_token=TOKEN)
    settings.data_dir.mkdir(parents=True, exist_ok=True)
    store = JobStore(settings.db_path)
    store.init()
    job_id = store.create_job("solar", {}, upload_id=None, dem_name="x.tif")
    store.mark_running(job_id)
    store.cancel(job_id)
    (settings.results_dir / job_id).mkdir(parents=True)
    cfg = dataclasses.replace(k8s_config, data_dir=settings.data_dir)
    backend = KubernetesJobBackend("eemt:3.0.0", cfg, instance="inst0123456789ab")
    fake.graceful = True
    fake.script = Script(hold=True)
    backend.submit(spec_for(cfg, job_id=job_id))
    assert backend.cancel(job_id) is True  # the earlier process's cancel
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        try:
            assert c.app.state.reconciled is False
            assert c.delete(f"/api/jobs/{job_id}").status_code == 409
            assert (settings.results_dir / job_id).is_dir()
        finally:
            fake.end_termination()
        wait_for(lambda: c.app.state.reconciled is True)
        assert c.delete(f"/api/jobs/{job_id}").status_code == 200


def test_start_timeout_does_not_apply_once_the_pod_ran(
    fake, k8s_backend, k8s_config
) -> None:
    """F-C-556 follow-up: wait() takes the start timeout from the Job's
    creation only while its pod has never been seen running. A job that ran
    longer than start_timeout and whose pod then vanished (a node drain)
    fails with the reason Kubernetes gives, not "did not start"."""
    import time

    from containers.workflow_manager import BackendError
    from fake_api import Script

    fake.script = Script(hold=True)
    spec = spec_for(k8s_config)  # start_timeout 1 s
    k8s_backend.submit(spec)
    assert run(k8s_backend._started_pod(spec.job_id)) is not None  # running
    time.sleep(1.2)  # ran longer than the start timeout
    name = k8s_backend.job_name(spec.job_id)
    with fake.lock:
        for pod in list(fake.pods):
            del fake.pods[pod]  # drained; the Job has no Failed condition yet

    async def scenario() -> None:
        task = asyncio.create_task(k8s_backend.wait(spec.job_id))
        await asyncio.sleep(0.3)
        assert not task.done(), "wait() gave up before the Job's reason was known"
        with fake.lock:
            fake.jobs[name]["status"] = {
                "conditions": [
                    {
                        "type": "Failed",
                        "status": "True",
                        "reason": "PodFailurePolicy",
                        "message": "pod was deleted by a node drain",
                    }
                ]
            }
        with pytest.raises(BackendError, match="Job failed: PodFailurePolicy"):
            await asyncio.wait_for(task, 5)

    run(scenario())
