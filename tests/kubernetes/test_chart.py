# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The Helm chart docker/kubernetes/helm/eemt, rendered with ``helm template``.

Skipped when ``helm`` is not on PATH (CI installs it; locally the binary from the
digest-pinned alpine/helm image is mounted). Every render is parsed with a YAML
loader that rejects duplicate keys.
"""

from __future__ import annotations

import re
import shutil
import subprocess
from collections.abc import Iterator
from typing import Any

import pytest
from k8s_helpers import REPO_DIR, WEB_DIR

# PyYAML is in the dev lock, not in the workflow image, whose in-image step
# (containers.yml: pytest -m grass tests) collects this file too.
yaml = pytest.importorskip("yaml")

CHART = REPO_DIR / "docker" / "kubernetes" / "helm" / "eemt"
VERSION = (REPO_DIR / "docker" / "VERSION").read_text().strip()

pytestmark = pytest.mark.skipif(shutil.which("helm") is None, reason="no helm CLI")


class StrictLoader(yaml.SafeLoader):
    """SafeLoader that refuses duplicate mapping keys (F-C-384, F-C-401)."""


def _strict_mapping(loader: StrictLoader, node: yaml.MappingNode) -> dict:
    keys = set()
    for key_node, _ in node.value:
        key = loader.construct_object(key_node, deep=True)
        if key in keys:
            raise yaml.constructor.ConstructorError(
                None, None, f"duplicate key {key!r}", key_node.start_mark
            )
        keys.add(key)
    return loader.construct_mapping(node, deep=True)


StrictLoader.add_constructor(
    yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _strict_mapping
)


def helm(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["helm", *args], capture_output=True, text=True, check=False, timeout=120
    )


def render(*sets: str, namespace: str = "eemt", release: str = "eemt") -> list[dict]:
    args = ["template", release, str(CHART), "--namespace", namespace]
    for s in sets:
        args += ["--set", s]
    out = helm(*args)
    assert out.returncode == 0, out.stderr
    return [d for d in yaml.load_all(out.stdout, Loader=StrictLoader) if d]


def one(docs: list[dict], kind: str, suffix: str = "") -> dict:
    found = [
        d for d in docs if d["kind"] == kind and d["metadata"]["name"].endswith(suffix)
    ]
    assert len(found) == 1, (kind, suffix, [d["metadata"]["name"] for d in found])
    return found[0]


def web_container(docs: list[dict]) -> dict:
    dep = one(docs, "Deployment", "-web")
    (c,) = dep["spec"]["template"]["spec"]["containers"]
    return c


def env_of(container: dict) -> dict[str, Any]:
    return {
        e["name"]: e.get("value", e.get("valueFrom")) for e in container.get("env", [])
    }


# --- what is rendered ------------------------------------------------------------


def test_default_objects() -> None:
    """Web Deployment, Service, ServiceAccount, Role(Binding), one claim. Nothing
    write-only (no ConfigMap, F-C-386/F-C-387), no metrics port (F-C-402), no
    CronJob (F-C-376, F-C-377, F-C-408), no Ingress (F-C-383), no autoscaler or
    worker pods by default (F-C-398)."""
    docs = render()
    kinds = sorted((d["kind"], d["metadata"]["name"]) for d in docs)
    assert kinds == [
        ("Deployment", "eemt-web"),
        ("PersistentVolumeClaim", "eemt-data"),
        ("Role", "eemt-jobs"),
        ("RoleBinding", "eemt-jobs"),
        ("Service", "eemt-web"),
        ("ServiceAccount", "eemt-web"),
    ]
    svc = one(docs, "Service")
    assert svc["spec"]["type"] == "ClusterIP"
    assert svc["spec"]["ports"] == [
        {"name": "http", "port": 5000, "targetPort": "http", "protocol": "TCP"}
    ]


def test_names_follow_the_release() -> None:
    docs = render(release="prod")
    names = {d["metadata"]["name"] for d in docs}
    assert names == {"prod-eemt-web", "prod-eemt-data", "prod-eemt-jobs"}
    for d in docs:
        assert d["metadata"]["labels"]["app.kubernetes.io/instance"] == "prod"
        assert d["metadata"]["labels"]["app.kubernetes.io/part-of"] == "eemt"


def test_everything_is_in_the_release_namespace() -> None:
    docs = render(namespace="science")
    for d in docs:
        assert d["metadata"]["namespace"] == "science", d["metadata"]["name"]
    binding = one(docs, "RoleBinding")
    assert binding["subjects"] == [
        {"kind": "ServiceAccount", "name": "eemt-web", "namespace": "science"}
    ]


# --- metadata, versions, images ----------------------------------------------------


def test_licence_and_kubernetes_version() -> None:
    """F-C-404, F-A-006: BSD-3-Clause like LICENSE; kubeVersion that the chart's
    APIs exist in and that accepts provider version suffixes."""
    chart = yaml.safe_load((CHART / "Chart.yaml").read_text())
    assert (REPO_DIR / "LICENSE").read_text().startswith("BSD 3-Clause License")
    assert chart["annotations"]["artifacthub.io/license"] == "BSD-3-Clause"
    assert "MIT" not in (CHART / "Chart.yaml").read_text()
    for v in ("v1.29.4-gke.1043002", "v1.33.1-eks-1234567", "v1.37.0"):
        out = helm("template", "eemt", str(CHART), "--kube-version", v)
        assert out.returncode == 0, (v, out.stderr)
    old = helm("template", "eemt", str(CHART), "--kube-version", "v1.22.0")
    assert old.returncode != 0


def test_images_follow_docker_version() -> None:
    """F-A-028, F-C-397: eemt-web:<docker/VERSION> and eemt:<docker/VERSION>, the
    tags docker/build.sh gives; a registry prefix applies to both."""
    chart = yaml.safe_load((CHART / "Chart.yaml").read_text())
    assert chart["appVersion"] == VERSION and chart["version"] == VERSION
    c = web_container(render())
    assert c["image"] == f"eemt-web:{VERSION}"
    assert env_of(c)["EEMT_WORKFLOW_IMAGE"] == f"eemt:{VERSION}"

    c = web_container(render("image.registry=ghcr.io/example/"))
    assert c["image"] == f"ghcr.io/example/eemt-web:{VERSION}"
    assert env_of(c)["EEMT_WORKFLOW_IMAGE"] == f"ghcr.io/example/eemt:{VERSION}"
    text = "".join(p.read_text() for p in CHART.rglob("*") if p.is_file())
    for old in ("eemt-web:2.0", 'tag: "2.0"', "ubuntu24.04", "eemt-web:latest"):
        assert old not in text, old


# --- RBAC ---------------------------------------------------------------------------


def test_rbac_is_namespaced_and_limited_to_jobs_pods_and_logs() -> None:
    """F-C-382: no ClusterRole, no Secrets, no wildcards; only the web pod has a
    service-account token."""
    docs = render()
    assert not [d for d in docs if d["kind"].startswith("Cluster")]
    role = one(docs, "Role")
    assert role["rules"] == [
        {
            "apiGroups": ["batch"],
            "resources": ["jobs"],
            "verbs": ["create", "get", "list", "delete"],
        },
        {"apiGroups": [""], "resources": ["pods"], "verbs": ["list"]},
        {"apiGroups": [""], "resources": ["pods/log"], "verbs": ["get"]},
    ]
    binding = one(docs, "RoleBinding")
    assert binding["roleRef"]["name"] == role["metadata"]["name"]
    sa = one(docs, "ServiceAccount")
    assert sa["automountServiceAccountToken"] is False
    pod = one(docs, "Deployment", "-web")["spec"]["template"]["spec"]
    assert pod["serviceAccountName"] == sa["metadata"]["name"]
    assert pod["automountServiceAccountToken"] is True


def _rbac(method: str, path: str) -> tuple[str, str, str]:
    """(apiGroup, resource, verb) that a Kubernetes API request needs."""
    parts = path.strip("/").split("/")
    if parts[0] == "apis":  # /apis/<group>/<version>/namespaces/<ns>/<res>[/<name>]
        group, rest = parts[1], parts[5:]
    else:  # /api/v1/namespaces/<ns>/<res>[/<name>[/<sub>]]
        group, rest = "", parts[4:]
    resource = rest[0] + ("/" + rest[2] if len(rest) > 2 else "")
    named = len(rest) > 1
    verb = {
        ("POST", False): "create",
        ("GET", False): "list",
        ("GET", True): "get",
        ("DELETE", True): "delete",
    }[(method, named)]
    return group, resource, verb


def test_role_allows_every_call_the_backend_makes(
    fake, k8s_backend, k8s_config
) -> None:
    """Drive the Job backend through a whole job against the fake API, then check
    that the rendered Role grants every (group, resource, verb) it used."""
    import asyncio
    import dataclasses

    from containers.workflow_manager import BackendError, JobSpec
    from fake_api import Script

    fake.script = Script(lines=["x"], exit_code=0)
    data = k8s_config.data_dir
    spec = JobSpec(
        job_id="f" * 32,
        workflow="solar",
        dem_path=data / "uploads" / "dem.tif",
        output_dir=data / "results" / ("f" * 32),
        step_minutes=15,
        linke=1.9,
        albedo=0.2,
        num_threads=1,
    )

    async def lifecycle() -> None:
        k8s_backend.status()
        k8s_backend.submit(spec)
        _ = [line async for line in k8s_backend.follow(spec.job_id)]
        await k8s_backend.wait(spec.job_id)
        k8s_backend.list_jobs()
        k8s_backend.cancel(spec.job_id)
        k8s_backend.remove(spec.job_id)
        # A Job whose pod never appears: wait() reads the Job itself.
        fake.script = Script(no_pod=True)
        failed = dataclasses.replace(spec, job_id="0" * 32)
        k8s_backend.submit(failed)
        with pytest.raises(BackendError):
            await k8s_backend.wait(failed.job_id)

    asyncio.run(lifecycle())
    used = {_rbac(r.method, r.path) for r in fake.requests}
    granted = {
        (group, resource, verb)
        for rule in one(render(), "Role")["rules"]
        for group in rule["apiGroups"]
        for resource in rule["resources"]
        for verb in rule["verbs"]
    }
    assert used <= granted, used - granted
    assert used == granted, granted - used  # nothing granted that is not used


# --- the web pod --------------------------------------------------------------------


def test_web_pod_security_and_start() -> None:
    """F-C-370: the web container starts with the image's own command (python
    /app/app.py: no startup.sh, no cron), non-root with a read-only root
    filesystem and a writable /tmp, and is probed on /health."""
    dep = one(render(), "Deployment", "-web")
    assert dep["spec"]["replicas"] == 1
    assert dep["spec"]["strategy"] == {"type": "Recreate"}
    pod = dep["spec"]["template"]["spec"]
    assert pod["securityContext"]["runAsNonRoot"] is True
    assert pod["securityContext"]["runAsUser"] == 1000
    assert pod["securityContext"]["seccompProfile"] == {"type": "RuntimeDefault"}
    (c,) = pod["containers"]
    assert "command" not in c and "args" not in c
    assert "EEMT_CLEANUP_ENABLED" not in env_of(c)
    assert c["securityContext"] == {
        "allowPrivilegeEscalation": False,
        "readOnlyRootFilesystem": True,
        "capabilities": {"drop": ["ALL"]},
    }
    mounts = {m["mountPath"]: m["name"] for m in c["volumeMounts"]}
    assert mounts == {"/data": "data", "/tmp": "tmp"}
    for probe in ("readinessProbe", "livenessProbe"):
        assert c[probe]["httpGet"] == {"path": "/health", "port": "http"}
        # F-C-549: an explicit timeout, not the 1 s default.
        assert c[probe]["timeoutSeconds"] >= 5, probe
    assert not pod.get("initContainers")
    assert "nodeSelector" not in pod


def test_web_pod_runs_jobs_on_the_shared_claim() -> None:
    """F-C-371, F-C-378, F-C-380: Kubernetes backend; the database, uploads and
    results all live under EEMT_DATA_DIR, which is where the claim is mounted
    (once, no subPath); Job pods get the same claim and user."""
    docs = render()
    c = web_container(docs)
    env = env_of(c)
    assert env["EEMT_BACKEND"] == "kubernetes"
    assert env["EEMT_HOST"] == "0.0.0.0" and env["EEMT_PORT"] == "5000"
    assert "EEMT_DB_PATH" not in env  # default: $EEMT_DATA_DIR/jobs.db
    (data,) = [m for m in c["volumeMounts"] if m["name"] == "data"]
    assert env["EEMT_DATA_DIR"] == data["mountPath"] and "subPath" not in data
    pvc = one(docs, "PersistentVolumeClaim")
    pod = one(docs, "Deployment", "-web")["spec"]["template"]["spec"]
    (vol,) = [v for v in pod["volumes"] if v["name"] == "data"]
    assert vol["persistentVolumeClaim"]["claimName"] == pvc["metadata"]["name"]
    assert env["EEMT_K8S_PVC"] == pvc["metadata"]["name"]
    assert env["EEMT_K8S_NAMESPACE"] == {
        "fieldRef": {"fieldPath": "metadata.namespace"}
    }
    assert env["EEMT_CONTAINER_USER"] == "1000:1000"


def test_job_settings_reach_the_backend() -> None:
    env = env_of(
        web_container(
            render(
                "jobs.memory=2Gi",
                "jobs.maxCpus=2",
                "jobs.ttlSecondsAfterFinished=1000000",
                "jobs.startTimeoutSeconds=60",
                "image.pullPolicy=Never",
                "web.maxUploadMB=100",
                "podSecurityContext.runAsUser=2000",
                "podSecurityContext.runAsGroup=3000",
            )
        )
    )
    assert env["EEMT_JOB_MEMORY"] == "2Gi"
    assert env["EEMT_K8S_MAX_CPUS"] == "2"
    assert env["EEMT_K8S_JOB_TTL_SECONDS"] == "1000000"
    assert env["EEMT_K8S_START_TIMEOUT_SECONDS"] == "60"
    assert env["EEMT_K8S_IMAGE_PULL_POLICY"] == "Never"
    assert env["EEMT_MAX_UPLOAD_MB"] == "100"
    assert env["EEMT_CONTAINER_USER"] == "2000:3000"


def test_every_variable_the_chart_sets_is_read_by_the_app() -> None:
    """F-C-387: no injected setting that nothing reads."""
    code = "".join(
        (WEB_DIR / name).read_text()
        for name in ("settings.py", "app.py", "containers/kubernetes_backend.py")
    )
    env = env_of(web_container(render("apiToken.existingSecret=tok")))
    for name in env:
        assert re.search(rf"\b{name}\b", code), name


def test_api_token_comes_from_a_secret_reference_only() -> None:
    assert "EEMT_API_TOKEN" not in env_of(web_container(render()))
    env = env_of(web_container(render("apiToken.existingSecret=my-token")))
    assert env["EEMT_API_TOKEN"] == {
        "secretKeyRef": {"name": "my-token", "key": "token"}
    }
    docs = render("apiToken.existingSecret=my-token")
    assert not [d for d in docs if d["kind"] == "Secret"]


# --- storage ------------------------------------------------------------------------


def test_one_read_write_once_claim_kept_on_uninstall() -> None:
    """F-C-410, F-C-411, F-C-379: RWO (what kind/k3s/cloud block storage give),
    kept on `helm uninstall`; Job pods are pinned to the web pod's node."""
    docs = render()
    pvc = one(docs, "PersistentVolumeClaim")
    assert pvc["spec"]["accessModes"] == ["ReadWriteOnce"]
    assert pvc["metadata"]["annotations"] == {"helm.sh/resource-policy": "keep"}
    assert "storageClassName" not in pvc["spec"]
    assert pvc["spec"]["resources"]["requests"]["storage"] == "20Gi"
    env = env_of(web_container(docs))
    assert env["EEMT_K8S_NODE_NAME"] == {"fieldRef": {"fieldPath": "spec.nodeName"}}


def test_read_write_many_lets_jobs_run_anywhere() -> None:
    docs = render(
        "persistence.accessMode=ReadWriteMany",
        "persistence.storageClass=nfs",
        "persistence.keep=false",
    )
    pvc = one(docs, "PersistentVolumeClaim")
    assert pvc["spec"]["accessModes"] == ["ReadWriteMany"]
    assert pvc["spec"]["storageClassName"] == "nfs"
    assert "annotations" not in pvc["metadata"]
    assert "EEMT_K8S_NODE_NAME" not in env_of(web_container(docs))
    none = one(render("persistence.storageClass=-"), "PersistentVolumeClaim")
    assert none["spec"]["storageClassName"] == ""


def test_existing_claim() -> None:
    docs = render("persistence.existingClaim=shared-nfs")
    assert not [d for d in docs if d["kind"] == "PersistentVolumeClaim"]
    assert env_of(web_container(docs))["EEMT_K8S_PVC"] == "shared-nfs"


# --- values ---------------------------------------------------------------------------


def _leaves(obj: Any, prefix: str = "") -> Iterator[str]:
    if isinstance(obj, dict) and obj:
        for k, v in obj.items():
            yield from _leaves(v, f"{prefix}.{k}" if prefix else k)
    else:
        yield prefix


def test_every_value_is_used_by_a_template() -> None:
    """F-C-385, F-C-387: no key without a consumer. A key counts as used when it,
    or a map that contains it and is passed whole to toYaml, is referenced."""
    values = yaml.safe_load((CHART / "values.yaml").read_text())
    templates = "".join(p.read_text() for p in (CHART / "templates").iterdir())
    for leaf in _leaves(values):
        parts = leaf.split(".")
        prefixes = [".".join(parts[:i]) for i in range(len(parts), 0, -1)]
        used = any(
            re.search(rf"\.Values\.{re.escape(p)}\b(?![.\w])", templates)
            for p in prefixes
        )
        # image.web/image.workflow are passed as (dict "image" .Values.image.web).
        assert used, leaf


@pytest.mark.parametrize(
    "bad",
    [
        "foo=1",
        "web.replicas=2",
        "persistence.accessMode=ReadWriteOncePod",
        "image.pullPolicy=Sometimes",
        "podSecurityContext.runAsUser=0",
        "jobs.memory=lots",
        "service.port=0",
        # Options of the old chart that did nothing or broke the render: refused
        # now instead of silently ignored (F-C-383, F-C-385, F-C-402).
        "ingress.enabled=true",
        "global.eemt.resourceStrategy=minimal",
        "monitoring.prometheus.enabled=true",
    ],
)
def test_schema_rejects_unknown_and_invalid_values(bad: str) -> None:
    out = helm("template", "eemt", str(CHART), "--set", bad)
    assert out.returncode != 0, bad


def test_strict_yaml_with_every_option() -> None:
    render(
        "image.registry=r.example",
        "image.pullSecrets={a,b}",
        "apiToken.existingSecret=t",
        "web.nodeSelector.disk=ssd",
        "web.tolerations[0].key=k",
        "web.tolerations[0].operator=Exists",
        "persistence.accessMode=ReadWriteMany",
        "persistence.storageClass=nfs",
        "service.type=NodePort",
    )


# --- documentation ------------------------------------------------------------------


def test_readme_and_notes_match_the_render() -> None:
    """F-C-403, F-C-377: the commands in the chart README and NOTES use the names,
    port and data directory the chart renders; the clean-up runs on the web pod's
    own data directory (so on the same database)."""
    docs = render()
    data_dir = env_of(web_container(docs))["EEMT_DATA_DIR"]
    readme = (CHART / "README.md").read_text()
    notes = (CHART / "templates" / "NOTES.txt").read_text()
    for text in (readme,):
        assert "service/eemt-web 5000:5000" in text
        assert f"cleanup_jobs.py --data-dir {data_dir}" in text
        assert "delete pvc eemt-data" in text
    assert "cleanup_jobs.py --data-dir {{ $data }}" in notes
    assert (
        'define "eemt.dataDir" -}}\n' + data_dir
        in (CHART / "templates" / "_helpers.tpl").read_text()
    )
    for stale in (
        "deploy.sh",
        "cleanup.sh",
        "NetworkPolicy",
        "Prometheus",
        "eemt-web 9123",
    ):
        assert stale not in readme, stale
    out = helm("install", "eemt", str(CHART), "--dry-run=client", "-n", "eemt")
    if out.returncode == 0:  # helm 3.13+/4: client-side dry run needs no cluster
        assert "port-forward service/eemt-web 5000:5000" in out.stdout
        assert f"cleanup_jobs.py --data-dir {data_dir}" in out.stdout


# --- optional Work Queue workers ----------------------------------------------------

WORKERS = (
    "workQueue.workers.enabled=true",
    "workQueue.workers.managerHost=manager.example.org",
    "workQueue.workers.passwordSecret=eemt-wq-password",
)


def worker_pod(*sets: str) -> dict:
    return one(render(*WORKERS, *sets), "Deployment", "-wq-worker")["spec"]["template"][
        "spec"
    ]


def test_workers_are_off_by_default_and_need_a_manager_and_a_password() -> None:
    assert not [d for d in render() if d["metadata"]["name"].endswith("-wq-worker")]
    for missing, word in (
        (WORKERS[:1] + WORKERS[2:], "managerHost"),
        (WORKERS[:2], "passwordSecret"),
    ):
        args = ["template", "eemt", str(CHART)]
        for s in missing:
            args += ["--set", s]
        out = helm(*args)
        assert out.returncode != 0 and word in out.stderr, out.stderr
    out = helm(
        "template",
        "eemt",
        str(CHART),
        *sum((["--set", s] for s in WORKERS), []),
        "--set",
        "workQueue.workers.resources.limits=null",
    )
    assert out.returncode != 0 and "limits" in out.stderr


def test_worker_connects_to_the_manager_with_a_password() -> None:
    """F-C-372, F-C-373: host and port as two arguments, a password file from the
    user's Secret, no catalog lookup by project name, no --single-shot under a
    Deployment; no service-account token in worker pods."""
    pod = worker_pod()
    (c,) = pod["containers"]
    args = c["args"]
    assert args[0] == "work_queue_worker"
    assert args[-2:] == ["manager.example.org", "9123"]
    assert "--password=/etc/eemt-wq/password" in args
    for banned in (
        "-M",
        "--master-name",
        "--manager-name",
        "-C",
        "--catalog",
        "--single-shot",
    ):
        assert not any(a == banned or a.startswith(banned + "=") for a in args), banned
    (pw,) = [v for v in pod["volumes"] if v["name"] == "password"]
    assert pw["secret"]["secretName"] == "eemt-wq-password"
    assert pw["secret"]["items"] == [{"key": "password", "path": "password"}]
    mounts = {m["name"]: m for m in c["volumeMounts"]}
    assert mounts["password"]["mountPath"] == "/etc/eemt-wq"
    assert mounts["password"]["readOnly"] is True
    assert pod["automountServiceAccountToken"] is False
    assert pod["securityContext"]["runAsNonRoot"] is True
    assert c["securityContext"]["capabilities"] == {"drop": ["ALL"]}


def test_worker_advertises_its_own_limits() -> None:
    """F-C-409: cores, memory and disk come from the container's limits."""
    (c,) = worker_pod()["containers"]
    env = env_of(c)
    assert env["WQ_CORES"]["resourceFieldRef"]["resource"] == "limits.cpu"
    assert env["WQ_MEMORY_MB"]["resourceFieldRef"] == {
        "containerName": "worker",
        "resource": "limits.memory",
        "divisor": "1Mi",
    }
    assert env["WQ_DISK_MB"]["resourceFieldRef"]["resource"] == (
        "limits.ephemeral-storage"
    )
    assert "--cores=$(WQ_CORES)" in c["args"]
    assert "--memory=$(WQ_MEMORY_MB)" in c["args"]
    assert "--disk=$(WQ_DISK_MB)" in c["args"]


def test_worker_has_no_hardcoded_grass_paths_hooks_or_placement() -> None:
    """F-C-374, F-C-375, F-C-405, F-C-398: no init container that cannot fail, no
    GISBASE (the image defines it), no preStop that kills itself, no required
    node label, replicas as given and no autoscaler."""
    docs = render(*WORKERS, "workQueue.workers.replicas=3")
    dep = one(docs, "Deployment", "-wq-worker")
    assert dep["spec"]["replicas"] == 3
    assert not [d for d in docs if d["kind"] == "HorizontalPodAutoscaler"]
    pod = dep["spec"]["template"]["spec"]
    (c,) = pod["containers"]
    assert not pod.get("initContainers")
    assert "nodeSelector" not in pod
    assert "lifecycle" not in c
    assert not [n for n in env_of(c) if "GISBASE" in n or "GRASS" in n]
    assert c["image"] == f"eemt:{VERSION}"


def test_worker_gpu_limits_merge_with_the_others() -> None:
    """F-C-384: a GPU limit is part of the one limits map (strict YAML render)."""
    (c,) = worker_pod("workQueue.workers.resources.limits.nvidia\\.com/gpu=1")[
        "containers"
    ]
    assert c["resources"]["limits"] == {
        "cpu": "2",
        "memory": "4Gi",
        "ephemeral-storage": "20Gi",
        "nvidia.com/gpu": 1,
    }


# --- Job pods: pull secrets, scheduling, security context (F-C-551) ----------------


def render_values(tmp_path, values: dict) -> list[dict]:
    path = tmp_path / "values.yaml"
    path.write_text(yaml.safe_dump(values))
    out = helm("template", "eemt", str(CHART), "--namespace", "eemt", "-f", str(path))
    assert out.returncode == 0, out.stderr
    return [d for d in yaml.load_all(out.stdout, Loader=StrictLoader) if d]


def job_pod_from_render(tmp_path, docs: list[dict]) -> dict:
    """The pod spec of a Job the web pod would create from this render's env."""
    import sys

    sys.path.insert(0, str(WEB_DIR))
    from containers.kubernetes_backend import KubernetesJobBackend, kubernetes_backend
    from containers.workflow_manager import JobSpec

    env = {k: v for k, v in env_of(web_container(docs)).items() if isinstance(v, str)}
    env.update(KUBERNETES_SERVICE_HOST="10.0.0.1", EEMT_K8S_NAMESPACE="eemt")
    data = tmp_path / "data"
    backend: KubernetesJobBackend = kubernetes_backend(
        "eemt:test",
        data,
        data / "jobs.db",
        memory=env["EEMT_JOB_MEMORY"],
        container_user=env["EEMT_CONTAINER_USER"],
        env=env,
        sa_dir=tmp_path / "no-sa",
    )
    spec = JobSpec(
        "a" * 32,
        "solar",
        data / "uploads" / ("b" * 32 + ".tif"),
        data / "results" / ("a" * 32),
        15.0,
        1.9,
        0.2,
        2,
    )
    return backend.job_manifest(spec)["spec"]["template"]["spec"]


TOLERATE_GPU = {"key": "gpu", "operator": "Exists", "effect": "NoSchedule"}
TOLERATE_BATCH = {"key": "batch", "operator": "Equal", "value": "yes"}


def test_job_pods_get_pull_secrets_tolerations_and_placement(tmp_path) -> None:
    """F-C-551: image.pullSecrets reach Job pods (they pull the workflow image from
    the same registry); web.tolerations too (with ReadWriteOnce they are pinned to
    the web pod's node), plus jobs.tolerations, jobs.nodeSelector, jobs.affinity
    and the pod user's fsGroup."""
    affinity = {
        "podAntiAffinity": {
            "preferredDuringSchedulingIgnoredDuringExecution": [
                {
                    "weight": 10,
                    "podAffinityTerm": {
                        "topologyKey": "kubernetes.io/hostname",
                        "labelSelector": {"matchLabels": {"app": "x"}},
                    },
                }
            ]
        }
    }
    docs = render_values(
        tmp_path,
        {
            "image": {"registry": "r.example/eemt", "pullSecrets": ["regcred", "b"]},
            "web": {"tolerations": [TOLERATE_GPU], "nodeSelector": {"disk": "ssd"}},
            "jobs": {
                "tolerations": [TOLERATE_BATCH],
                "nodeSelector": {"pool": "batch"},
                "affinity": affinity,
            },
            "podSecurityContext": {
                "runAsUser": 2000,
                "runAsGroup": 3000,
                "fsGroup": 4000,
            },
        },
    )
    web = one(docs, "Deployment", "-web")["spec"]["template"]["spec"]
    assert web["imagePullSecrets"] == [{"name": "regcred"}, {"name": "b"}]
    pod = job_pod_from_render(tmp_path, docs)
    assert pod["imagePullSecrets"] == [{"name": "regcred"}, {"name": "b"}]
    assert pod["tolerations"] == [TOLERATE_GPU, TOLERATE_BATCH]
    assert pod["nodeSelector"] == {"pool": "batch"}
    assert pod["affinity"]["podAntiAffinity"] == affinity["podAntiAffinity"]
    sc = pod["securityContext"]
    assert (sc["runAsUser"], sc["runAsGroup"], sc["fsGroup"]) == (2000, 3000, 4000)
    assert sc["runAsNonRoot"] is True
    (c,) = pod["containers"]
    assert c["image"] == "eemt:test"


def test_job_pods_by_default(tmp_path) -> None:
    """Defaults: no pull secret, toleration, selector or extra affinity; the
    fsGroup of the web pod; a ReadWriteOnce node pin is only in the web pod's env
    (spec.nodeName), so it is absent from this offline render."""
    docs = render()
    env = env_of(web_container(docs))
    for name in (
        "EEMT_K8S_IMAGE_PULL_SECRETS",
        "EEMT_K8S_TOLERATIONS",
        "EEMT_K8S_NODE_SELECTOR",
        "EEMT_K8S_AFFINITY",
    ):
        assert name not in env, name
    assert env["EEMT_K8S_FS_GROUP"] == "1000"
    pod = job_pod_from_render(tmp_path, docs)
    for key in ("imagePullSecrets", "tolerations", "nodeSelector", "affinity"):
        assert key not in pod, key
    assert pod["securityContext"]["fsGroup"] == 1000


@pytest.mark.parametrize(
    "bad",
    [
        "jobs.nodeSelector=x",
        "jobs.tolerations=x",
        "jobs.affinity=x",
        "jobs.placement=x",
    ],
)
def test_schema_checks_the_job_scheduling_values(bad: str) -> None:
    out = helm("template", "eemt", str(CHART), "--set", bad)
    assert out.returncode != 0, bad


def test_readme_documents_job_pod_settings() -> None:
    readme = (CHART / "README.md").read_text()
    for key in ("jobs.nodeSelector", "jobs.tolerations", "jobs.affinity"):
        assert f"`{key}`" in readme, key
    assert "(web pod and Job pods)" in readme
