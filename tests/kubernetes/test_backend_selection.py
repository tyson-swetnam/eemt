# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT_BACKEND picks the execution backend: docker (default) or kubernetes."""

from __future__ import annotations

from pathlib import Path

import pytest
from k8s_helpers import WEB_DIR


def _sa(tmp_path: Path) -> Path:
    sa = tmp_path / "sa"
    sa.mkdir()
    (sa / "token").write_text("t\n")
    (sa / "ca.crt").write_text("ca\n")
    (sa / "namespace").write_text("science\n")
    return sa


def test_setting_defaults_to_docker_and_rejects_others(tmp_path: Path) -> None:
    from settings import Settings, SettingsError

    base = {"EEMT_DATA_DIR": str(tmp_path)}
    assert Settings.from_env(base).backend == "docker"
    assert Settings.from_env({**base, "EEMT_BACKEND": "Kubernetes"}).backend == (
        "kubernetes"
    )
    with pytest.raises(SettingsError, match="EEMT_BACKEND"):
        Settings.from_env({**base, "EEMT_BACKEND": "slurm"})


def test_docker_backend_by_default(tmp_path: Path) -> None:
    from app import build_backend
    from containers.workflow_manager import DockerCliBackend
    from settings import Settings

    settings = Settings.from_env({"EEMT_DATA_DIR": str(tmp_path)})
    assert isinstance(build_backend(settings), DockerCliBackend)


def test_kubernetes_backend_from_the_pod_environment(tmp_path: Path) -> None:
    from app import build_backend
    from containers.kubernetes_backend import KubernetesJobBackend
    from settings import Settings

    env = {
        "EEMT_DATA_DIR": str(tmp_path / "data"),
        "EEMT_BACKEND": "kubernetes",
        "EEMT_WORKFLOW_IMAGE": "registry.example/eemt:3.0.0",
        "EEMT_JOB_MEMORY": "2g",
        "EEMT_CONTAINER_USER": "1000:1000",
        "KUBERNETES_SERVICE_HOST": "10.96.0.1",
        "KUBERNETES_SERVICE_PORT": "443",
        "EEMT_K8S_PVC": "rel-eemt-data",
    }
    settings = Settings.from_env(env)
    backend = build_backend(settings, env=env, sa_dir=_sa(tmp_path))
    assert isinstance(backend, KubernetesJobBackend)
    assert backend.image == "registry.example/eemt:3.0.0"
    cfg = backend.config
    assert cfg.namespace == "science" and cfg.pvc == "rel-eemt-data"
    assert cfg.data_dir == settings.data_dir and cfg.memory == "2Gi"
    assert cfg.api_server == "https://10.96.0.1:443"


def test_kubernetes_outside_a_cluster_fails_instead_of_falling_back(
    tmp_path: Path,
) -> None:
    from app import build_backend
    from containers.workflow_manager import BackendError
    from settings import Settings

    env = {"EEMT_DATA_DIR": str(tmp_path), "EEMT_BACKEND": "kubernetes"}
    with pytest.raises(BackendError, match="KUBERNETES_SERVICE_HOST"):
        build_backend(Settings.from_env(env), env=env, sa_dir=_sa(tmp_path))


def test_status_page_names_the_backend_and_an_unchecked_image() -> None:
    js = (WEB_DIR / "static" / "app.js").read_text()
    assert "st.backend === 'kubernetes' ? 'Kubernetes' : 'Docker'" in js
    assert "st.image_exists === null ? unknown" in js
