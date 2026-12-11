# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Fixtures for the Kubernetes tests.

No test here talks to a real cluster. The Job backend is exercised against
:class:`fake_api.FakeKubernetes`, an HTTP server on 127.0.0.1 that answers the few
API calls the backend makes. Chart tests render the Helm chart with ``helm`` when it
is on PATH and skip otherwise.
"""

from __future__ import annotations

import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
WEB = REPO / "web-interface"
HERE = Path(__file__).resolve().parent
for p in (WEB, REPO / "src", HERE):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from k8s_helpers import NAMESPACE, PVC  # noqa: E402


@pytest.fixture
def fake() -> Iterator:
    from fake_api import FakeKubernetes

    with FakeKubernetes(NAMESPACE) as server:
        yield server


@pytest.fixture
def k8s_config(tmp_path: Path, fake):
    from containers.kubernetes_backend import KubernetesConfig

    token = tmp_path / "sa" / "token"
    token.parent.mkdir()
    token.write_text("sa-token-1\n")
    return KubernetesConfig(
        api_server=fake.url,
        namespace=NAMESPACE,
        token_file=token,
        ca_file=None,
        pvc=PVC,
        data_dir=tmp_path / "data",
        run_as_user=1000,
        run_as_group=1000,
        memory="2Gi",
        max_cpus=4,
        ttl_seconds=600,
        start_timeout=1.0,
        poll_interval=0.01,
    )


@pytest.fixture
def k8s_backend(k8s_config):
    from containers.kubernetes_backend import KubernetesJobBackend

    return KubernetesJobBackend("eemt:3.0.0", k8s_config, instance="inst0123456789ab")
