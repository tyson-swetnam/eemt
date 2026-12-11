# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""docker/kubernetes holds the Helm chart only.

The hand-written manifests, the deploy/cleanup/validate scripts, the committed
render and the kubeconfig example are gone (F-C-381, F-C-388..F-C-396, F-C-399,
F-C-400, F-C-407, F-C-412, F-C-413), and no ELF executable is tracked anywhere
(F-C-406: a kind binary used to be committed there).
"""

from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path

from k8s_helpers import REPO_DIR

K8S = REPO_DIR / "docker" / "kubernetes"
# Directories that are build output or caches, never tracked.
UNTRACKED = {".git", "site", "target", ".lake", "node_modules", "__pycache__"}


def _files() -> list[Path]:
    if shutil.which("git") and (REPO_DIR / ".git").exists():
        out = subprocess.run(
            ["git", "-C", str(REPO_DIR), "ls-files", "-z"],
            capture_output=True,
            check=False,
        )
        if out.returncode == 0:
            return [REPO_DIR / p for p in out.stdout.decode().split("\0") if p]
    return [
        p
        for p in REPO_DIR.rglob("*")
        if p.is_file() and not UNTRACKED.intersection(p.relative_to(REPO_DIR).parts)
    ]


def test_only_the_chart_and_its_tools_remain() -> None:
    allowed_top = {"helm", "README.md", "check-chart.sh"}
    present = {p.relative_to(K8S).parts[0] for p in K8S.rglob("*") if p.is_file()}
    assert present <= allowed_top, present - allowed_top
    for gone in (
        "deploy.sh",
        "cleanup.sh",
        "validate-deployment.sh",
        "eemt-manifests.yaml",
        "kubeconfig-example.yaml",
        "manifests",
        "kind",
    ):
        assert not (K8S / gone).exists(), gone


def test_no_elf_executables_are_tracked() -> None:
    elf = []
    for path in _files():
        try:
            with path.open("rb") as fh:
                if fh.read(4) == b"\x7fELF":
                    elf.append(str(path.relative_to(REPO_DIR)))
        except (FileNotFoundError, IsADirectoryError, PermissionError):
            continue
    assert elf == []


def test_chart_check_script_pins_its_tools() -> None:
    """check-chart.sh runs helm and kubeconform from digest-pinned images and
    validates strictly (replaces validate-deployment.sh, F-C-395, F-C-396)."""
    script = (K8S / "check-chart.sh").read_text()
    assert "set -euo pipefail" in script
    images = re.findall(r'_IMAGE="([^"]+)"', script)
    assert len(images) == 2
    for image in images:
        assert re.search(r"@sha256:[0-9a-f]{64}$", image), image
    assert "helm lint --strict" in script
    assert "-strict" in script.replace("lint --strict", "")
    assert (K8S / "check-chart.sh").stat().st_mode & 0o111
