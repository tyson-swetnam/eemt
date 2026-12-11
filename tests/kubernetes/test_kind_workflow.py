# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The kind end-to-end job of .github/workflows/kubernetes.yml can fail (F-C-552).

There is no cluster here: the step that waits for the submitted job is run with
bash against stub ``curl`` and ``kubectl`` executables, once for each terminal
status. A failed or cancelled job must fail the step, after its record and log are
printed; a completed one must pass. No step of the kind job may be
``continue-on-error``.
"""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from k8s_helpers import REPO_DIR

yaml = pytest.importorskip("yaml")

WORKFLOW = REPO_DIR / ".github" / "workflows" / "kubernetes.yml"
TERMINAL_STEP = "The job reaches a terminal state and its log is served"
JOB_ID = "f" * 32

CURL = r"""#!/usr/bin/env bash
# Stub curl: answers the web API from $STUB_DIR.
url=""
for a in "$@"; do case "$a" in http*) url="$a" ;; esac; done
case "$url" in
  */logs*) cat "$STUB_DIR/log.txt" ;;
  */api/jobs/*) printf '{"id": "%s", "status": "%s", "error_message": "%s"}\n' \
      "$JOB_ID" "$(cat "$STUB_DIR/status")" "stub error text" ;;
  *) exit 22 ;;
esac
"""
KUBECTL = "#!/usr/bin/env bash\nexit 0\n"  # `get jobs ... -o name`: none left
SLEEP = "#!/usr/bin/env bash\nexit 0\n"


def kind_steps() -> list[dict]:
    wf = yaml.safe_load(WORKFLOW.read_text())
    return wf["jobs"]["kind"]["steps"]


def step(name: str) -> dict:
    (found,) = [s for s in kind_steps() if s.get("name") == name]
    return found


def run_step(tmp_path: Path, status: str, log: str = "workflow output\n"):
    bindir = tmp_path / "bin"
    bindir.mkdir()
    for name, text in (("curl", CURL), ("kubectl", KUBECTL), ("sleep", SLEEP)):
        (bindir / name).write_text(text)
        (bindir / name).chmod(0o755)
    (tmp_path / "status").write_text(status)
    (tmp_path / "log.txt").write_text(log)
    runner = tmp_path / "runner"
    runner.mkdir()
    script = tmp_path / "step.sh"
    script.write_text(step(TERMINAL_STEP)["run"])
    env = {
        "PATH": f"{bindir}{os.pathsep}{os.environ.get('PATH', '')}",
        "STUB_DIR": str(tmp_path),
        "JOB_ID": JOB_ID,
        "NS": "eemt",
        "RUNNER_TEMP": str(runner),
        "GITHUB_ENV": str(tmp_path / "github_env"),
    }
    # GitHub runs `shell: bash` steps as `bash --noprofile --norc -eo pipefail`.
    return subprocess.run(
        ["bash", "--noprofile", "--norc", "-eo", "pipefail", str(script)],
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


pytestmark = pytest.mark.skipif(shutil.which("bash") is None, reason="no bash")


def test_no_kind_step_is_continue_on_error() -> None:
    for s in kind_steps():
        assert not s.get("continue-on-error"), s.get("name")


@pytest.mark.parametrize("status", ["failed", "cancelled"])
def test_a_failed_or_cancelled_job_fails_the_step_after_its_logs(
    tmp_path: Path, status: str
) -> None:
    out = run_step(tmp_path, status, log="the workflow said why\n")
    assert out.returncode != 0, out.stdout + out.stderr
    assert "::error::" in out.stdout
    assert status in out.stdout
    # The record and the log are printed before the step fails.
    assert "stub error text" in out.stdout
    assert "the workflow said why" in out.stdout


def test_a_completed_job_passes_the_step(tmp_path: Path) -> None:
    out = run_step(tmp_path, "completed")
    assert out.returncode == 0, out.stdout + out.stderr
    assert "STATUS=completed" in (tmp_path / "github_env").read_text()


def test_a_completed_job_with_an_empty_log_fails(tmp_path: Path) -> None:
    out = run_step(tmp_path, "completed", log="")
    assert out.returncode != 0
    assert "empty job log" in out.stdout


def test_outputs_step_requires_completed_and_geotiffs() -> None:
    s = step("The job completed with outputs")
    assert '"$STATUS" != completed' in s["run"]
    assert "exit 1" in s["run"]
    assert 'endswith(".tif")' in s["run"]


def test_header_has_no_stale_wave_note() -> None:
    header = WORKFLOW.read_text().split("\nname:", 1)[0]
    assert "continue-on-error" not in header
    assert "wave 2" not in header.lower()
    assert "fails" in header
