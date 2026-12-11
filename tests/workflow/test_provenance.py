# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Provenance sidecar: reuse of an output tree only with identical code, parameters
and inputs (src/eemt_workflow/provenance.py)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from eemt_workflow import provenance
from eemt_workflow.layout import JOB_LOG, PROVENANCE, WORK
from eemt_workflow.provenance import Provenance, ProvenanceMismatch

pytestmark = pytest.mark.workflow

CODE = {"version": "3.0.0", "source_sha256": "a" * 64}


def prov(**changes) -> Provenance:
    base = dict(
        workflow="solar",
        parameters={"step_hours": 0.25, "linke": 1.9, "albedo": 0.2, "days": [1, 2]},
        inputs={"dem": "0" * 64},
        code=CODE,
        job_id="job-1",
    )
    base.update(changes)
    return Provenance(**base)


def test_new_and_empty_directories_are_fresh(tmp_path: Path) -> None:
    assert provenance.check_reuse(tmp_path / "missing", prov()) is False
    assert provenance.check_reuse(tmp_path, prov()) is False
    (tmp_path / WORK).mkdir()
    assert provenance.check_reuse(tmp_path, prov()) is False


def test_matching_sidecar_is_reused(tmp_path: Path) -> None:
    provenance.write(tmp_path, prov())
    (tmp_path / "global").mkdir()
    # job id and status are not part of the key
    assert provenance.check_reuse(tmp_path, prov(job_id="job-2", status="done")) is True


@pytest.mark.parametrize(
    "changes",
    [
        {
            "parameters": {
                "step_hours": 15.0,
                "linke": 1.9,
                "albedo": 0.2,
                "days": [1, 2],
            }
        },
        {
            "parameters": {
                "step_hours": 0.25,
                "linke": 3.0,
                "albedo": 0.2,
                "days": [1, 2],
            }
        },
        {"inputs": {"dem": "1" * 64}},
        {"code": {"version": "3.0.0", "source_sha256": "b" * 64}},
        {"workflow": "eemt"},
    ],
)
def test_mismatch_is_refused(tmp_path: Path, changes: dict) -> None:
    provenance.write(tmp_path, prov())
    with pytest.raises(ProvenanceMismatch) as exc:
        provenance.check_reuse(tmp_path, prov(**changes))
    assert "refusing" in str(exc.value)
    field = next(iter(changes))
    assert field in str(exc.value)


def test_results_without_sidecar_are_refused(tmp_path: Path) -> None:
    """F-C-007: old rasters must not sit beside a workflow that states new
    parameters; files of unknown origin are never extended."""
    (tmp_path / "global" / "daily").mkdir(parents=True)
    (tmp_path / "global" / "daily" / "total_sun_day_1.tif").write_bytes(b"old")
    with pytest.raises(ProvenanceMismatch, match=PROVENANCE):
        provenance.check_reuse(tmp_path, prov())


def test_web_job_log_alone_is_a_fresh_directory(tmp_path: Path) -> None:
    """The web app opens its job log in the output directory before the workflow
    container starts (web-interface/app.py JOB_LOG); that file alone must not make
    the directory count as results of unknown origin."""
    (tmp_path / JOB_LOG).write_text("job started\n")
    assert provenance.check_reuse(tmp_path, prov()) is False
    (tmp_path / WORK).mkdir()
    assert provenance.check_reuse(tmp_path, prov()) is False


def test_web_job_log_does_not_hide_foreign_results(tmp_path: Path) -> None:
    (tmp_path / JOB_LOG).write_text("job started\n")
    (tmp_path / "global").mkdir()
    with pytest.raises(ProvenanceMismatch, match=PROVENANCE):
        provenance.check_reuse(tmp_path, prov())


def test_only_a_file_named_like_the_job_log_is_ignored(tmp_path: Path) -> None:
    (tmp_path / JOB_LOG).mkdir()
    with pytest.raises(ProvenanceMismatch):
        provenance.check_reuse(tmp_path, prov())


def test_sidecar_round_trip(tmp_path: Path) -> None:
    path = provenance.write(tmp_path, prov(status="complete"))
    data = json.loads(path.read_text())
    assert data["schema"] == provenance.SCHEMA
    assert data["status"] == "complete"
    assert data["parameters"]["days"] == [1, 2]
    assert provenance.read(tmp_path) == data
    assert not list(tmp_path.glob(".*.tmp"))


def test_sha256_file(tmp_path: Path) -> None:
    f = tmp_path / "x"
    f.write_bytes(b"abc")
    assert (
        provenance.sha256_file(f)
        == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    )


def test_code_version_tracks_sources() -> None:
    v = provenance.code_version()
    assert v["version"]
    assert len(v["source_sha256"]) == 64
    assert provenance.code_version() == v  # deterministic


def test_code_version_tracks_the_image_toolchain(tmp_path: Path, monkeypatch) -> None:
    """GRASS, GDAL and CCTools come from the image's conda lock: a tree resumed in
    an image built from another lock (same eemt sources) is refused, so outputs of
    two GRASS builds are never mixed."""
    prefix = tmp_path / "opt" / "eemt" / "env"
    share = tmp_path / "opt" / "eemt" / "share" / "eemt"
    prefix.mkdir(parents=True)
    share.mkdir(parents=True)
    monkeypatch.setenv("EEMT_PREFIX", str(prefix))
    assert provenance.code_version()["toolchain_lock_sha256"] == "none"
    (share / "conda-lock.yml").write_text("grass 8.5.0\n")
    first = provenance.code_version()
    assert first["toolchain_lock_sha256"] == provenance.sha256_file(
        share / "conda-lock.yml"
    )
    (share / "conda-lock.yml").write_text("grass 8.5.1\n")
    second = provenance.code_version()
    assert second["source_sha256"] == first["source_sha256"]
    assert second["toolchain_lock_sha256"] != first["toolchain_lock_sha256"]
    out = tmp_path / "out"
    out.mkdir()
    provenance.write(out, prov(code=first))
    (out / "global").mkdir()
    with pytest.raises(ProvenanceMismatch, match="code"):
        provenance.check_reuse(out, prov(code=second))


def test_code_digest_covers_every_component() -> None:
    """F-C-546: one digest of the code mapping, passed to every task, changes with
    the version, the sources, the toolchain lock and any extra component."""
    base = {"version": "3.0.0", "source_sha256": "a" * 64, "toolchain_lock_sha256": "c"}
    d = provenance.code_digest(base)
    assert len(d) == 64 and int(d, 16) >= 0
    assert provenance.code_digest(dict(reversed(list(base.items())))) == d
    for key in base:
        assert provenance.code_digest(base | {key: "x"}) != d, key
    assert provenance.code_digest(base | {"rsun_sha256": "e"}) != d
