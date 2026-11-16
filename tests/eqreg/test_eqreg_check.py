# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Tests of ``eqreg check``."""

from __future__ import annotations

import json
from pathlib import Path

import pytest
from eqreg_data import REPO, replace_in

from tools.eqreg import check, cli, model


def errors(root: Path) -> list[str]:
    return check.run(model.Paths(root)).errors


def test_repository_registry_passes() -> None:
    assert errors(REPO) == []


def test_fixture_tree_passes(tree: Path) -> None:
    assert errors(tree) == []
    assert cli.main(["--root", str(tree), "check"]) == 0


def test_duplicate_row_id(tree: Path) -> None:
    reg = tree / "equations" / "registry.toml"
    replace_in(reg, "id = 'time.wh_to_j'", "id = 'npp_eemt.lieth_temp'")
    assert any("duplicate id" in e for e in errors(tree))


def test_decision_equation_must_exist(tree: Path) -> None:
    replace_in(
        tree / "equations" / "decisions.toml",
        "equations = ['time.wh_to_j']",
        "equations = ['time.nope']",
    )
    assert any("time.nope not in registry" in e for e in errors(tree))


def test_row_decision_must_exist(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "decision = 'SDR-001'",
        "decision = 'SDR-099'",
    )
    assert any("decision SDR-099 not in decisions.toml" in e for e in errors(tree))


@pytest.mark.parametrize(
    ("old", "new", "message"),
    [
        ("approval_note = '\"SDR-001: A\"'\n", "", "approved needs approval_note"),
        (
            "approved_by = 'human:owner'",
            "approved_by = 'agent:x'",
            "approved_by must name a human",
        ),
        (
            "approved_on = '2026-11-15'",
            "approved_on = '15 Nov'",
            "approved_on must be YYYY-MM-DD",
        ),
        ("approved_option = 'A'", "approved_option = 'Z'", "approved_option 'Z'"),
    ],
)
def test_approved_decision_fields(tree: Path, old: str, new: str, message: str) -> None:
    replace_in(tree / "equations" / "decisions.toml", old, new)
    assert any(message in e for e in errors(tree)), errors(tree)


def test_proposed_decision_cannot_carry_approval(tree: Path) -> None:
    dec = tree / "equations" / "decisions.toml"
    text = dec.read_text().replace("approved_by = ''", "approved_by = 'human:someone'")
    dec.write_text(text)
    assert any("approved_* must be empty" in e for e in errors(tree))


def test_decision_numbers_contiguous(tree: Path) -> None:
    replace_in(
        tree / "equations" / "decisions.toml", "id = 'SDR-002'", "id = 'SDR-004'"
    )
    assert any("not contiguous" in e for e in errors(tree))


def test_family_prefix(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml", "family = 'time'", "family = 'solar'"
    )
    assert any("id must be '<family>.<name>'" in e for e in errors(tree))


def test_verification_vocabulary(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "verification = 'recalled'",
        "verification = 'secondary'",
    )
    assert any("verification" in e for e in errors(tree))


def test_ported_row_needs_two_bridges(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "bridges = [\"EEMT.nppTemp_real'\", 'EEMT.nppTemp_real']",
        "bridges = ['EEMT.nppTemp_real']",
    )
    assert any("two bridges" in e for e in errors(tree))


def test_proved_property_needs_lean_name(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml", ", lean = 'EEMT.nppTemp_lt' }", " }"
    )
    assert any("proved needs the Lean declaration" in e for e in errors(tree))


def test_restated_property_needs_reason(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "status = 'proved', lean = 'EEMT.nppTemp_lt'",
        "status = 'restated', lean = 'EEMT.nppTemp_lt'",
    )
    assert any("needs a reason" in e for e in errors(tree))


def test_audit_kind_mismatch(tree: Path) -> None:
    audit = tree / "equations" / "audit" / "lean-audit.json"
    data = json.loads(audit.read_text())
    data["declarations"][1]["kind"] = "theorem"
    audit.write_text(json.dumps(data))
    assert any("audit kind theorem" in e for e in errors(tree))


def test_audit_missing_name(tree: Path) -> None:
    audit = tree / "equations" / "audit" / "lean-audit.json"
    data = json.loads(audit.read_text())
    data["declarations"] = [
        d for d in data["declarations"] if d["name"] != "EEMT.nppTemp_units"
    ]
    audit.write_text(json.dumps(data))
    assert any("EEMT.nppTemp_units not in" in e for e in errors(tree))


def test_lean_also_names_are_audited(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "lean = 'EEMT.nppTemp_lt' }",
        "lean = 'EEMT.nppTemp_lt', lean_also = ['EEMT.nppTemp_gone'] }",
    )
    assert any("EEMT.nppTemp_gone not in" in e for e in errors(tree))


def _prove_on_unported_row(tree: Path, lean: str) -> None:
    """Give the non-ported fixture row 'time.wh_to_j' a proved property citing ``lean``."""
    replace_in(
        tree / "equations" / "registry.toml",
        "domain = 'any real'\n",
        "domain = 'any real'\nproperty = [\n  { kind = 'X', statement = 's',"
        f" status = 'proved', lean = '{lean}' }},\n]\n",
    )


def test_unported_row_property_names_pass_when_audited(tree: Path) -> None:
    _prove_on_unported_row(tree, "EEMT.nppTemp_lt")
    assert errors(tree) == []


def test_unported_row_property_names_are_audited(tree: Path) -> None:
    _prove_on_unported_row(tree, "EEMT.renamed_away")
    assert any(
        e.startswith("time.wh_to_j:") and "EEMT.renamed_away not in" in e
        for e in errors(tree)
    )


def test_unported_row_property_kind_is_checked(tree: Path) -> None:
    _prove_on_unported_row(tree, "EEMT.nppTemp")
    assert any("EEMT.nppTemp has audit kind def" in e for e in errors(tree))


def test_refvec_tolerance_must_match_registry(tree: Path) -> None:
    idx = tree / "equations" / "refvec" / "index.json"
    data = json.loads(idx.read_text())
    data["equations"][0]["tolerance"]["rel"] = 1e-6
    idx.write_text(json.dumps(data))
    assert any("tolerance differs" in e for e in errors(tree))


def test_pending_forbidden_when_strict(tree: Path) -> None:
    replace_in(tree / "equations" / "registry.toml", "python = false", "python = true")
    assert any("pending while meta.strict.python" in e for e in errors(tree))


def test_cli_reports_failure(tree: Path, capsys: pytest.CaptureFixture[str]) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "decision = 'SDR-001'",
        "decision = 'SDR-099'",
    )
    assert cli.main(["--root", str(tree), "check"]) == 1
    assert "SDR-099" in capsys.readouterr().err
