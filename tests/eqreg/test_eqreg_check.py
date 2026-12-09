# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Tests of ``eqreg check``."""

from __future__ import annotations

import json
import shutil
import subprocess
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
    """Give the non-ported fixture row 'time.wh_to_j' a proved property citing
    ``lean``."""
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


MERGED = (
    "[[equation.merged_row]]\n"
    "id = 'support.twin'\n"
    "lean_planned = {{ property = [\n"
    "  {{ kind = 'B', statement = 'twin bound'{extra} }},\n"
    "] }}\n"
    "property = [{{ kind = 'L', statement = 'twin limit' }}]\n\n"
    "[[equation]]\nid = 'time.wh_to_j'"
)


def _add_merged(tree: Path, extra: str) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "[[equation]]\nid = 'time.wh_to_j'",
        MERGED.format(extra=extra),
    )


def test_merged_row_properties_are_counted(tree: Path) -> None:
    _add_merged(tree, ", status = 'proved', lean = 'EEMT.nppTemp_lt'")
    assert errors(tree) == []
    own, merged = check.property_counts(model.load_toml(model.Paths(tree).registry))
    assert own == {"proved": 1, "planned": 1}
    assert merged == {"proved": 1, "planned": 1}


def test_merged_row_proved_needs_lean_name(tree: Path) -> None:
    _add_merged(tree, ", status = 'proved'")
    assert any(
        "merged support.twin property 'B': proved needs the Lean" in e
        for e in errors(tree)
    )


def test_merged_row_lean_name_is_audited(tree: Path) -> None:
    _add_merged(tree, ", status = 'proved', lean = 'EEMT.gone'")
    assert any("EEMT.gone not in" in e for e in errors(tree))


LEGACY_ENTRY = (
    "legacy_refvec = [{ kernel = 'EEMT.Legacy.nppOld', inputs = ['T_degC'], "
    "outputs = ['npp'], domain = { T_degC = [-60.0, 60.0] }, "
    "tolerance = { rel = 0.0, abs = 0.0 }, source = 'eemt/eemt/reemt.sh:199' }]\n"
)


def _legacy_eq(t_bits: str = "0x4024000000000000", **over: object) -> dict:
    eq = {
        "id": "npp_eemt.lieth_temp",
        "lean_decl": "EEMT.Legacy.nppOld",
        "inputs": ["T_degC"],
        "outputs": ["npp"],
        "domain": {"T_degC": [-60.0, 60.0]},
        "tolerance": {"rel": 0.0, "abs": 0.0},
        "exact": True,
        "cases": [
            {
                "name": "ten",
                "class": "regression",
                "in": {"T_degC": {"bits": t_bits, "repr": ""}},
                "out": {"npp": {"bits": "0x4000000000000000", "repr": ""}},
            }
        ],
    }
    eq.update(over)
    return eq


def _add_legacy(tree: Path, *eqs: dict, audited: bool = True) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "unit_bridges = ['EEMT.nppTemp_units']\n",
        "unit_bridges = ['EEMT.nppTemp_units']\n" + LEGACY_ENTRY,
    )
    if audited:
        audit = tree / "equations" / "audit" / "lean-audit.json"
        data = json.loads(audit.read_text())
        data["declarations"].append(
            {"name": "EEMT.Legacy.nppOld", "kind": "def", "status": "ok"}
        )
        audit.write_text(json.dumps(data))
    out = tree / "equations" / "refvec" / "npp_eemt_legacy.json"
    out.write_text(json.dumps({"schema": "eemt-refvec/1", "equations": list(eqs)}))


def test_legacy_refvec_valid(tree: Path) -> None:
    _add_legacy(tree, _legacy_eq())
    assert errors(tree) == []


@pytest.mark.parametrize(
    ("eqs", "audited", "message"),
    [
        ([_legacy_eq("0x4059000000000000")], True, "outside the domain [-60.0, 60.0]"),
        ([_legacy_eq()], False, "not an audited def"),
        ([_legacy_eq(tolerance={"rel": 1e-9, "abs": 0.0})], True, "tolerance differ"),
        ([_legacy_eq(inputs=["T"])], True, "inputs differ"),
        ([], True, "has no equation in refvec/*_legacy.json"),
        (
            [_legacy_eq(), _legacy_eq(lean_decl="EEMT.Legacy.other")],
            True,
            "has no lean.legacy_refvec entry",
        ),
    ],
)
def test_legacy_refvec_problems(
    tree: Path, eqs: list[dict], audited: bool, message: str
) -> None:
    _add_legacy(tree, *eqs, audited=audited)
    assert any(message in e for e in errors(tree)), errors(tree)


def test_legacy_refvec_non_finite_output(tree: Path) -> None:
    eq = _legacy_eq()
    eq["cases"][0]["out"]["npp"]["bits"] = "0x7ff8000000000000"
    _add_legacy(tree, eq)
    assert any("is not finite" in e for e in errors(tree))


def _git_tree(tree: Path, cited: str) -> None:
    """Make ``tree`` a git repository whose first commit holds a 3-line file, record
    that commit as ``meta.legacy_base`` and cite ``cited`` on the ported row."""

    def run(*args: str) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(
            ["git", "-C", str(tree), *args], check=True, capture_output=True
        )

    (tree / "src.py").write_text("a\nb\nc\n")
    run("init", "-q")
    run("add", "src.py")
    run("-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", "x")
    rev = run("rev-parse", "--short", "HEAD").stdout.decode().strip()
    reg = tree / "equations" / "registry.toml"
    replace_in(reg, "schema = 1\n", f"schema = 1\nlegacy_base = '{rev}'\n")
    replace_in(
        reg, "decision = 'SDR-001'\n", f"decision = 'SDR-001'\nlegacy = ['{cited}']\n"
    )


@pytest.mark.skipif(shutil.which("git") is None, reason="git not installed")
@pytest.mark.parametrize(
    ("cited", "message"),
    [
        ("src.py:3", None),
        ("src.py:2-4 (range)", "line 4 is past the end of src.py (3 lines)"),
        ("gone.py:1", "gone.py is not a file"),
        ("free text, no location", None),
    ],
)
def test_legacy_citations_resolved_at_base(
    tree: Path, cited: str, message: str | None
) -> None:
    _git_tree(tree, cited)
    errs = errors(tree)
    if message is None:
        assert errs == []
    else:
        assert any(message in e for e in errs), errs


def test_legacy_citations_skipped_without_base_commit(tree: Path) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "schema = 1\n",
        "schema = 1\nlegacy_base = 'deadbeef'\n",
    )
    rep = check.run(model.Paths(tree))
    assert rep.errors == []
    assert any("legacy citations" in w for w in rep.warnings)


def test_cli_reports_failure(tree: Path, capsys: pytest.CaptureFixture[str]) -> None:
    replace_in(
        tree / "equations" / "registry.toml",
        "decision = 'SDR-001'",
        "decision = 'SDR-099'",
    )
    assert cli.main(["--root", str(tree), "check"]) == 1
    assert "SDR-099" in capsys.readouterr().err
