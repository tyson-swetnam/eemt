# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Test data for the eqreg tests: a minimal, valid registry tree."""

from __future__ import annotations

import json
import textwrap
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]

REGISTRY = textwrap.dedent("""\
    [meta]
    schema = 1
    [meta.strict]
    lean = false
    vectors = false
    rust = false
    python = false
    grass = false
    docs = false

    [[equation]]
    id = 'npp_eemt.lieth_temp'
    family = 'npp_eemt'
    tier = 1
    claim = 'empirical'
    name = 'Lieth NPP'
    latex = 'NPP_T = 3000/(1 + e^{1.315 - 0.119 T})'
    domain = 'T in [-60, 60] degC'
    decision = 'SDR-001'
    property = [
      { kind = 'B', statement = 'bound', status = 'proved', lean = 'EEMT.nppTemp_lt' },
      { kind = 'L', statement = 'limit at +inf is 3000' },
    ]
    [equation.source]
    key = 'Lieth1975'
    locator = 'p. 1'
    verification = 'secondary-read'
    [equation.lean]
    status = 'ported'
    kernel = 'EEMT.nppTemp'
    bridges = ["EEMT.nppTemp_real'", 'EEMT.nppTemp_real']
    theorems = ['EEMT.nppTemp_lt']
    unit_bridges = ['EEMT.nppTemp_units']
    [equation.lean.refvec]
    inputs = ['T_degC']
    outputs = ['npp_g_m2_yr']
    domain = { T_degC = [-60.0, 60.0] }
    tolerance = { rel = 1e-12, abs = 1e-09 }
    [equation.code]
    python = { status = 'pending' }
    rust = { status = 'n/a', reason = 'not-in-rsun' }
    [equation.docs]
    status = 'pending'
    [[equation.term]]
    symbol = 'T'
    role = 'input'
    unit = 'degC'
    dimension = 'Theta'

    [[equation]]
    id = 'time.wh_to_j'
    family = 'time'
    tier = 3
    claim = 'identity'
    name = 'Wh to J'
    latex = '1\\,Wh = 3600\\,J'
    domain = 'any real'
    [equation.source]
    key = 'SI'
    locator = 'BIPM'
    verification = 'recalled'
    [equation.code]
    python = { status = 'n/a', reason = 'not-implemented' }
    [equation.docs]
    status = 'n/a'
    [[equation.term]]
    symbol = 'x'
    role = 'input'
    unit = 'Wh'
    dimension = 'M L2 T-2'
    """)

DECISIONS = textwrap.dedent("""\
    [[decision]]
    id = 'SDR-001'
    title = 'Lieth form'
    equations = ['npp_eemt.lieth_temp']
    evidence = ['docs']
    options = [
      { key = 'A', formula = '1 +', citation = 'Lieth' },
      { key = 'B', formula = '1 -', citation = 'misprint' },
    ]
    recommended = 'A'
    rationale = 'A is bounded'
    output_change = 'docs-only'
    effect = []
    status = 'approved'
    approved_option = 'A'
    approved_by = 'human:owner'
    approved_on = '2026-11-15'
    approval_note = '"SDR-001: A"'

    [[decision]]
    id = 'SDR-002'
    title = 'Second'
    equations = ['time.wh_to_j']
    evidence = []
    options = [
      { key = 'A', formula = 'x', citation = '' },
      { key = 'B', formula = 'y', citation = '' },
    ]
    recommended = 'A'
    rationale = ''
    output_change = 'numeric'
    effect = []
    status = 'proposed'
    approved_option = ''
    approved_by = ''
    approved_on = ''
    """)

FINDINGS = textwrap.dedent("""\
    schema = 1

    [[finding]]
    id = "F-B-001"
    title = "A | pipe in the title"
    location = ["x:1"]
    severity = "low"
    status = "confirmed"
    evidence = "ran it"
    test = ""
    changes_scientific_output = true
    sdr = "SDR-002"
    fix_commit = ""
    reason = ""

    [[finding]]
    id = "F-A-001"
    title = "High one"
    location = ["y:2"]
    severity = "high"
    status = "fixed"
    evidence = "ran it"
    test = "t"
    changes_scientific_output = false
    sdr = ""
    fix_commit = "abc"
    reason = ""
    """)

AUDIT = {
    "schema": "eemt-lean-audit/1",
    "declarations": [
        {"name": "EEMT.nppTemp", "kind": "def", "status": "ok"},
        {"name": "EEMT.nppTemp_real'", "kind": "bridge", "status": "ok"},
        {"name": "EEMT.nppTemp_real", "kind": "bridge", "status": "ok"},
        {"name": "EEMT.nppTemp_lt", "kind": "theorem", "status": "ok"},
        {"name": "EEMT.nppTemp_units", "kind": "unit-bridge", "status": "ok"},
    ],
}

REFVEC_INDEX = {
    "schema": "eemt-refvec-index/1",
    "equations": [
        {
            "id": "npp_eemt.lieth_temp",
            "file": "npp_eemt.json",
            "lean_decl": "EEMT.nppTemp",
            "inputs": ["T_degC"],
            "tolerance": {"rel": 1e-12, "abs": 1e-09},
        }
    ],
}


def make_tree(root: Path) -> Path:
    """Write a root with valid registry, decisions, findings, audit, refvec."""
    (root / "equations" / "audit").mkdir(parents=True)
    (root / "equations" / "refvec").mkdir()
    (root / "validation").mkdir()
    (root / "equations" / "registry.toml").write_text(REGISTRY)
    (root / "equations" / "decisions.toml").write_text(DECISIONS)
    (root / "validation" / "findings.toml").write_text(FINDINGS)
    (root / "equations" / "audit" / "lean-audit.json").write_text(json.dumps(AUDIT))
    (root / "equations" / "refvec" / "index.json").write_text(json.dumps(REFVEC_INDEX))
    return root


def replace_in(path: Path, old: str, new: str) -> None:
    text = path.read_text()
    assert old in text, old
    path.write_text(text.replace(old, new, 1))
