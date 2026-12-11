# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Paths, vocabularies and loaders shared by the eqreg commands."""

from __future__ import annotations

import json
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]

FAMILIES = frozenset(
    {
        "solar",
        "radiation",
        "horizon",
        "time",
        "terrain",
        "climate",
        "pet",
        "water",
        "npp_eemt",
        "biomass",
        "support",
    }
)
TIERS = frozenset({1, 2, 3})
CLAIMS = frozenset({"identity", "model", "empirical"})
# Owner decision 2026-11-15 (decision sheet Q10): the families' labels are the
# vocabulary.
VERIFICATION = frozenset({"primary-read", "secondary-read", "recalled", "unsourced"})
STRICT_KEYS = frozenset({"lean", "vectors", "rust", "python", "grass", "docs"})
CODE_TARGETS = frozenset({"python", "rust", "grass", "cuda", "wgsl"})
LINK_STATUS = frozenset({"linked", "pending", "divergent", "n/a"})
NA_REASONS = frozenset(
    {
        "not-implemented",
        "doc-only",
        "external-tool",
        "replaced-by-python-core",
        "not-in-rsun",
        "analysis-only",
        "unsourced",
        "dead-code",
    }
)
DOCS_STATUS = frozenset({"linked", "pending", "divergent", "n/a"})
LEAN_STATUS = frozenset({"planned", "ported"})
PROPERTY_STATUS = frozenset(
    {"planned", "proved", "unproved", "restated", "not-applicable"}
)
DECISION_STATUS = frozenset({"proposed", "approved", "rejected", "pending-measurement"})
OUTPUT_CHANGE = frozenset({"none", "docs-only", "numeric"})
DECISION_REQUIRED = (
    "title",
    "equations",
    "evidence",
    "options",
    "recommended",
    "rationale",
    "output_change",
    "effect",
    "status",
    "approved_option",
    "approved_by",
    "approved_on",
)
# Lean declaration kinds written by lean4-verification/scripts/Audit.lean.
AUDIT_KINDS = frozenset(
    {"def", "theorem", "bridge", "unit-bridge", "divergence", "helper"}
)


@dataclass(frozen=True)
class Paths:
    """Locations of the registry artefacts below a repository root."""

    root: Path

    @property
    def equations(self) -> Path:
        return self.root / "equations"

    @property
    def registry(self) -> Path:
        return self.equations / "registry.toml"

    @property
    def decisions(self) -> Path:
        return self.equations / "decisions.toml"

    @property
    def index(self) -> Path:
        return self.equations / "generated" / "registry.json"

    @property
    def refvec_index(self) -> Path:
        return self.equations / "refvec" / "index.json"

    @property
    def audit(self) -> Path:
        return self.equations / "audit" / "lean-audit.json"

    @property
    def findings(self) -> Path:
        return self.root / "validation" / "findings.toml"

    @property
    def findings_md(self) -> Path:
        return self.equations / "FINDINGS.md"


def load_toml(path: Path) -> dict[str, Any]:
    with path.open("rb") as fh:
        return tomllib.load(fh)


def load_json(path: Path) -> Any:
    with path.open(encoding="utf-8") as fh:
        return json.load(fh)


def dump_json(data: Any) -> str:
    """Deterministic JSON: sorted keys, one-space indent, UTF-8, final newline."""
    return (
        json.dumps(data, sort_keys=True, indent=1, ensure_ascii=False, allow_nan=False)
        + "\n"
    )
