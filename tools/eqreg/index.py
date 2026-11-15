# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eqreg build-index``: equations/generated/registry.json from the two TOML files.

The output is deterministic (rows sorted by id, decisions by id, sorted keys, no
timestamps), so regenerating it on an unchanged registry gives identical bytes.
Consumers that cannot read TOML
(the Lean ``refvec`` executable, Rust and pytest harnesses) read this file.
"""

from __future__ import annotations

from typing import Any

from tools.eqreg import model

SCHEMA = "eemt-registry-index/1"


def _decision_key(did: str) -> tuple[int, str]:
    num, suffix = did[4:7], did[7:]
    return int(num), suffix


def build(paths: model.Paths) -> dict[str, Any]:
    reg = model.load_toml(paths.registry)
    dec = model.load_toml(paths.decisions)
    rows = sorted(reg.get("equation", []), key=lambda r: r["id"])
    decisions = sorted(
        (
            {
                k: d.get(k)
                for k in (
                    "id",
                    "title",
                    "equations",
                    "status",
                    "recommended",
                    "approved_option",
                    "approved_by",
                    "approved_on",
                    "output_change",
                )
            }
            for d in dec.get("decision", [])
        ),
        key=lambda d: _decision_key(d["id"]),
    )
    return {
        "schema": SCHEMA,
        "source": ["equations/registry.toml", "equations/decisions.toml"],
        "meta": reg.get("meta", {}),
        "equations": rows,
        "decisions": decisions,
    }


def render(paths: model.Paths) -> str:
    return model.dump_json(build(paths))
