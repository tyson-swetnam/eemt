#!/usr/bin/env python3

# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
#
# SPDX-License-Identifier: BSD-3-Clause

"""Status report of the Lean project, rendered only from generated files.

Every number comes from files the toolchain writes, never from this script:

* ``../equations/audit/lean-audit.json`` (``scripts/Audit.lean`` over the compiled
  environment): declarations by kind, ``sorryAx``, axioms, violations;
* ``../equations/generated/registry.json`` (``python3 -m tools.eqreg build-index``):
  rows, Lean status, property statuses, the rows that restate the former ``sorry``
  statements;
* ``../equations/audit/baseline-v4.16.0.json``: the measured audit of the previous
  project.

Outputs:

* ``--readme``: rewrite the generated section of ``README.md`` (between the ``BEGIN
  GENERATED`` and ``END GENERATED`` markers); ``--check`` fails instead of writing when
  the section is out of date (CI drift check).
* ``--pdf PATH``: the same report as a PDF (needs ``fpdf2``; run it in a container, for
  example ``python:3.14-slim`` with ``pip install fpdf2==2.8.9``). The PDF has a fixed
  creation date, so the same inputs give the same file.

Standard library only, except for ``--pdf``.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
EQ = HERE.parent / "equations"
AUDIT = EQ / "audit" / "lean-audit.json"
BASELINE = EQ / "audit" / "baseline-v4.16.0.json"
REGISTRY = EQ / "generated" / "registry.json"
README = HERE / "README.md"
BEGIN = "<!-- BEGIN GENERATED: generate_report.py --readme; do not edit by hand -->"
END = "<!-- END GENERATED -->"
COUNTED = ("theorem", "unit-bridge", "divergence")
STATUSES = ("proved", "restated", "planned", "unproved", "not-applicable")

WHAT_IT_MEANS = """\
**What is proved.** Each counted theorem is a machine-checked
statement about a formula over the real numbers: that it is well defined on its stated
domain, bounded, monotone, has the stated limits, is dimensionally consistent (unit
bridges), equals another written form, or differs from a legacy form (divergence
theorems, which pin each registered defect).

**What is not proved.** Lean can prove a formula is well defined on its stated domain,
bounded, monotone, dimensionally consistent, and equal to the form the code implements.
It cannot prove an empirical regression (Lieth NPP, Hamon PET, Whittaker–Niering NPP) is
true of nature. For those, "validated" means transcribed correctly from the cited
primary source, internally consistent, and implemented identically everywhere. Nothing
here shows that input data (Daymet, DEMs) are right, that a formula was transcribed
correctly from its source (the registry's `source.verification` says how each source was
read), or that floating-point code stays within any bound of the real formula.
Implementations are tested against reference vectors computed from the same Lean kernels
(`../tests/refvec`, `rsun-core/tests/refvec_tests.rs`); that is testing, not proof.

**What is not counted.** Bridges (a kernel at ℝ unfolded to a Mathlib expression) and
helpers (infrastructure lemmas) are listed by the audit but excluded from every count in
this section. Counts of the previous project and of this one measure different things:
the earlier 212 theorems included restatements by `rfl`, two statements of type `True`
and eight `sorry`. The audit now rejects `sorry` and `True` statements; `rfl`
restatements are bridges and are not counted."""


def load(path: Path) -> Any:
    return json.loads(path.read_text())


def family_of(module: str) -> str:
    parts = module.split(".")
    return parts[1] if len(parts) > 1 else parts[0]


def build(
    audit: dict[str, Any], reg: dict[str, Any], base: dict[str, Any]
) -> list[str]:
    decls = audit["declarations"]
    counts = audit["counts"]
    out: list[str] = []
    w = out.append
    w("## Status (generated)")
    w("")
    w(
        f"Read from `equations/audit/lean-audit.json` (Lean {audit['lean']}, roots "
        f"{', '.join(audit['roots'])}) and `equations/generated/registry.json`."
    )
    w("")
    w("| Declarations | Count |")
    w("|---|---|")
    for k in (
        "theorem",
        "unit-bridge",
        "divergence",
        "bridge",
        "helper",
        "def",
        "axiom",
    ):
        w(f"| {k} | {counts.get(k, 0)} |")
    counted = sum(counts.get(k, 0) for k in COUNTED)
    w(f"| **counted (theorem + unit-bridge + divergence)** | **{counted}** |")
    w("")
    viol = audit.get("violations", [])
    w(
        f"`sorryAx`: {audit['sorry_count']} declarations. Axioms allowed: "
        f"{', '.join(audit['allowed_axioms'])}. Policy violations: {len(viol)}. "
        f"Checks: "
        + ", ".join(f"{k} {v}" for k, v in sorted(audit.get("checks", {}).items()))
        + "."
    )
    w("")
    # per module family
    by_fam: dict[str, collections.Counter[str]] = collections.defaultdict(
        collections.Counter
    )
    for d in decls:
        if d["module"].startswith("EEMTVerify."):
            by_fam[family_of(d["module"])][d["kind"]] += 1
    w(
        "| Lean module family | theorem | unit-bridge | divergence | counted | bridge "
        "| helper |"
    )
    w("|---|---|---|---|---|---|---|")
    for fam in sorted(by_fam):
        c = by_fam[fam]
        n = sum(c[k] for k in COUNTED)
        w(
            f"| {fam} | {c['theorem']} | {c['unit-bridge']} | {c['divergence']} | {n} "
            f"| "
            f"{c['bridge']} | {c['helper']} |"
        )
    w("")
    # registry
    rows = reg["equations"]
    lean_status = collections.Counter(
        (r.get("lean") or {}).get("status", "planned") for r in rows
    )
    w(
        f"Registry: {len(rows)} equation rows; Lean status "
        + ", ".join(f"{k} {v}" for k, v in sorted(lean_status.items()))
        + "."
    )
    w("")
    w("| Registry family | rows | ported | " + " | ".join(STATUSES) + " |")
    w("|---|---|---|" + "---|" * len(STATUSES))
    fams: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in rows:
        fams[r["family"]].append(r)
    totals: collections.Counter[str] = collections.Counter()
    for fam in sorted(fams):
        rs = fams[fam]
        ported = sum((r.get("lean") or {}).get("status") == "ported" for r in rs)
        st = collections.Counter(
            p.get("status", "planned") for r in rs for p in r.get("property", [])
        )
        totals.update(st)
        w(
            f"| {fam} | {len(rs)} | {ported} | "
            + " | ".join(str(st[s]) for s in STATUSES)
            + " |"
        )
    w(
        f"| **all** | {len(rows)} | {lean_status['ported']} | "
        + " | ".join(f"**{totals[s]}**" for s in STATUSES)
        + " |"
    )
    w("")
    w(
        "Property statuses are the registry's own (`restated`: the proved statement is "
        "weaker "
        "or different, with the reason recorded; `planned`: not attempted yet; "
        "`unproved`: "
        "attempted and not closed). Merged-row records are not included here."
    )
    w("")
    # former sorry
    w("### The eight `sorry` statements of the v4.16.0 project")
    w("")
    w(
        "| v4.16.0 theorem | same short name in the audit | registry row | property "
        "status | "
        "Lean name(s) the property cites |"
    )
    w("|---|---|---|---|---|")
    for full in base["sorry_theorems"]:
        short = full.split(".")[-1]
        same = (
            ", ".join(
                f"`{d['name']}` ({d['kind']}, {d['status']})"
                for d in decls
                if d["name"].split(".")[-1] == short
            )
            or "none"
        )
        hits = []
        for r in rows:
            for p in r.get("property", []):
                if re.search(r"\b" + re.escape(short) + r"\b", json.dumps(p)):
                    names = [p.get("lean")] + list(p.get("lean_also", []))
                    hits.append(
                        (r["id"], p.get("status", "planned"), [n for n in names if n])
                    )
        if not hits:
            w(f"| `{full}` | {same} | (no registry property names it) | - | - |")
        for rid, st, names in hits:
            w(
                f"| `{full}` | {same} | {rid} | {st} | "
                + ", ".join(f"`{n}`" for n in names)
                + " |"
            )
    w("")
    # before / after
    bc = base["counts"]
    w("### Before and after")
    w("")
    w("| | v4.16.0 (baseline audit) | now |")
    w("|---|---|---|")
    w(f"| Lean | {base['lean']} | {audit['lean']} |")
    w(
        f"| theorems (baseline: with a source range) | {bc['theorems_with_range']} | "
        f"{counted} counted, {counts.get('bridge', 0)} bridges and "
        f"{counts.get('helper', 0)} helpers not counted |"
    )
    w(
        f"| depending on `sorryAx` | {bc['theorems_with_range_sorry']} | "
        f"{audit['sorry_count']} |"
    )
    w(
        f"| statement `True` | {bc['theorems_with_range_type_true']} | rejected by the "
        f"audit |"
    )
    w(
        "| build gate | none (project never built in CI) | `lake build --wfail` + "
        "audit |"
    )
    w("")
    w(WHAT_IT_MEANS)
    return out


def render() -> str:
    return "\n".join(build(load(AUDIT), load(REGISTRY), load(BASELINE))) + "\n"


def update_readme(check: bool) -> int:
    text = README.read_text()
    section = f"{BEGIN}\n{render()}{END}"
    if BEGIN in text and END in text:
        i = text.index(BEGIN)
        j = text.index(END) + len(END)
        new = text[:i] + section + text[j:]
    else:
        new = text.rstrip("\n") + "\n\n" + section + "\n"
    if new == text:
        print(f"OK: {README.name} status section is up to date")
        return 0
    if check:
        print(
            f"FAIL: {README.name} status section is out of date; run "
            "python3 lean4-verification/generate_report.py --readme",
            file=sys.stderr,
        )
        return 1
    README.write_text(new)
    print(f"wrote {README}")
    return 0


def write_pdf(path: Path) -> None:
    import datetime

    from fpdf import FPDF

    pdf = FPDF(format="A4")
    pdf.set_creation_date(datetime.datetime(2026, 1, 1, tzinfo=datetime.UTC))
    pdf.set_title("EEMT Lean project status")
    pdf.set_auto_page_break(True, margin=15)
    pdf.add_page()
    pdf.set_font("Helvetica", size=9)  # core font; text is transliterated to Latin-1

    def clean(s: str) -> str:
        table = {
            "ℝ": "R",
            "–": "-",
            "≤": "<=",
            "≥": ">=",
            "→": "->",
            "×": "x",
            "°": " deg",
        }
        for a, b in table.items():
            s = s.replace(a, b)
        return s.encode("latin-1", "replace").decode("latin-1")

    pdf.set_font("Helvetica", "B", 14)
    pdf.multi_cell(
        0, 8, "EEMT equations in Lean 4: status", new_x="LMARGIN", new_y="NEXT"
    )
    pdf.set_font("Helvetica", size=8)
    pdf.multi_cell(
        0,
        5,
        clean(
            "Generated by lean4-verification/generate_report.py from "
            "equations/audit/lean-audit.json, equations/generated/registry.json and "
            "equations/audit/baseline-v4.16.0.json. No number in this file is written "
            "by hand."
        ),
        new_x="LMARGIN",
        new_y="NEXT",
    )
    pdf.ln(2)
    for line in render().splitlines():
        if line.startswith("|---"):
            continue
        if line.startswith("## ") or line.startswith("### "):
            pdf.ln(2)
            pdf.set_font("Helvetica", "B", 11)
            pdf.multi_cell(
                0, 6, clean(line.lstrip("# ")), new_x="LMARGIN", new_y="NEXT"
            )
            pdf.set_font("Helvetica", size=8)
            continue
        txt = clean(line.replace("**", "").replace("`", ""))
        if line.startswith("|"):
            pdf.set_font("Courier", size=6.5)
            pdf.multi_cell(0, 3.6, txt, new_x="LMARGIN", new_y="NEXT")
            pdf.set_font("Helvetica", size=8)
        else:
            pdf.multi_cell(0, 4.2, txt, new_x="LMARGIN", new_y="NEXT")
    pdf.output(str(path))
    print(f"wrote {path}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--readme", action="store_true", help="update README.md's section")
    ap.add_argument("--check", action="store_true", help="with --readme: fail on drift")
    ap.add_argument("--pdf", type=Path, help="write the report as a PDF (needs fpdf2)")
    args = ap.parse_args(argv)
    if not (args.readme or args.pdf):
        sys.stdout.write(render())
        return 0
    rc = 0
    if args.readme:
        rc = update_readme(args.check)
    if args.pdf:
        write_pdf(args.pdf)
    return rc


if __name__ == "__main__":
    sys.exit(main())
