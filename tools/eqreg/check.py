# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eqreg check``: schema and cross-reference checks of the registry and decisions.

Also checks, when the generated files exist, that every Lean name a ported row
cites, and every Lean name of a proved or restated property on any row, is in
the Lean audit with the right kind, and that the reference-vector index agrees
with the registry.
"""

from __future__ import annotations

import math
import re
import struct
import subprocess
from collections import Counter
from dataclasses import dataclass, field
from typing import Any

from tools.eqreg import model

DEC_ID = re.compile(r"^SDR-(\d{3})([a-z]?)$")
# 'path:12', 'path:12-14', 'path:12,30-31' at the start of a legacy citation.
LEGACY_LOC = re.compile(
    r"^([A-Za-z0-9_][A-Za-z0-9_./-]*):(\d+(?:-\d+)?(?:,\d+(?:-\d+)?)*)"
)
ROW_ID = re.compile(r"^([a-z0-9_]+)\.([a-z0-9_]+)$")
ISO_DATE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


@dataclass
class Report:
    """Collected problems; errors fail the check, warnings are printed only."""

    errors: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)

    def require(self, cond: bool, msg: str) -> None:
        if not cond:
            self.errors.append(msg)

    def warn(self, cond: bool, msg: str) -> None:
        if not cond:
            self.warnings.append(msg)


def _is_text(v: Any) -> bool:
    return isinstance(v, str) and v.strip() != ""


def check_registry(
    reg: dict[str, Any], dec_ids: set[str], rep: Report
) -> dict[str, dict[str, Any]]:
    meta = reg.get("meta", {})
    rep.require(meta.get("schema") == 1, "registry: meta.schema must be 1")
    strict = meta.get("strict")
    rep.require(
        isinstance(strict, dict)
        and set(strict) == model.STRICT_KEYS
        and all(isinstance(v, bool) for v in strict.values()),
        "registry: meta.strict must map exactly "
        f"{sorted(model.STRICT_KEYS)} to booleans",
    )
    strict = strict if isinstance(strict, dict) else {}

    rows: dict[str, dict[str, Any]] = {}
    for n, row in enumerate(reg.get("equation", [])):
        rid = row.get("id")
        where = f"registry: row {rid or n}"
        if not isinstance(rid, str):
            rep.errors.append(f"{where}: id missing")
            continue
        rep.require(rid not in rows, f"{where}: duplicate id")
        rows[rid] = row
        m = ROW_ID.match(rid)
        fam = row.get("family")
        rep.require(fam in model.FAMILIES, f"{where}: family {fam!r} not allowed")
        rep.require(
            bool(m) and m.group(1) == fam, f"{where}: id must be '<family>.<name>'"
        )
        rep.require(
            row.get("tier") in model.TIERS, f"{where}: tier {row.get('tier')!r}"
        )
        rep.require(
            row.get("claim") in model.CLAIMS, f"{where}: claim {row.get('claim')!r}"
        )
        for key in ("name", "latex", "domain"):
            rep.require(_is_text(row.get(key)), f"{where}: {key} missing or empty")
        src = row.get("source")
        rep.require(
            isinstance(src, dict)
            and _is_text(src.get("key"))
            and isinstance(src.get("locator"), str)
            and src.get("verification") in model.VERIFICATION,
            f"{where}: source needs key, locator and verification in "
            f"{sorted(model.VERIFICATION)}",
        )
        dec = row.get("decision")
        if dec is not None:
            rep.require(
                dec in dec_ids, f"{where}: decision {dec} not in decisions.toml"
            )
        for rel in row.get("related_decisions", []):
            rep.require(
                rel in dec_ids, f"{where}: related decision {rel} not in decisions.toml"
            )
        terms = row.get("term", [])
        rep.require(
            isinstance(terms, list) and len(terms) > 0, f"{where}: no [[equation.term]]"
        )
        for t in terms:
            rep.require(
                all(
                    _is_text(t.get(k)) for k in ("symbol", "role", "unit", "dimension")
                ),
                f"{where}: term {t.get('symbol')!r} needs symbol, role, unit,"
                " dimension",
            )
        _check_code(row, where, strict, rep)
        dstatus = docs_status(row)
        rep.require(
            dstatus in model.DOCS_STATUS,
            f"{where}: docs.status (or docs_link.status) must be one of "
            f"{sorted(model.DOCS_STATUS)}",
        )
        if dstatus == "pending":
            rep.require(
                not strict.get("docs"),
                f"{where}: docs pending while meta.strict.docs is true",
            )
        _check_properties(row, where, rep)
        _check_lean(row, where, strict, rep)

    for mrec in reg.get("merge", []):
        rep.require(
            mrec.get("canonical") in rows,
            f"registry: merge canonical {mrec.get('canonical')} missing",
        )
        rep.require(
            mrec.get("merged") not in rows,
            f"registry: merged id {mrec.get('merged')} still a row",
        )
    return rows


def docs_status(row: dict[str, Any]) -> str | None:
    """Docs link status: ``docs.status``, or ``docs_link.status`` where ``docs``
    lists locations."""
    for key in ("docs", "docs_link"):
        v = row.get(key)
        if isinstance(v, dict) and "status" in v:
            return v["status"]
    return None


def _check_code(
    row: dict[str, Any], where: str, strict: dict[str, bool], rep: Report
) -> None:
    code = row.get("code")
    if not isinstance(code, dict):
        rep.errors.append(f"{where}: [equation.code] missing")
        return
    for target, link in code.items():
        w = f"{where}: code.{target}"
        rep.require(target in model.CODE_TARGETS, f"{w}: unknown target")
        if not isinstance(link, dict):
            rep.errors.append(f"{w}: must be a table")
            continue
        status = link.get("status")
        rep.require(status in model.LINK_STATUS, f"{w}: status {status!r}")
        if status == "n/a":
            reason = link.get("reason")
            rep.require(_is_text(reason), f"{w}: n/a needs a reason")
            rep.warn(
                reason in model.NA_REASONS, f"{w}: free-text n/a reason {reason!r}"
            )
        if status == "divergent":
            rep.require(
                "decision" in row or bool(row.get("related_decisions")),
                f"{w}: divergent needs a decision on the row",
            )
        if status == "pending" and target in strict:
            rep.require(
                not strict[target], f"{w}: pending while meta.strict.{target} is true"
            )


def merged_properties(row: dict[str, Any]) -> list[tuple[str, dict[str, Any]]]:
    """(merged id, property) for every planned property kept in the row's merged-row
    records. The families wrote them in three places: ``property``,
    ``lean_planned.property`` and ``lean.planned`` (a list of property tables)."""
    out: list[tuple[str, dict[str, Any]]] = []
    for mrec in row.get("merged_row", []):
        mid = str(mrec.get("id", "?"))
        lists = [mrec.get("property", [])]
        lp = mrec.get("lean_planned")
        if isinstance(lp, dict):
            lists.append(lp.get("property", []))
        ln = mrec.get("lean")
        if isinstance(ln, dict) and isinstance(ln.get("planned"), list):
            lists.append(ln["planned"])
        for lst in lists:
            out += [(mid, p) for p in lst if isinstance(p, dict)]
    return out


def all_properties(row: dict[str, Any]) -> list[tuple[str, dict[str, Any]]]:
    """(label, property) for the row's own properties and its merged-row records'."""
    own = [("", p) for p in row.get("property", []) if isinstance(p, dict)]
    return own + [(f"merged {mid}", p) for mid, p in merged_properties(row)]


def _check_properties(row: dict[str, Any], where: str, rep: Report) -> None:
    for label, p in all_properties(row):
        status = p.get("status", "planned")
        w = f"{where}: {label + ' ' if label else ''}property {p.get('kind')!r}"
        rep.require(
            _is_text(p.get("kind")) and _is_text(p.get("statement")),
            f"{w}: needs kind and statement",
        )
        rep.require(status in model.PROPERTY_STATUS, f"{w}: status {status!r}")
        if status == "proved":
            rep.require(
                _is_text(p.get("lean")),
                f"{w}: proved needs the Lean declaration name in 'lean'",
            )
        if status in ("restated", "not-applicable", "unproved"):
            rep.require(
                _is_text(p.get("reason")), f"{w}: status {status} needs a reason"
            )
        if status == "restated":
            rep.require(
                _is_text(p.get("lean")),
                f"{w}: restated needs the Lean name of the restated statement",
            )


def property_counts(reg: dict[str, Any]) -> tuple[Counter[str], Counter[str]]:
    """Property statuses of the rows' own properties and of their merged-row records."""
    own: Counter[str] = Counter()
    merged: Counter[str] = Counter()
    for row in reg.get("equation", []):
        for label, p in all_properties(row):
            (merged if label else own)[p.get("status", "planned")] += 1
    return own, merged


PROPERTY_KINDS = frozenset({"theorem", "divergence", "unit-bridge"})


def _property_lean_names(row: dict[str, Any]) -> list[tuple[str, frozenset[str]]]:
    """(name, acceptable audit kinds) for the Lean names of proved or restated
    properties (the row's own and its merged-row records').

    These are checked on every row, ported or not: a row without a Lean kernel can still
    claim proved theorems (for example a specification lemma about an image filter).
    """
    names: list[tuple[str, frozenset[str]]] = []
    for _, p in all_properties(row):
        if p.get("status") not in ("proved", "restated"):
            continue
        if _is_text(p.get("lean")):
            names.append((p["lean"], PROPERTY_KINDS))
        names += [(x, PROPERTY_KINDS) for x in p.get("lean_also", [])]
    return names


def _lean_names(row: dict[str, Any]) -> list[tuple[str, frozenset[str]]]:
    """(name, acceptable audit kinds) for every Lean name a ported row cites."""
    lean = row["lean"]
    names: list[tuple[str, frozenset[str]]] = [(lean["kernel"], frozenset({"def"}))]
    names += [(b, frozenset({"bridge"})) for b in lean.get("bridges", [])]
    names += [
        (t, frozenset({"theorem", "divergence"})) for t in lean.get("theorems", [])
    ]
    names += [(u, frozenset({"unit-bridge"})) for u in lean.get("unit_bridges", [])]
    return names + _property_lean_names(row)


def _check_lean(
    row: dict[str, Any], where: str, strict: dict[str, bool], rep: Report
) -> None:
    lean = row.get("lean")
    if not isinstance(lean, dict):
        return
    status = lean.get("status", "planned")
    rep.require(status in model.LEAN_STATUS, f"{where}: lean.status {status!r}")
    if status != "ported":
        rep.require(
            not strict.get("lean") or row.get("tier") != 1,
            f"{where}: tier-1 row not ported (strict lean)",
        )
        return
    rep.require(_is_text(lean.get("kernel")), f"{where}: ported row needs lean.kernel")
    bridges = lean.get("bridges", [])
    rep.require(
        isinstance(bridges, list) and len(bridges) >= 2,
        f"{where}: ported row needs two bridges (literal-preserving and"
        " Mathlib-numeral)",
    )
    for key in ("theorems", "unit_bridges"):
        rep.require(
            isinstance(lean.get(key, []), list), f"{where}: lean.{key} must be a list"
        )
    rv = lean.get("refvec")
    if rv is not None:
        tol = rv.get("tolerance", {})
        rep.require(
            isinstance(tol, dict)
            and set(tol) == {"rel", "abs"}
            and all(isinstance(v, (int, float)) and v >= 0 for v in tol.values()),
            f"{where}: lean.refvec.tolerance needs non-negative rel and abs",
        )
        inputs = rv.get("inputs", [])
        rep.require(
            isinstance(inputs, list)
            and len(inputs) > 0
            and all(_is_text(i) for i in inputs),
            f"{where}: lean.refvec.inputs must list the input names",
        )
        rep.require(
            isinstance(rv.get("outputs"), list) and len(rv.get("outputs", [])) > 0,
            f"{where}: lean.refvec.outputs must list the output names",
        )
        dom = rv.get("domain", {})
        rep.require(
            isinstance(dom, dict) and set(dom) == set(inputs),
            f"{where}: lean.refvec.domain must give [lo, hi] for every input",
        )
        for k, iv in dom.items() if isinstance(dom, dict) else []:
            rep.require(
                isinstance(iv, list)
                and len(iv) == 2
                and all(isinstance(x, (int, float)) for x in iv)
                and iv[0] <= iv[1],
                f"{where}: lean.refvec.domain.{k} must be [lo, hi]",
            )


def check_decisions(dec: dict[str, Any], row_ids: set[str], rep: Report) -> set[str]:
    decs = dec.get("decision", [])
    ids = [d.get("id") for d in decs]
    dupes = sorted({i for i in ids if ids.count(i) > 1})
    rep.require(not dupes, f"decisions: duplicate ids {dupes}")
    bad = [i for i in ids if not (isinstance(i, str) and DEC_ID.match(i))]
    rep.require(not bad, f"decisions: malformed ids {bad}")
    dec_ids = {i for i in ids if isinstance(i, str)}
    numbers = sorted({int(m.group(1)) for i in dec_ids if (m := DEC_ID.match(i))})
    if numbers:
        rep.require(
            numbers == list(range(1, numbers[-1] + 1)),
            f"decisions: numbers are not contiguous from 001: {numbers}",
        )
    for d in decs:
        did = d.get("id", "?")
        w = f"decisions: {did}"
        for key in model.DECISION_REQUIRED:
            rep.require(key in d, f"{w}: missing field {key}")
        rep.require(_is_text(d.get("title")), f"{w}: empty title")
        rep.require(
            d.get("output_change") in model.OUTPUT_CHANGE,
            f"{w}: output_change {d.get('output_change')!r}",
        )
        status = d.get("status")
        rep.require(status in model.DECISION_STATUS, f"{w}: status {status!r}")
        keys = [o.get("key") for o in d.get("options", [])]
        rep.require(
            len(keys) >= 2 and len(keys) == len(set(keys)),
            f"{w}: needs >= 2 distinct option keys: {keys}",
        )
        rep.require(
            d.get("recommended") in keys,
            f"{w}: recommended {d.get('recommended')!r} not an option",
        )
        for o in d.get("options", []):
            rep.require(
                _is_text(o.get("formula")) and "citation" in o,
                f"{w}: option {o.get('key')} needs formula and citation",
            )
        if status == "approved":
            rep.require(
                d.get("approved_option") in keys,
                f"{w}: approved_option {d.get('approved_option')!r}",
            )
            rep.require(
                str(d.get("approved_by", "")).startswith("human:"),
                f"{w}: approved_by must name a human",
            )
            rep.require(
                bool(ISO_DATE.match(str(d.get("approved_on", "")))),
                f"{w}: approved_on must be YYYY-MM-DD",
            )
            rep.require(
                _is_text(d.get("approval_note")), f"{w}: approved needs approval_note"
            )
        else:
            rep.require(
                all(
                    d.get(k, "") == ""
                    for k in ("approved_option", "approved_by", "approved_on")
                ),
                f"{w}: approved_* must be empty unless status = approved",
            )
        eqs = d.get("equations", [])
        rep.require(
            isinstance(eqs, list) and len(eqs) > 0,
            f"{w}: equations must be a non-empty list",
        )
        for e in eqs:
            rep.require(e in row_ids, f"{w}: equation {e} not in registry")
        for part in d.get("part", []):
            for e in part.get("equations", []):
                rep.require(
                    e in row_ids,
                    f"{w} part {part.get('part')}: equation {e} not in registry",
                )
        for ref in list(d.get("sub_decisions", [])) + (
            [d["parent"]] if "parent" in d else []
        ):
            rep.require(ref in dec_ids, f"{w}: refers to unknown decision {ref}")
        for ref in d.get("related", []):
            if isinstance(ref, str) and DEC_ID.match(ref):
                rep.require(ref in dec_ids, f"{w}: related decision {ref} unknown")
            else:
                rep.warnings.append(
                    f"{w}: free-text 'related' entry kept as text: {str(ref)[:60]!r}"
                )
    for m in dec.get("id_map", []):
        rep.require(
            m.get("new_id") in dec_ids,
            f"decisions: id_map {m.get('old_id')} -> {m.get('new_id')} unknown",
        )
    return dec_ids


def check_generated(
    paths: model.Paths, rows: dict[str, dict[str, Any]], rep: Report
) -> None:
    ported = {
        rid: r for rid, r in rows.items() if r.get("lean", {}).get("status") == "ported"
    }
    kinds: dict[str, dict[str, Any]] | None = None
    if paths.audit.exists():
        audit = model.load_json(paths.audit)
        kinds = {d["name"]: d for d in audit.get("declarations", [])}
        for rid, row in rows.items():
            cited = _lean_names(row) if rid in ported else _property_lean_names(row)
            for name, ok in cited:
                d = kinds.get(name)
                rep.require(
                    d is not None, f"{rid}: Lean name {name} not in {paths.audit.name}"
                )
                if d is not None:
                    rep.require(
                        d.get("kind") in ok,
                        f"{rid}: {name} has audit kind {d.get('kind')}, "
                        f"want {sorted(ok)}",
                    )
                    rep.require(
                        d.get("status") == "ok",
                        f"{rid}: {name} audit status {d.get('status')}",
                    )
    elif ported or any(_property_lean_names(r) for r in rows.values()):
        rep.warnings.append(
            f"{paths.audit} missing: Lean names of ported rows and proved properties"
            " not checked"
        )
    if paths.refvec_index.exists():
        idx = model.load_json(paths.refvec_index)
        seen: set[str] = set()
        for e in idx.get("equations", []):
            rid = e.get("id")
            seen.add(rid)
            row = ported.get(rid)
            rep.require(
                row is not None and "refvec" in row["lean"],
                f"refvec index: {rid} is not a ported row with refvec",
            )
            if row is not None and "refvec" in row["lean"]:
                rv = row["lean"]["refvec"]
                rep.require(
                    e.get("tolerance") == rv.get("tolerance"),
                    f"refvec index: {rid} tolerance differs from registry",
                )
                rep.require(
                    e.get("inputs") == rv.get("inputs"),
                    f"refvec index: {rid} inputs differ from registry",
                )
                rep.require(
                    e.get("lean_decl") == row["lean"].get("kernel"),
                    f"refvec index: {rid} kernel differs",
                )
        for rid, row in ported.items():
            if "refvec" in row["lean"]:
                rep.require(rid in seen, f"refvec index: no entry for {rid}")
    check_legacy_refvec(paths, ported, kinds, rep)


def _float_of_bits(v: Any) -> float | None:
    """The binary64 value of a refvec number ``{"bits": "0x..."}``, else None."""
    bits = v.get("bits") if isinstance(v, dict) else None
    if not (isinstance(bits, str) and re.fullmatch(r"0x[0-9a-f]{16}", bits)):
        return None
    return struct.unpack(">d", int(bits, 16).to_bytes(8, "big"))[0]


def _check_legacy_entry(
    rid: str, i: int, e: Any, rep: Report
) -> tuple[str, list[str], list[str], dict[str, Any]] | None:
    """Schema of one ``lean.legacy_refvec`` entry; returns its parts when valid."""
    w = f"{rid}: lean.legacy_refvec[{i}]"
    if not isinstance(e, dict):
        rep.errors.append(f"{w}: must be a table")
        return None
    kernel, ins, outs = e.get("kernel"), e.get("inputs"), e.get("outputs")
    dom, tol = e.get("domain"), e.get("tolerance")
    ok = _is_text(kernel)
    rep.require(ok, f"{w}: needs kernel")
    for key, val in (("inputs", ins), ("outputs", outs)):
        good = isinstance(val, list) and len(val) > 0 and all(_is_text(x) for x in val)
        rep.require(good, f"{w}: {key} must list names")
        ok = ok and good
    good = (
        isinstance(dom, dict)
        and isinstance(ins, list)
        and set(dom) == set(ins)
        and all(
            isinstance(iv, list)
            and len(iv) == 2
            and all(isinstance(x, (int, float)) for x in iv)
            and iv[0] <= iv[1]
            for iv in dom.values()
        )
    )
    rep.require(good, f"{w}: domain must give [lo, hi] for every input")
    ok = ok and good
    good = (
        isinstance(tol, dict)
        and set(tol) == {"rel", "abs"}
        and all(isinstance(v, (int, float)) and v >= 0 for v in tol.values())
    )
    rep.require(good, f"{w}: tolerance needs non-negative rel and abs")
    rep.require(_is_text(e.get("source")), f"{w}: needs source (legacy path:line)")
    if not (ok and good):
        return None
    return kernel, ins, outs, dom


def check_legacy_refvec(
    paths: model.Paths,
    ported: dict[str, dict[str, Any]],
    decls: dict[str, dict[str, Any]] | None,
    rep: Report,
) -> None:
    """``lean.legacy_refvec`` entries against the audit and ``refvec/*_legacy.json``.

    Each entry's kernel must be an audited ``def`` with status ``ok``; when the
    reference-vector index exists, the legacy files must hold exactly one equation
    per entry (same row id and kernel) with the entry's inputs, outputs, domain and
    tolerance, every case must name exactly those inputs and outputs, every input
    must lie inside the domain and every output must be finite. An equation in a
    legacy file without a registry entry is an error too.
    """
    emitted: dict[tuple[str, str], tuple[str, dict[str, Any]]] = {}
    check_files = paths.refvec_index.exists()
    if check_files:
        for f in sorted(paths.refvec_index.parent.glob("*_legacy.json")):
            for eq in model.load_json(f).get("equations", []):
                key = (str(eq.get("id")), str(eq.get("lean_decl")))
                rep.require(key not in emitted, f"{f.name}: {key} emitted twice")
                emitted[key] = (f.name, eq)
    wanted: set[tuple[str, str]] = set()
    for rid, row in ported.items():
        for i, e in enumerate(row["lean"].get("legacy_refvec", [])):
            parts = _check_legacy_entry(rid, i, e, rep)
            if parts is None:
                continue
            kernel, ins, outs, dom = parts
            wanted.add((rid, kernel))
            if decls is not None:
                d = decls.get(kernel)
                rep.require(
                    d is not None
                    and d.get("kind") == "def"
                    and d.get("status") == "ok",
                    f"{rid}: legacy kernel {kernel} is not an audited def with"
                    " status ok",
                )
            if not check_files:
                continue
            hit = emitted.get((rid, kernel))
            if hit is None:
                rep.errors.append(
                    f"{rid}: legacy kernel {kernel} has no equation in"
                    " refvec/*_legacy.json"
                )
                continue
            fname, eq = hit
            w = f"{fname}: {rid} / {kernel}"
            for key, want in (
                ("inputs", ins),
                ("outputs", outs),
                ("domain", dom),
                ("tolerance", e.get("tolerance")),
            ):
                rep.require(eq.get(key) == want, f"{w}: {key} differ from the registry")
            cases = eq.get("cases", [])
            rep.require(len(cases) > 0, f"{w}: no cases")
            for c in cases:
                cw = f"{w} case {c.get('name')!r}"
                cin, cout = c.get("in", {}), c.get("out", {})
                rep.require(
                    isinstance(cin, dict) and set(cin) == set(ins),
                    f"{cw}: inputs {sorted(cin)} != {sorted(ins)}",
                )
                rep.require(
                    isinstance(cout, dict) and set(cout) == set(outs),
                    f"{cw}: outputs {sorted(cout)} != {sorted(outs)}",
                )
                for name in ins:
                    x = _float_of_bits(cin.get(name)) if isinstance(cin, dict) else None
                    lo, hi = dom[name]
                    rep.require(
                        x is not None and lo <= x <= hi,
                        f"{cw}: input {name} = {x} outside the domain [{lo}, {hi}]",
                    )
                for name in outs:
                    y = (
                        _float_of_bits(cout.get(name))
                        if isinstance(cout, dict)
                        else None
                    )
                    rep.require(
                        y is not None and math.isfinite(y),
                        f"{cw}: output {name} = {y} is not finite",
                    )
    for rid, kernel in sorted(set(emitted) - wanted):
        rep.errors.append(
            f"{emitted[(rid, kernel)][0]}: {rid} / {kernel} has no lean.legacy_refvec"
            " entry on a ported row"
        )


def legacy_citations(row: dict[str, Any]) -> list[str]:
    """Every legacy path:line citation of a row: its ``legacy`` list, the ``legacy``
    lists of its merged-row records and the ``source`` of each ``lean.legacy_refvec``
    entry (split on ';')."""
    out = [s for s in row.get("legacy", []) if isinstance(s, str)]
    for mrec in row.get("merged_row", []):
        out += [s for s in mrec.get("legacy", []) if isinstance(s, str)]
    lean = row.get("lean")
    for e in lean.get("legacy_refvec", []) if isinstance(lean, dict) else []:
        out += [s.strip() for s in str(e.get("source", "")).split(";") if s.strip()]
    return out


class _GitTree:
    """Line counts of files at one commit, read with ``git cat-file``."""

    def __init__(self, root: Any, rev: str) -> None:
        self.root = str(root)
        self.rev = rev
        self._lines: dict[str, int | None] = {}

    def _git(self, *args: str) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(
            ["git", "-C", self.root, *args], capture_output=True, check=False
        )

    def has_commit(self) -> bool:
        return self._git("cat-file", "-e", f"{self.rev}^{{commit}}").returncode == 0

    def lines(self, path: str) -> int | None:
        """Number of lines of ``path`` at the commit; None if it is not a file."""
        if path not in self._lines:
            spec = f"{self.rev}:{path}"
            kind = self._git("cat-file", "-t", spec)
            if kind.returncode != 0 or kind.stdout.strip() != b"blob":
                self._lines[path] = None
            else:
                data = self._git("cat-file", "blob", spec).stdout
                n = data.count(b"\n")
                self._lines[path] = n + (1 if data and not data.endswith(b"\n") else 0)
        return self._lines[path]


def check_legacy_locations(
    paths: model.Paths,
    reg: dict[str, Any],
    rows: dict[str, dict[str, Any]],
    rep: Report,
) -> None:
    """Resolve legacy ``path:line`` citations against ``meta.legacy_base``.

    A citation whose file is missing at that commit, or whose line lies past the end
    of the file, is an error on a row with ``lean.status = 'ported'`` (its family
    has been worked) and a warning on any other row. Free-text citations without a
    ``path:line`` prefix are not checked. Without git, or when the commit is not in
    the repository, the check is skipped with a warning.
    """
    base = reg.get("meta", {}).get("legacy_base")
    if not _is_text(base):
        rep.warnings.append(
            "registry: meta.legacy_base missing; legacy path:line citations not"
            " resolved"
        )
        return
    tree = _GitTree(paths.root, base)
    try:
        present = tree.has_commit()
    except OSError:
        rep.warnings.append(
            f"git not available: legacy citations not resolved against {base}"
        )
        return
    if not present:
        rep.warnings.append(
            f"commit {base} (meta.legacy_base) not in {paths.root}: legacy citations"
            " not resolved"
        )
        return
    for rid, row in rows.items():
        ported = row.get("lean", {}).get("status") == "ported"
        for loc in legacy_citations(row):
            m = LEGACY_LOC.match(loc)
            if not m:
                continue
            path, spec = m.groups()
            nums = [int(x) for x in re.findall(r"\d+", spec)]
            n = tree.lines(path)
            if n is None:
                msg = f"{rid}: legacy {loc!r}: {path} is not a file at {base}"
            elif min(nums) < 1 or max(nums) > n:
                msg = (
                    f"{rid}: legacy {loc!r}: line {max(nums)} is past the end of "
                    f"{path} ({n} lines) at {base}"
                )
            else:
                continue
            (rep.errors if ported else rep.warnings).append(msg)


def run(paths: model.Paths) -> Report:
    rep = Report()
    reg = model.load_toml(paths.registry)
    dec = model.load_toml(paths.decisions)
    row_ids = {
        r.get("id") for r in reg.get("equation", []) if isinstance(r.get("id"), str)
    }
    dec_ids = check_decisions(dec, row_ids, rep)
    rows = check_registry(reg, dec_ids, rep)
    check_generated(paths, rows, rep)
    check_legacy_locations(paths, reg, rows, rep)
    return rep
