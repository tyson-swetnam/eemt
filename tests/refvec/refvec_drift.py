# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Compare regenerated reference vectors with the committed ones (CI drift check).

usage: python3 tests/refvec/refvec_drift.py COMMITTED_DIR REGENERATED_DIR

The vectors are computed with the platform's libm (Lean's ``Float`` transcendental
functions call C ``exp``, ``sin``, ...), so a different C library can move a result by a
few ulp. The check therefore uses each equation's own tolerance, on inputs (some are
computed by kernels) and outputs alike; only entries marked ``exact`` (rational-only
kernels) must match bit for bit. The sets of files, equations (row id + Lean
declaration), case names, input and output names must be identical. Exit status 1 on any
difference, with one line per difference.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import refvec_data as rv  # noqa: E402


def load(d: Path) -> dict[str, dict]:
    return {p.name: json.loads(p.read_text()) for p in sorted(d.glob("*.json"))}


def compare(old: dict[str, dict], new: dict[str, dict]) -> list[str]:
    out: list[str] = []
    if set(old) != set(new):
        out.append(
            f"files differ: only committed {sorted(set(old) - set(new))}, "
            f"only regenerated {sorted(set(new) - set(old))}"
        )
    for name in sorted(set(old) & set(new)):
        if name == "index.json":
            if old[name] != new[name]:
                out.append("index.json differs")
            continue
        eo = {(e["id"], e["lean_decl"]): e for e in old[name]["equations"]}
        en = {(e["id"], e["lean_decl"]): e for e in new[name]["equations"]}
        if set(eo) != set(en):
            out.append(f"{name}: equations differ: {sorted(set(eo) ^ set(en))}")
        for key in sorted(set(eo) & set(en)):
            a, b = eo[key], en[key]
            meta = ("inputs", "outputs", "domain", "exact", "tolerance")
            if any(a[k] != b[k] for k in meta):
                out.append(f"{name} {key}: metadata differs")
                continue
            ca = {c["name"]: c for c in a["cases"]}
            cb = {c["name"]: c for c in b["cases"]}
            if list(ca) != list(cb):
                out.append(f"{name} {key}: case names or order differ")
                continue
            for cname, c in ca.items():
                for side in ("in", "out"):
                    va = {k: rv.f64(v["bits"]) for k, v in c[side].items()}
                    vb = {k: rv.f64(v["bits"]) for k, v in cb[cname][side].items()}
                    if set(va) != set(vb):
                        out.append(f"{name} {key} {cname}: {side} names differ")
                        continue
                    for k in va:
                        if not rv.within(vb[k], va[k], a["tolerance"], a["exact"]):
                            out.append(
                                f"{name} {key} {cname} {side}.{k}: committed "
                                f"{va[k]!r}, regenerated {vb[k]!r}"
                            )
    return out


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    diffs = compare(load(Path(argv[0])), load(Path(argv[1])))
    for d in diffs:
        print(d)
    if diffs:
        print(f"refvec drift: {len(diffs)} difference(s)", file=sys.stderr)
        return 1
    print(
        "refvec drift: none (each equation within its own tolerance; exact rows "
        "bit-equal)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
