# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The shared Python core (``src/eemt_core``, Area C) against the canonical reference
vectors.

For every registry row whose ``code.python.symbol`` names a function
(``module:function``, status not ``n/a``), the function is called with each case's
inputs, positionally in the vector entry's input order (the Lean kernel's argument
order, which is the core's signature contract), once with Python floats and once with
one NumPy array per input holding all cases. A single output is a number or array;
several outputs are a tuple in the entry's output order or a mapping keyed by output
name.

* ``linked`` and ``pending`` rows must match every case within the entry's tolerance
  (bit-equal for ``exact`` entries).
* ``divergent`` rows are strict expected failures: the test passes only while at least
  one case differs, so fixing the code forces a registry update.
* A row with a symbol but no canonical vectors (its Lean port is not done) is skipped
  with that reason.

Until ``src/eemt_core`` exists the whole module is skipped.
"""

from __future__ import annotations

import importlib
import sys
from collections.abc import Mapping, Sequence
from typing import Any

import pytest
import refvec_data as rv

CORE = rv.REPO / "src" / "eemt_core"
if not CORE.is_dir():
    pytest.skip(
        f"{CORE.relative_to(rv.REPO)} does not exist yet (Area C adds the shared "
        f"Python "
        "core); nothing to check against the vectors",
        allow_module_level=True,
    )
if str(rv.REPO / "src") not in sys.path:
    sys.path.insert(0, str(rv.REPO / "src"))

ROWS = rv.registry_rows()
CANON = rv.canonical_by_id()
LINKED = sorted(
    (rid, row["code"]["python"])
    for rid, row in ROWS.items()
    if isinstance((row.get("code") or {}).get("python"), dict)
    and row["code"]["python"].get("symbol")
    and row["code"]["python"].get("status") != "n/a"
)


def _resolve(symbol: str) -> Any:
    mod, _, func = symbol.partition(":")
    return getattr(importlib.import_module(mod), func)


def _outputs(value: Any, names: Sequence[str]) -> list[Any]:
    if isinstance(value, Mapping):
        return [value[n] for n in names]
    if len(names) == 1:
        return [value]
    assert isinstance(value, Sequence) and len(value) == len(names), (
        f"expected {len(names)} outputs {list(names)}, got {value!r}"
    )
    return list(value)


def _mismatches(fn: Any, entry: dict[str, Any]) -> list[str]:
    bad = []
    tol, exact = entry["tolerance"], entry["exact"]
    cases = list(rv.iter_cases(entry))
    for name, xs, ys in cases:
        got = _outputs(fn(*xs), entry["outputs"])
        for out, g, y in zip(entry["outputs"], got, ys, strict=True):
            if not rv.within(float(g), y, tol, exact):
                bad.append(f"scalar {name}/{out}: core {float(g)!r}, vector {y!r}")
    try:
        import numpy as np
    except ImportError:
        return bad
    cols = [
        np.array([xs[i] for _, xs, _ in cases], dtype=np.float64)
        for i in range(len(entry["inputs"]))
    ]
    got = _outputs(fn(*cols), entry["outputs"])
    for j, out in enumerate(entry["outputs"]):
        arr = np.broadcast_to(np.asarray(got[j], dtype=np.float64), (len(cases),))
        for (name, _, ys), g in zip(cases, arr, strict=True):
            if not rv.within(float(g), ys[j], tol, exact):
                bad.append(f"array {name}/{out}: core {float(g)!r}, vector {ys[j]!r}")
    return bad


@pytest.mark.parametrize(("rid", "link"), LINKED, ids=[r for r, _ in LINKED])
def test_core_matches_vectors(rid: str, link: dict[str, Any]) -> None:
    entry = CANON.get(rid)
    if entry is None:
        pytest.skip(f"{rid}: no canonical reference vectors (Lean port not done)")
    fn = _resolve(link["symbol"])
    bad = _mismatches(fn, entry)
    if link.get("status") == "divergent":
        assert bad, (
            f"{rid} is registered as divergent but {link['symbol']} now matches every "
            "case: update code.python.status (and the decision) in the registry"
        )
    else:
        assert not bad, f"{rid} ({link['symbol']}):\n" + "\n".join(bad)
