# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Record the frozen legacy kernels' outputs on the seeded synthetic inputs.

Usage (from the repository root, NumPy required)::

    python tests/legacy_oracles/capture.py            # rewrite outputs.json
    python tests/legacy_oracles/capture.py --check    # exit 1 if it would change

``outputs.json`` holds, per runner (``smoke_monthly``, ``smoke_daily``, ``seaz_daily``,
``pinaleno_daily``), the 12 monthly arrays of every key in ``oracles.RESULT_KEYS`` as
Python float reprs (exact float64 round trip), together with the seed, grid shape,
year, the frozen files' sha256 and the NumPy version used.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import oracles  # noqa: E402

OUT = HERE / "outputs.json"


def capture() -> dict[str, object]:
    data = oracles.synthetic()
    return {
        "schema": "eemt-legacy-oracle-outputs/1",
        "seed": data["seed"],
        "shape": data["shape"],
        "year": data["year"],
        "frozen_sha256": oracles.FROZEN,
        "numpy": np.__version__,
        "results": {name: run(data) for name, run in oracles.RUNNERS.items()},
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    new = capture()
    text = json.dumps(new, indent=None, sort_keys=True) + "\n"
    if args.check:
        old = json.loads(OUT.read_text())
        same = old["results"] == new["results"]
        print("outputs.json reproduced" if same else "outputs.json DIFFERS")
        return 0 if same else 1
    OUT.write_text(text)
    print(f"wrote {OUT} ({len(text)} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
