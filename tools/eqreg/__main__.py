# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Entry point for ``python3 -m tools.eqreg`` and ``python3 tools/eqreg``."""

from __future__ import annotations

import sys
from pathlib import Path

_REPO = Path(__file__).resolve().parents[2]
if str(_REPO) not in sys.path:
    sys.path.insert(0, str(_REPO))

from tools.eqreg.cli import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main())
