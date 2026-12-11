# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Fixtures for the web-interface tests.

The web app lives in ``web-interface/`` (not an installed package), so that directory
and ``src/`` go on ``sys.path``. No test talks to a real Docker daemon: tests that
reach the Docker CLI backend put a stub ``docker`` executable first on ``PATH``.
"""

from __future__ import annotations

import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
WEB = REPO / "web-interface"
for p in (WEB, REPO / "src"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))
