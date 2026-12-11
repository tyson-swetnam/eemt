# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Shared configuration for the core tests.

Hypothesis keeps no example database: the property tests write nothing into the
repository (no ``.hypothesis/`` directory) and run the same way on a read-only
checkout. The per-module ``settings(...)`` objects inherit this profile because
conftest is imported before the test modules.
"""

from __future__ import annotations

from hypothesis import settings

settings.register_profile("eemt-core", database=None)
settings.load_profile("eemt-core")
