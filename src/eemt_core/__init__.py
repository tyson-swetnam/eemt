# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Shared EEMT equations: pure NumPy, no I/O.

Every function implements one row of `equations/registry.toml` (its
`code.python.symbol`) and is checked against the Lean reference vectors in
`equations/refvec/` by `tests/refvec/test_python_core.py`. NaN is the only
nodata value inside the core.
"""

__version__ = "3.0.0"
