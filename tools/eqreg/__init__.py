# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eqreg: checks and generators for the EEMT equation registry and decision register.

Standard library only. Run from the repository root::

    python3 -m tools.eqreg check
    python3 -m tools.eqreg build-index [--check]
    python3 -m tools.eqreg signoff --base REF
    python3 -m tools.eqreg render-findings [--check]

The schemas are documented in ``equations/README.md``.
"""

__all__ = ["__version__"]

__version__ = "1.0.0"
