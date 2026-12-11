# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/01_background/01_critical_zone_thermodynamics.ipynb."""

from __future__ import annotations

from nbcheck import NB_DIR, run, static_problems

NB = NB_DIR / "01_background" / "01_critical_zone_thermodynamics.ipynb"


def test_static() -> None:
    """F-C-494, F-C-495, F-C-496, F-C-498 and the legacy forms of the static checks."""
    assert static_problems(NB) == []


def test_execution() -> None:
    out = run(NB)
    # F-C-494 / SDR-038 / SDR-056: 800 mm at 15 C carries 800 * 4180 * 15 J = 50.16 MJ
    assert "E_PPT = 50.16 MJ m-2 yr-1 = 1.591 W m-2" in out
    # F-C-496: the first law keeps its derivative
    assert "Eq(Derivative(U(t), t)" in out
    # SDR-001 / SDR-003: Lieth NPP(10 C) = 3000/(1 + exp(1.315 - 1.19)) = 1406.4 g m-2,
    # E_BIO = 1406.4 / 1000 * 22 = 30.9 MJ m-2
    assert "NPP =  1406.4 g m-2 yr-1 -> E_BIO =  30.9 MJ m-2 yr-1" in out
