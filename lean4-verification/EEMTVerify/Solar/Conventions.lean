-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
/-!
# Solar sign conventions over ℝ

The conversion between the astronomical and the GRASS-internal convention
(`EEMTKernel.Solar.Conventions`) is an involution. That `sin φ · sin δ` (`C₃₃`) does not
depend on the convention is part of `EEMT.Solar.lumConstants_neg`.
-/
namespace EEMT

theorem AstroAngles.toGrass_toAstro (a : AstroAngles ℝ) : a.toGrass.toAstro = a := by
  obtain ⟨φ, δ⟩ := a
  show (⟨-(-φ), -(-δ)⟩ : AstroAngles ℝ) = ⟨φ, δ⟩
  rw [neg_neg, neg_neg]

theorem GrassAngles.toAstro_toGrass (g : GrassAngles ℝ) : g.toAstro.toGrass = g := by
  obtain ⟨φ, δ⟩ := g
  show (⟨-(-φ), -(-δ)⟩ : GrassAngles ℝ) = ⟨φ, δ⟩
  rw [neg_neg, neg_neg]

end EEMT
