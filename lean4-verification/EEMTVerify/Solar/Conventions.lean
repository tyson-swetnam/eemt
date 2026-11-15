-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
/-!
# Solar sign conventions over ℝ

The conversion between the astronomical and the GRASS-internal convention
(`EEMTKernel.Solar.Conventions`) is an involution, and `sin φ · sin δ` does not depend on the
convention.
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

/-- `sin φ · sin δ` is the same in both conventions. -/
theorem AstroAngles.sinLatSinDecl_toGrass (a : AstroAngles ℝ) :
    a.toGrass.sinLatSinDecl = a.sinLatSinDecl := by
  obtain ⟨φ, δ⟩ := a
  show Real.sin (-φ) * Real.sin (-δ) = Real.sin φ * Real.sin δ
  rw [Real.sin_neg, Real.sin_neg, neg_mul_neg]

end EEMT
