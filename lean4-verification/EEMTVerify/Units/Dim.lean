-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Mathlib
/-!
# Physical dimensions

A dimension is a vector of integer exponents of length L, mass M, time T and temperature Θ.
Integer exponents suffice: empirical regressions take unit-stripped numbers. Dimensions used in
types must be closed (literal) terms; the S1 spike showed that symbolic dimension indices do not
unify, so there are no dimension-generic lemmas and one unit bridge per formula.
-/
namespace EEMT.Units

/-- Exponents of (L, M, T, Θ). -/
@[ext] structure Dim where
  L : Int
  M : Int
  T : Int
  Θ : Int
  deriving DecidableEq, Repr

instance : Add Dim := ⟨fun a b => ⟨a.L + b.L, a.M + b.M, a.T + b.T, a.Θ + b.Θ⟩⟩
instance : Sub Dim := ⟨fun a b => ⟨a.L - b.L, a.M - b.M, a.T - b.T, a.Θ - b.Θ⟩⟩
instance : Neg Dim := ⟨fun a => ⟨-a.L, -a.M, -a.T, -a.Θ⟩⟩
instance : Zero Dim := ⟨⟨0, 0, 0, 0⟩⟩

namespace Dim
/-- dimensionless -/
abbrev one : Dim := ⟨0, 0, 0, 0⟩
abbrev length : Dim := ⟨1, 0, 0, 0⟩
abbrev mass : Dim := ⟨0, 1, 0, 0⟩
abbrev time : Dim := ⟨0, 0, 1, 0⟩
abbrev temp : Dim := ⟨0, 0, 0, 1⟩
abbrev area : Dim := ⟨2, 0, 0, 0⟩
abbrev volume : Dim := ⟨3, 0, 0, 0⟩
/-- kg m⁻³ -/
abbrev density : Dim := ⟨-3, 1, 0, 0⟩
/-- kg m⁻² (and mm of water) -/
abbrev arealMass : Dim := ⟨-2, 1, 0, 0⟩
/-- kg m⁻² s⁻¹ (NPP, precipitation rate) -/
abbrev massFlux : Dim := ⟨-2, 1, -1, 0⟩
/-- J = kg m² s⁻² -/
abbrev energy : Dim := ⟨2, 1, -2, 0⟩
/-- W = kg m² s⁻³ -/
abbrev power : Dim := ⟨2, 1, -3, 0⟩
/-- J kg⁻¹ = m² s⁻² -/
abbrev specificEnergy : Dim := ⟨2, 0, -2, 0⟩
/-- J m⁻² = kg s⁻² (an amount per area: a total) -/
abbrev energyPerArea : Dim := ⟨0, 1, -2, 0⟩
/-- W m⁻² = kg s⁻³ (a rate per area) -/
abbrev energyFlux : Dim := ⟨0, 1, -3, 0⟩
/-- Pa = kg m⁻¹ s⁻² -/
abbrev pressure : Dim := ⟨-1, 1, -2, 0⟩
end Dim

/-- A rate times a time is a total; a total plus a rate does not type-check. -/
example : Dim.energyFlux + Dim.time = Dim.energyPerArea := rfl
example : Dim.massFlux + Dim.specificEnergy = Dim.energyFlux := rfl
example : Dim.energyFlux ≠ Dim.energyPerArea := by decide

end EEMT.Units
