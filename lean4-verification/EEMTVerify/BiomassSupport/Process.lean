-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
/-!
# Soil production and steady-state regolith depth (Pelletier & Rasmussen 2009)

Rows `biomass.soil_production_eemt` and `biomass.regolith_depth_steady_state` (tier 2; SDR-024 A,
part bio_process: keep the sourced relations `P₀ = a e^(b EEMT)` and `H_S = H₀ ln(P₀/U)` with the
parameters cited to Pelletier & Rasmussen 2009 once read; remove the documented
`0.05 exp(−0.02 EEMT)`). Both are secondary-read (restated in Rasmussen et al. 2011 p. 25); the
sign `b > 0` is an inference and is a hypothesis wherever it is used.
-/
namespace EEMT.Biomass
open Set

/-! ## `biomass.soil_production_eemt` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem soilProductionMax_real' (a b E : ℝ) :
    soilProductionMax a b E = a * Real.exp (b * E) := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem soilProductionMax_real (a b E : ℝ) :
    soilProductionMax a b E = a * Real.exp (b * E) := soilProductionMax_real' a b E

/-- B: `a > 0` implies `P₀ > 0` for every EEMT, and `P₀(0) = a`. -/
theorem soilProductionMax_bounds {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∀ E : ℝ, 0 < soilProductionMax a b E) ∧ soilProductionMax a b 0 = a := by
  refine ⟨fun E => ?_, ?_⟩
  · rw [soilProductionMax_real]; positivity
  · rw [soilProductionMax_real]; simp

/-- M: for `a > 0` and `b > 0`, strictly increasing in EEMT. -/
theorem soilProductionMax_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono fun E : ℝ => soilProductionMax a b E := by
  intro x y hxy
  simp only [soilProductionMax_real]
  have : b * x < b * y := mul_lt_mul_of_pos_left hxy hb
  have := Real.exp_lt_exp.mpr this
  exact mul_lt_mul_of_pos_left this ha

/-- Bridge for the legacy documented form (docs/algorithms/eemt-calculations.md:430-434). -/
@[eemt_bridge] theorem soilProductionDocs_real (E : ℝ) :
    Legacy.Biomass.soilProductionDocs E = 0.05 * Real.exp (-(0.02 * E)) := rfl

/-- X: the documented form `0.05 exp(−0.02 EEMT)` is strictly decreasing, and a sourced curve
`a exp(b EEMT)` that agrees with it at two distinct EEMT values has `b = −0.02`; so for no
`a > 0`, `b > 0` do the two agree at two points. -/
@[eemt_divergence] theorem soilProduction_docs_divergence :
    StrictAnti (Legacy.Biomass.soilProductionDocs : ℝ → ℝ) ∧
      ∀ {a b E₁ E₂ : ℝ}, 0 < a → E₁ ≠ E₂ →
        soilProductionMax a b E₁ = Legacy.Biomass.soilProductionDocs E₁ →
        soilProductionMax a b E₂ = Legacy.Biomass.soilProductionDocs E₂ → b = -0.02 := by
  refine ⟨fun x y hxy => ?_, fun {a b E₁ E₂} ha hne h1 h2 => ?_⟩
  · simp only [soilProductionDocs_real]
    have : -(0.02 * y) < -(0.02 * x) := by linarith
    have := Real.exp_lt_exp.mpr this
    linarith
  · rw [soilProductionMax_real, soilProductionDocs_real] at h1 h2
    have l1 := congrArg Real.log h1
    have l2 := congrArg Real.log h2
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at l1 l2
    have hsub : (b + 0.02) * (E₁ - E₂) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) hne

/-- `m² yr MJ⁻¹`, the unit of `b`. -/
noncomputable def m2YrPerMJ : Units.Unit ⟨0, -1, 3, 0⟩ :=
  Units.meter * Units.meter * Units.year365 / Units.megajoule

/-- `MJ m⁻² yr⁻¹`, the unit of EEMT. -/
noncomputable def mjPerM2PerYr : Units.Unit Units.Dim.energyFlux :=
  Units.megajoule / (Units.meter * Units.meter) / Units.year365

/-- U: `b · EEMT` is dimensionless (M⁻¹ T³ times M T⁻³); its SI value is the product of the
numbers in m² yr MJ⁻¹ and MJ m⁻² yr⁻¹, which is what the kernel exponentiates; `P₀` carries the
unit of `a`. -/
@[eemt_unit_bridge] theorem soilProductionMax_units (a b E : ℝ) :
    (Units.Qty.of b m2YrPerMJ * Units.Qty.of E mjPerM2PerYr : Units.Qty Units.Dim.one).si = b * E ∧
      soilProductionMax a b E =
        a * Real.exp (Units.Qty.of b m2YrPerMJ * Units.Qty.of E mjPerM2PerYr :
          Units.Qty Units.Dim.one).si := by
  have h : (Units.Qty.of b m2YrPerMJ * Units.Qty.of E mjPerM2PerYr : Units.Qty Units.Dim.one).si =
      b * E := by
    simp only [m2YrPerMJ, mjPerM2PerYr, Units.meter, Units.year365, Units.megajoule,
      Units.Qty.mul_si, Units.Qty.of_si, Units.Unit.div_factor, Units.Unit.mul_factor]
    field_simp
  exact ⟨h, by rw [h, soilProductionMax_real]⟩

/-! ## `biomass.regolith_depth_steady_state` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem regolithDepthSteady_real' (H0 P0 U : ℝ) :
    regolithDepthSteady H0 P0 U = H0 * Real.log (P0 / U) := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem regolithDepthSteady_real (H0 P0 U : ℝ) :
    regolithDepthSteady H0 P0 U = H0 * Real.log (P0 / U) := regolithDepthSteady_real' H0 P0 U

/-- W: for `P₀ > 0`, `U > 0` the logarithm's argument is positive, so `Real.log` is the true
logarithm (`exp (H_S / H₀) = P₀ / U` for `H₀ ≠ 0`); a non-positive argument (NaN or −∞ in Float)
is excluded from the vectors. -/
theorem regolithDepthSteady_wellDefined {H0 P0 U : ℝ} (hH : H0 ≠ 0) (hP : 0 < P0) (hU : 0 < U) :
    0 < P0 / U ∧ Real.exp (regolithDepthSteady H0 P0 U / H0) = P0 / U := by
  refine ⟨div_pos hP hU, ?_⟩
  rw [regolithDepthSteady_real, mul_div_cancel_left₀ _ hH, Real.exp_log (div_pos hP hU)]

/-- B: for `H₀ > 0`: `H_S ≥ 0 ↔ P₀ ≥ U` and `H_S = 0 ↔ P₀ = U`. -/
theorem regolithDepthSteady_bounds {H0 P0 U : ℝ} (hH : 0 < H0) (hP : 0 < P0) (hU : 0 < U) :
    (0 ≤ regolithDepthSteady H0 P0 U ↔ U ≤ P0) ∧ (regolithDepthSteady H0 P0 U = 0 ↔ P0 = U) := by
  rw [regolithDepthSteady_real]
  have hq : 0 < P0 / U := div_pos hP hU
  constructor
  · rw [mul_nonneg_iff_of_pos_left hH, Real.log_nonneg_iff hq, one_le_div hU]
  · rw [mul_eq_zero, or_iff_right hH.ne', Real.log_eq_zero]
    constructor
    · rintro (h | h | h)
      · exact absurd h hq.ne'
      · exact (div_eq_one_iff_eq hU.ne').mp h
      · linarith
    · intro h; right; left; rw [h, div_self hU.ne']

/-- M: for `H₀ > 0`, strictly increasing in `P₀` and strictly decreasing in `U` (both > 0). -/
theorem regolithDepthSteady_mono {H0 : ℝ} (hH : 0 < H0) :
    (∀ U : ℝ, 0 < U → StrictMonoOn (fun P0 => regolithDepthSteady H0 P0 U) (Ioi 0)) ∧
      ∀ P0 : ℝ, 0 < P0 → StrictAntiOn (fun U => regolithDepthSteady H0 P0 U) (Ioi 0) := by
  refine ⟨fun U hU a ha b _ hab => ?_, fun P0 hP a ha b hb hab => ?_⟩
  · simp only [regolithDepthSteady_real]
    have ha' : (0 : ℝ) < a := ha
    have : Real.log (a / U) < Real.log (b / U) :=
      Real.log_lt_log (div_pos ha' hU) (div_lt_div_of_pos_right hab hU)
    exact mul_lt_mul_of_pos_left this hH
  · simp only [regolithDepthSteady_real]
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    have : Real.log (P0 / b) < Real.log (P0 / a) :=
      Real.log_lt_log (div_pos hP hb') (div_lt_div_of_pos_left hP ha' hab)
    exact mul_lt_mul_of_pos_left this hH

/-- E (composition of two kernels): with `P₀ = a exp(b EEMT)` the depth is affine in EEMT,
`H_S = H₀ (log a + b EEMT − log U)`, and for `H₀ > 0`, `b > 0` it is non-negative exactly when
`EEMT ≥ log(U/a)/b` (the paper's EEMT threshold). -/
theorem regolithDepth_of_soilProduction {H0 a b U : ℝ} (ha : 0 < a) (hU : 0 < U) (E : ℝ) :
    regolithDepthSteady H0 (soilProductionMax a b E) U =
        H0 * (Real.log a + b * E - Real.log U) ∧
      (0 < H0 → 0 < b →
        (0 ≤ regolithDepthSteady H0 (soilProductionMax a b E) U ↔ Real.log (U / a) / b ≤ E)) := by
  have hP : 0 < soilProductionMax a b E := (soilProductionMax_bounds ha b).1 E
  have e : regolithDepthSteady H0 (soilProductionMax a b E) U =
      H0 * (Real.log a + b * E - Real.log U) := by
    rw [regolithDepthSteady_real, soilProductionMax_real,
      Real.log_div (by positivity) hU.ne', Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨e, fun hH hb => ?_⟩
  rw [e, mul_nonneg_iff_of_pos_left hH, div_le_iff₀ hb, Real.log_div hU.ne' ha.ne']
  constructor <;> intro h <;> linarith

/-- `m kyr⁻¹`, a rate unit for `P₀` and `U` (any common unit cancels). -/
noncomputable def mPerKyr : Units.Unit ⟨1, 0, -1, 0⟩ :=
  Units.meter / Units.Unit.scale 1000 (by norm_num) Units.year365

/-- The steady-state depth as a quantity: a reference depth times the log of a dimensionless
ratio of two rates. -/
noncomputable def regolithDepthQ (H0 : Units.Qty Units.Dim.length) (P0 U : Units.Qty ⟨1, 0, -1, 0⟩) :
    Units.Qty Units.Dim.length :=
  Real.log ((P0 / U : Units.Qty Units.Dim.one).si) • H0

/-- U: `P₀/U` is dimensionless and `H_S` has the dimension of `H₀`; the kernel's number is `H_S`
in the unit of `H₀` (m) for `P₀` and `U` given in the same rate unit. -/
@[eemt_unit_bridge] theorem regolithDepthSteady_units (H0 P0 U : ℝ) :
    (regolithDepthQ (Units.Qty.of H0 Units.meter) (Units.Qty.of P0 mPerKyr)
      (Units.Qty.of U mPerKyr)).valIn Units.meter = regolithDepthSteady H0 P0 U := by
  have hf : mPerKyr.factor ≠ 0 := mPerKyr.pos.ne'
  simp only [regolithDepthQ, Units.Qty.valIn, Units.Qty.smul_si, Units.Qty.div_si,
    Units.Qty.of_si, Units.meter, regolithDepthSteady_real]
  rw [mul_div_mul_right _ _ hf]
  ring

end EEMT.Biomass
