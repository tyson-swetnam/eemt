-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
/-!
# Tree allometry: Jucker et al. (2017), crown diameter, back-transformation, biomass power law

Rows `biomass.backtransform_correction`, `biomass.jucker_agb`, `biomass.jucker_loglinear`,
`biomass.crown_diameter_from_height`, `biomass.eemt_power_law` (all tier 2; SDR-057, SDR-058,
SDR-024 part bio_powerlaw).

What is proved is a property of the formulas over ℝ. It does not show that the Jucker regression
or the Sabino Creek power law describe trees, nor that a Float evaluation stays within any bound
of the real value.

No unit bridges: the Jucker coefficient 0.109 carries length to the power −3.58 and the power-law
exponent 3.22 is not an integer; the closed-dimension `Qty` layer has integer exponents only.
-/
namespace EEMT.Biomass
open Real Set Filter

/-! ## `biomass.backtransform_correction` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem backtransformCF_real' (σ : ℝ) :
    backtransformCF σ = Real.exp (σ * σ / 2.0) := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem backtransformCF_real (σ : ℝ) :
    backtransformCF σ = Real.exp (σ * σ / 2) := by
  rw [backtransformCF_real']; norm_num

/-- The Jucker factor `exp(0.204²/2) = exp 0.020808`. -/
theorem backtransformCF_0204 : backtransformCF (0.204 : ℝ) = Real.exp 0.020808 := by
  rw [backtransformCF_real]; norm_num

/-- B: `1.02102 ≤ exp(0.204²/2) ≤ 1.0213`. -/
theorem backtransformCF_0204_bounds :
    1.02102 ≤ backtransformCF (0.204 : ℝ) ∧ backtransformCF (0.204 : ℝ) ≤ 1.0213 := by
  rw [backtransformCF_0204]
  obtain ⟨h1, h2⟩ := exp_0_020808_bounds
  constructor <;> linarith

/-- B: `CF = 1` at `σ = 0`. -/
theorem backtransformCF_zero : backtransformCF (0 : ℝ) = 1 := by
  rw [backtransformCF_real]; simp

/-- B: `CF > 1` for `σ ≠ 0`. -/
theorem backtransformCF_gt_one {σ : ℝ} (h : σ ≠ 0) : 1 < backtransformCF σ := by
  rw [backtransformCF_real, Real.one_lt_exp_iff]
  have : 0 < σ * σ := mul_self_pos.mpr h
  positivity

/-- M: strictly increasing in `σ` on `[0, ∞)`. -/
theorem backtransformCF_strictMonoOn : StrictMonoOn (backtransformCF : ℝ → ℝ) (Ici 0) := by
  intro a ha b _ hab
  simp only [backtransformCF_real]
  have ha' : (0 : ℝ) ≤ a := ha
  gcongr

/-- L: lognormal mean identity. If `ε ~ N(0, σ²)` then `E[exp ε] = exp(σ²/2) = CF σ` (Mathlib's
Gaussian moment-generating function at `t = 1`). -/
theorem backtransformCF_lognormal_mean (σ : ℝ) :
    ∫ x, Real.exp x ∂(ProbabilityTheory.gaussianReal 0 ⟨σ * σ, mul_self_nonneg σ⟩) =
      backtransformCF σ := by
  have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0)
    (v := ⟨σ * σ, mul_self_nonneg σ⟩)) 1
  simp only [ProbabilityTheory.mgf, id, one_mul] at h
  rw [h, backtransformCF_real]
  congr 1
  change (0 : ℝ) * 1 + σ * σ * 1 ^ 2 / 2 = σ * σ / 2
  ring

/-! ## `biomass.jucker_agb` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem juckerAgb_real' (H CD : ℝ) :
    juckerAgb H CD = 0.109 * (H * CD) ^ (1.79 : ℝ) * backtransformCF 0.204 := rfl

/-- Bridge 2: the factor written out as `exp 0.020808`. -/
@[eemt_bridge] theorem juckerAgb_real (H CD : ℝ) :
    juckerAgb H CD = 0.109 * (H * CD) ^ (1.79 : ℝ) * Real.exp 0.020808 := by
  rw [juckerAgb_real', backtransformCF_0204]

/-- W (restated): for `H, CD ≥ 0` the `rpow` base `H·CD` is non-negative (so `Real.rpow` is the
ordinary power, as Float `pow` is) and the biomass is non-negative. -/
theorem juckerAgb_nonneg {H CD : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ CD) : 0 ≤ juckerAgb H CD := by
  rw [juckerAgb_real]
  have : 0 ≤ H * CD := mul_nonneg hH hC
  positivity

/-- B: positive for `H, CD > 0`. -/
theorem juckerAgb_pos {H CD : ℝ} (hH : 0 < H) (hC : 0 < CD) : 0 < juckerAgb H CD := by
  rw [juckerAgb_real]
  have : 0 < H * CD := mul_pos hH hC
  positivity

/-- B: zero when `H·CD = 0`. -/
theorem juckerAgb_eq_zero {H CD : ℝ} (h : H * CD = 0) : juckerAgb H CD = 0 := by
  rw [juckerAgb_real, h, Real.zero_rpow (by norm_num)]; ring

/-- B: `0 < agb` for `H, CD > 0` and `agb = 0` when `H·CD = 0`. -/
theorem juckerAgb_bounds {H CD : ℝ} :
    (0 < H → 0 < CD → 0 < juckerAgb H CD) ∧ (H * CD = 0 → juckerAgb H CD = 0) :=
  ⟨juckerAgb_pos, juckerAgb_eq_zero⟩

/-- M: strictly increasing in `H` on `[0, ∞)` for fixed `CD > 0`. -/
theorem juckerAgb_strictMonoOn_height {CD : ℝ} (hC : 0 < CD) :
    StrictMonoOn (fun H => juckerAgb H CD) (Ici 0) := by
  intro a ha b _ hab
  simp only [juckerAgb_real]
  have ha' : (0 : ℝ) ≤ a * CD := mul_nonneg ha hC.le
  have hab' : a * CD < b * CD := mul_lt_mul_of_pos_right hab hC
  have := Real.rpow_lt_rpow ha' hab' (by norm_num : (0 : ℝ) < 1.79)
  have he := Real.exp_pos 0.020808
  nlinarith

/-- M: strictly increasing in `CD` on `[0, ∞)` for fixed `H > 0`. -/
theorem juckerAgb_strictMonoOn_crown {H : ℝ} (hH : 0 < H) :
    StrictMonoOn (fun CD => juckerAgb H CD) (Ici 0) := by
  intro a ha b _ hab
  simp only [juckerAgb_real]
  have ha' : (0 : ℝ) ≤ H * a := mul_nonneg hH.le ha
  have hab' : H * a < H * b := mul_lt_mul_of_pos_left hab hH
  have := Real.rpow_lt_rpow ha' hab' (by norm_num : (0 : ℝ) < 1.79)
  have he := Real.exp_pos 0.020808
  nlinarith

/-- L: depends only on the product `H·CD`. -/
theorem juckerAgb_comm (H CD : ℝ) : juckerAgb H CD = juckerAgb CD H := by
  simp only [juckerAgb_real, mul_comm H CD]

/-- L (restated: `H, CD ≥ 0` added, the row's domain): `agb (k·H) CD = k^1.79 · agb H CD` for
`k ≥ 0`. -/
theorem juckerAgb_scale {k H CD : ℝ} (hk : 0 ≤ k) (hH : 0 ≤ H) (hC : 0 ≤ CD) :
    juckerAgb (k * H) CD = k ^ (1.79 : ℝ) * juckerAgb H CD := by
  simp only [juckerAgb_real]
  rw [show k * H * CD = k * (H * CD) by ring, Real.mul_rpow hk (mul_nonneg hH hC)]
  ring

/-- E: for `H·CD > 0`, `log agb = log 0.109 + 1.79 log(H·CD) + 0.204²/2` (the power form equals
the back-transformed log-log form of Eq. 5 with the Eq. 4 correction). -/
theorem juckerAgb_log {H CD : ℝ} (h : 0 < H * CD) :
    Real.log (juckerAgb H CD) = Real.log 0.109 + 1.79 * Real.log (H * CD) + 0.204 ^ 2 / 2 := by
  rw [juckerAgb_real, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow h, Real.log_exp]
  norm_num

/-- E (two definitions): for `H·CD > 0` the Eq. 7 power form is the Eq. 5 log-log model read
back with `α = log 0.109`, `β = 1.79`, times the Eq. 4 correction factor. -/
theorem juckerAgb_eq_logAllometry {H CD : ℝ} (h : 0 < H * CD) :
    juckerAgb H CD = logAllometry (Real.log 0.109) 1.79 (H * CD) * backtransformCF 0.204 := by
  rw [juckerAgb_real']
  show _ = Real.exp (Real.log 0.109 + 1.79 * Real.log (H * CD)) * _
  rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos h, mul_comm (Real.log _)]

/-- X: the legacy notebook factor 1.02 (notebooks/energetics.ipynb cell 13) against the source
factor: `agb = agb_legacy · exp(0.020808)/1.02`, and that ratio lies in (1.00100, 1.00123). -/
@[eemt_divergence] theorem juckerAgb_legacy_ratio (H CD : ℝ) :
    juckerAgb H CD = Legacy.Biomass.juckerAgb H CD * (Real.exp 0.020808 / 1.02) ∧
      1.00100 < Real.exp 0.020808 / 1.02 ∧ Real.exp 0.020808 / 1.02 < 1.00123 := by
  obtain ⟨h1, h2⟩ := exp_0_020808_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [juckerAgb_real]
    show _ = 0.109 * (H * CD) ^ (1.79 : ℝ) * 1.02 * _
    field_simp
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- X: the legacy and canonical biomass differ at every tree with `H·CD > 0` (canonical larger). -/
@[eemt_divergence] theorem juckerAgb_gt_legacy {H CD : ℝ} (h : 0 < H * CD) :
    Legacy.Biomass.juckerAgb H CD < juckerAgb H CD := by
  obtain ⟨hr, hlo, _⟩ := juckerAgb_legacy_ratio H CD
  have hpos : 0 < Legacy.Biomass.juckerAgb H CD := by
    show 0 < 0.109 * (H * CD) ^ (1.79 : ℝ) * 1.02
    positivity
  rw [hr]
  nlinarith

/-! ## `biomass.jucker_loglinear` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem logAllometry_real' (a b x : ℝ) :
    logAllometry a b x = Real.exp (a + b * Real.log x) := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem logAllometry_real (a b x : ℝ) :
    logAllometry a b x = Real.exp (a + b * Real.log x) := logAllometry_real' a b x

/-- E: for `x > 0`, `exp(α + β log x) = exp α · x^β`. -/
theorem logAllometry_eq_power {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    logAllometry a b x = Real.exp a * x ^ b := by
  rw [logAllometry_real, Real.exp_add, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]

/-- L: `α = log 0.109` lies in (−2.217, −2.216): the documented "α = 0.109 (intercept)" is the
back-transformed scaling constant `exp α`, not the log-space intercept. -/
@[eemt_helper] theorem log_0_109_bounds_aux : -2.217 < Real.log 0.109 ∧ Real.log 0.109 < -2.216 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := exp_2_217_gt
    have e : Real.exp (-2.217) = (Real.exp 2.217)⁻¹ := Real.exp_neg _
    rw [e, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := exp_2_216_lt
    have e : Real.exp (-2.216) = (Real.exp 2.216)⁻¹ := Real.exp_neg _
    rw [e, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith

/-- L (through the kernel): with `α = log 0.109`, `logAllometry α β x = 0.109 · x^β` for `x > 0`,
and `α` lies in (−2.217, −2.216): the documented "α = 0.109 (intercept)" is the back-transformed
scaling constant `exp α`, not the log-space intercept. -/
theorem log_0_109_bounds :
    (∀ b x : ℝ, 0 < x → logAllometry (Real.log 0.109) b x = 0.109 * x ^ b) ∧
      -2.217 < Real.log 0.109 ∧ Real.log 0.109 < -2.216 :=
  ⟨fun b x hx => by rw [logAllometry_eq_power hx, Real.exp_log (by norm_num)],
    log_0_109_bounds_aux⟩

/-! ## `biomass.crown_diameter_from_height` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem crownDiameterFromHeight_real' (H : ℝ) :
    crownDiameterFromHeight H = 1.2 * H ^ (0.6 : ℝ) := rfl

/-- Bridge 2 (the literals are already Mathlib decimals). -/
@[eemt_bridge] theorem crownDiameterFromHeight_real (H : ℝ) :
    crownDiameterFromHeight H = 1.2 * H ^ (0.6 : ℝ) := crownDiameterFromHeight_real' H

/-- W: for `H ≥ 0`, `CD = 1.2 H^0.6` is non-negative and strictly increasing in `H`. -/
theorem crownDiameter_wellDefined :
    (∀ H : ℝ, 0 ≤ H → 0 ≤ crownDiameterFromHeight H) ∧
      StrictMonoOn (crownDiameterFromHeight : ℝ → ℝ) (Ici 0) := by
  refine ⟨fun H hH => ?_, fun a ha b _ hab => ?_⟩
  · rw [crownDiameterFromHeight_real]; positivity
  · simp only [crownDiameterFromHeight_real]
    have := Real.rpow_lt_rpow (show (0 : ℝ) ≤ a from ha) hab (by norm_num : (0 : ℝ) < 0.6)
    linarith

/-- E: with `CD = 1.2 H^0.6` and `H > 0`, the notebook's biomass
`0.109 (H·CD)^1.79 · c` equals `(0.109 · c · 1.2^1.79) · H^2.864`: a height-only model. -/
theorem jucker_with_modelled_crown {H : ℝ} (hH : 0 < H) (c : ℝ) :
    0.109 * (H * crownDiameterFromHeight H) ^ (1.79 : ℝ) * c =
      (0.109 * c * (1.2 : ℝ) ^ (1.79 : ℝ)) * H ^ (2.864 : ℝ) := by
  rw [crownDiameterFromHeight_real]
  have e1 : H * (1.2 * H ^ (0.6 : ℝ)) = 1.2 * H ^ (1.6 : ℝ) := by
    have : H ^ (1.6 : ℝ) = H ^ (1 : ℝ) * H ^ (0.6 : ℝ) := by
      rw [← Real.rpow_add hH]; norm_num
    rw [this, Real.rpow_one]; ring
  rw [e1, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hH.le]
  norm_num
  ring

/-- E (numeric): for the legacy factor `c = 1.02` the height-only coefficient lies in
(0.15408, 0.15409). -/
@[eemt_helper] theorem jucker_with_modelled_crown_coef_aux :
    0.15408 < 0.109 * 1.02 * (1.2 : ℝ) ^ (1.79 : ℝ) ∧
      0.109 * 1.02 * (1.2 : ℝ) ^ (1.79 : ℝ) < 0.15409 := by
  have e : (1.79 : ℝ) = ((179 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) := by norm_num
  rw [e]
  constructor
  · have := lt_rpow_natDiv (x := 1.2) (y := 0.15408 / (0.109 * 1.02)) (p := 179) (q := 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (by norm_num)] at this
    linarith
  · have := rpow_natDiv_lt (x := 1.2) (y := 0.15409 / (0.109 * 1.02)) (p := 179) (q := 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by norm_num)] at this
    linarith

/-- E (numeric, through the kernels): with the modelled crown `crownDiameterFromHeight`, the legacy
biomass (`c = 1.02`) is `k · H^2.864` with `k = 0.109 · 1.02 · 1.2^1.79` in (0.15408, 0.15409). -/
theorem jucker_with_modelled_crown_coef :
    (∀ H : ℝ, 0 < H → Legacy.Biomass.juckerAgb H (crownDiameterFromHeight H) =
        (0.109 * 1.02 * (1.2 : ℝ) ^ (1.79 : ℝ)) * H ^ (2.864 : ℝ)) ∧
      0.15408 < 0.109 * 1.02 * (1.2 : ℝ) ^ (1.79 : ℝ) ∧
        0.109 * 1.02 * (1.2 : ℝ) ^ (1.79 : ℝ) < 0.15409 :=
  ⟨fun H hH => by
    show 0.109 * (H * crownDiameterFromHeight H) ^ (1.79 : ℝ) * 1.02 = _
    exact jucker_with_modelled_crown hH 1.02,
    jucker_with_modelled_crown_coef_aux⟩

/-- L: `H = 32 m` gives `CD = 9.6 m` (`32^0.6 = 8`). -/
theorem crownDiameter_32 : crownDiameterFromHeight (32 : ℝ) = 9.6 := by
  rw [crownDiameterFromHeight_real]
  have e : (0.6 : ℝ) = ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  rw [e, rpow_natDiv_eq (by norm_num)]
  have h8 : (32 : ℝ) ^ 3 = 8 ^ 5 := by norm_num
  rw [h8, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  norm_num

/-! ## `biomass.eemt_power_law` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem biomassPowerLaw_real' (E : ℝ) :
    biomassPowerLaw E = 0.032 * E ^ (3.22 : ℝ) := rfl

/-- Bridge 2 (the literals are already Mathlib decimals). -/
@[eemt_bridge] theorem biomassPowerLaw_real (E : ℝ) :
    biomassPowerLaw E = 0.032 * E ^ (3.22 : ℝ) := biomassPowerLaw_real' E

/-- W: for `EEMT ≥ 0` the `rpow` base is non-negative and `B ≥ 0`; `B(0) = 0`. -/
theorem biomassPowerLaw_wellDefined :
    (∀ E : ℝ, 0 ≤ E → 0 ≤ biomassPowerLaw E) ∧ biomassPowerLaw (0 : ℝ) = 0 := by
  refine ⟨fun E hE => ?_, ?_⟩
  · rw [biomassPowerLaw_real]; positivity
  · rw [biomassPowerLaw_real, Real.zero_rpow (by norm_num)]; ring

/-- M: strictly increasing on `[0, ∞)`. -/
theorem biomassPowerLaw_strictMonoOn : StrictMonoOn (biomassPowerLaw : ℝ → ℝ) (Ici 0) := by
  intro a ha b _ hab
  simp only [biomassPowerLaw_real]
  have := Real.rpow_lt_rpow (show (0 : ℝ) ≤ a from ha) hab (by norm_num : (0 : ℝ) < 3.22)
  linarith

private theorem e322 : (3.22 : ℝ) = ((161 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num

/-- L: `195 < B(15) < 197` Mg ha⁻¹. -/
theorem biomassPowerLaw_15 : 195 < biomassPowerLaw (15 : ℝ) ∧ biomassPowerLaw (15 : ℝ) < 197 := by
  rw [biomassPowerLaw_real, e322]
  constructor
  · have := lt_rpow_natDiv (x := 15) (y := 195 / 0.032) (p := 161) (q := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have := rpow_natDiv_lt (x := 15) (y := 197 / 0.032) (p := 161) (q := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- L: `1015 < B(25) < 1016` Mg ha⁻¹. -/
theorem biomassPowerLaw_25 :
    1015 < biomassPowerLaw (25 : ℝ) ∧ biomassPowerLaw (25 : ℝ) < 1016 := by
  rw [biomassPowerLaw_real, e322]
  constructor
  · have := lt_rpow_natDiv (x := 25) (y := 1015 / 0.032) (p := 161) (q := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have := rpow_natDiv_lt (x := 25) (y := 1016 / 0.032) (p := 161) (q := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- L: `2999 < B(35) < 3000` Mg ha⁻¹. -/
theorem biomassPowerLaw_35 :
    2999 < biomassPowerLaw (35 : ℝ) ∧ biomassPowerLaw (35 : ℝ) < 3000 := by
  rw [biomassPowerLaw_real, e322]
  constructor
  · have := lt_rpow_natDiv (x := 35) (y := 2999 / 0.032) (p := 161) (q := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have := rpow_natDiv_lt (x := 35) (y := 3000 / 0.032) (p := 161) (q := 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- L: doubling EEMT multiplies `B` by `2^3.22`, which lies in (9.3, 9.4). -/
theorem biomassPowerLaw_double {E : ℝ} (hE : 0 ≤ E) :
    biomassPowerLaw (2 * E) = (2 : ℝ) ^ (3.22 : ℝ) * biomassPowerLaw E ∧
      9.3 < (2 : ℝ) ^ (3.22 : ℝ) ∧ (2 : ℝ) ^ (3.22 : ℝ) < 9.4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [biomassPowerLaw_real]
    rw [Real.mul_rpow (by norm_num) hE]; ring
  · rw [e322]
    exact lt_rpow_natDiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [e322]
    exact rpow_natDiv_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- B: no global upper bound: for every `M` there is an `EEMT ≥ 0` with `B(EEMT) > M` (the
validity range must be enforced by the caller). -/
theorem biomassPowerLaw_unbounded (M : ℝ) : ∃ E : ℝ, 0 ≤ E ∧ M < biomassPowerLaw E := by
  have ht : Tendsto (fun E : ℝ => biomassPowerLaw E) atTop atTop := by
    simp only [biomassPowerLaw_real]
    exact (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by norm_num)
  obtain ⟨E, hE⟩ := (ht.eventually (eventually_gt_atTop M)).and (eventually_ge_atTop 0)
    |>.exists
  exact ⟨E, hE.2, hE.1⟩

end EEMT.Biomass
