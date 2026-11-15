-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Lemmas
/-!
# `water.aridity_index`, `water.budyko_fu_ratio`, `water.aet_budyko`, `water.aet_frozen_guard`

Kernels in `EEMTKernel.Water` (SDR-014 A, SDR-052 A). What is proved here is a property of the
formulas over ℝ: it does not show that the Budyko curve with `ω = 2.63` describes a catchment, nor
that the Float evaluation stays within any bound of the real value.

Float/ℝ differences: `aridity E 0` is `±inf` or `NaN` in Float and `0` over ℝ (`x / 0 = 0`);
`budykoRatio φ ω` for `φ < 0` is `NaN` in Float and a junk value over ℝ (`Real.rpow` of a negative
base). Both points are outside the declared domains and the reference vectors.

The two former `sorry` sites of the v4.16.0 project, `budykoRatio_le_one` and
`budykoRatio_nonneg`, are `budykoRatio_le_one` and `budykoRatio_nonneg` below.
-/
namespace EEMT
open Real Filter Topology

/-! ## Aridity index -/

/-- W: on `PPT > 0` the division is a true division and the index is non-negative for
`PET ≥ 0`. -/
theorem aridity_wellDefined {E P : ℝ} (hP : 0 < P) (hE : 0 ≤ E) :
    aridity E P * P = E ∧ 0 ≤ aridity E P := by
  rw [aridity_real']
  exact ⟨div_mul_cancel₀ E hP.ne', div_nonneg hE hP.le⟩

/-- U: homogeneous of degree 0 (same value in mm, m or kg m⁻², and for any common period). -/
theorem aridity_homogeneous {E P c : ℝ} (hc : c ≠ 0) : aridity (c * E) (c * P) = aridity E P := by
  simp only [aridity_real']
  exact mul_div_mul_left E P hc

/-- M: strictly increasing in PET for `PPT > 0`. -/
theorem aridity_strictMono_pet {P : ℝ} (hP : 0 < P) : StrictMono fun E : ℝ => aridity E P := by
  intro a b h
  simp only [aridity_real']
  exact div_lt_div_of_pos_right h hP

/-- M: strictly decreasing in PPT on `(0, ∞)` for `PET > 0`. -/
theorem aridity_strictAntiOn_ppt {E : ℝ} (hE : 0 < E) :
    StrictAntiOn (fun P : ℝ => aridity E P) (Set.Ioi 0) := by
  intro a ha b _ h
  simp only [aridity_real']
  exact div_lt_div_of_pos_left hE ha h

/-! ## Budyko (Fu) curve -/

@[eemt_helper] theorem budykoRatio_eq_norm {φ ω : ℝ} :
    budykoRatio φ ω = 1 + φ - ((1 : ℝ) ^ ω + φ ^ ω) ^ (1 / ω) := by
  rw [budykoRatio_real, Real.one_rpow]

/-- W: for `φ ≥ 0`, `ω > 0` both real powers have a non-negative base (`φ ≥ 0` and
`1 + φ^ω ≥ 1`), so no totalisation point of `Real.rpow` is hit. -/
theorem budykoRatio_wellDefined {φ ω : ℝ} (hφ : 0 ≤ φ) :
    0 ≤ φ ^ ω ∧ 1 ≤ 1 + φ ^ ω := by
  have := Real.rpow_nonneg hφ ω
  exact ⟨this, by linarith⟩

/-- B (former sorry `budykoRatio_nonneg`): `0 ≤ F_ω(φ)` for `φ ≥ 0`, `ω ≥ 1`. -/
theorem budykoRatio_nonneg {φ ω : ℝ} (hφ : 0 ≤ φ) (hω : 1 ≤ ω) : 0 ≤ budykoRatio φ ω := by
  rw [budykoRatio_eq_norm]
  linarith [Water.norm2_le_add zero_le_one hφ hω]

/-- B (former sorry `budykoRatio_le_one`): `F_ω(φ) ≤ 1` for `φ ≥ 0`, `ω > 0`. -/
theorem budykoRatio_le_one {φ ω : ℝ} (hφ : 0 ≤ φ) (hω : 0 < ω) : budykoRatio φ ω ≤ 1 := by
  rw [budykoRatio_eq_norm]
  linarith [Water.le_norm2_right zero_le_one hφ hω]

/-- B: `F_ω(φ) ≤ φ` (AET ≤ PET) for `φ ≥ 0`, `ω > 0`. -/
theorem budykoRatio_le_self {φ ω : ℝ} (hφ : 0 ≤ φ) (hω : 0 < ω) : budykoRatio φ ω ≤ φ := by
  rw [budykoRatio_eq_norm]
  linarith [Water.le_norm2_left zero_le_one hφ hω]

/-- B: all three bounds together, `0 ≤ F_ω(φ) ≤ min 1 φ`. -/
theorem budykoRatio_bounds {φ ω : ℝ} (hφ : 0 ≤ φ) (hω : 1 ≤ ω) :
    0 ≤ budykoRatio φ ω ∧ budykoRatio φ ω ≤ 1 ∧ budykoRatio φ ω ≤ φ :=
  ⟨budykoRatio_nonneg hφ hω, budykoRatio_le_one hφ (by linarith),
    budykoRatio_le_self hφ (by linarith)⟩

/-- B, strict upper bounds: for `φ > 0`, `ω > 0`: `F_ω(φ) < 1` and `F_ω(φ) < φ`. -/
theorem budykoRatio_lt_one_and_lt_self {φ ω : ℝ} (hφ : 0 < φ) (hω : 0 < ω) :
    budykoRatio φ ω < 1 ∧ budykoRatio φ ω < φ := by
  rw [budykoRatio_real]
  have hp : 0 < φ ^ ω := Real.rpow_pos_of_pos hφ ω
  have hinv : 0 < 1 / ω := by positivity
  constructor
  · have : (φ ^ ω) ^ (1 / ω) < (1 + φ ^ ω) ^ (1 / ω) :=
      Real.rpow_lt_rpow hp.le (by linarith) hinv
    rw [Water.rpow_inv_rpow' hφ.le hω.ne'] at this; linarith
  · have : (1 : ℝ) ^ (1 / ω) < (1 + φ ^ ω) ^ (1 / ω) :=
      Real.rpow_lt_rpow zero_le_one (by linarith) hinv
    rw [Real.one_rpow] at this; linarith

/-- B: the lower bound fails for `ω < 1`: witness `ω = 1/2`, `φ = 1` gives `-2`. -/
theorem budykoRatio_half_one : budykoRatio (1 : ℝ) (1 / 2) = -2 := by
  rw [budykoRatio_real, Real.one_rpow]
  norm_num

/-- L: `F_ω(0) = 0` for `ω ≠ 0`. -/
theorem budykoRatio_zero {ω : ℝ} (hω : ω ≠ 0) : budykoRatio (0 : ℝ) ω = 0 := by
  rw [budykoRatio_real, Real.zero_rpow hω]; norm_num

/-- L: `F_1 ≡ 0` (for every real `φ`). -/
theorem budykoRatio_omega_one (φ : ℝ) : budykoRatio φ 1 = 0 := by
  rw [budykoRatio_real]; norm_num

/-- L: `F_ω(1) = 2 − 2^(1/ω)`. -/
theorem budykoRatio_one (ω : ℝ) : budykoRatio (1 : ℝ) ω = 2 - 2 ^ (1 / ω) := by
  rw [budykoRatio_real, Real.one_rpow]; norm_num

/-- The derivative of `F_ω` on `φ > 0`. -/
theorem budykoRatio_hasDerivAt {φ ω : ℝ} (hφ : 0 < φ) :
    HasDerivAt (fun x : ℝ => budykoRatio x ω)
      (1 - ω * φ ^ (ω - 1) * (1 / ω) * (1 + φ ^ ω) ^ (1 / ω - 1)) φ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ ω) (ω * φ ^ (ω - 1)) φ :=
    Real.hasDerivAt_rpow_const (Or.inl hφ.ne')
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ ω) (ω * φ ^ (ω - 1)) φ := by
    simpa using h1.const_add 1
  have hpos : 0 < 1 + φ ^ ω := by positivity
  have h3 := h2.rpow_const (p := 1 / ω) (Or.inl hpos.ne')
  have h4 := ((hasDerivAt_id φ).const_add 1).sub h3
  have e : (fun x : ℝ => budykoRatio x ω) = fun x => 1 + id x - (1 + x ^ ω) ^ (1 / ω) := by
    funext x; rw [budykoRatio_real]; rfl
  rw [e]; exact h4

/-- M: `F_ω` is strictly increasing on `[0, ∞)` for `ω > 1`. -/
theorem budykoRatio_strictMonoOn {ω : ℝ} (hω : 1 < ω) :
    StrictMonoOn (fun φ : ℝ => budykoRatio φ ω) (Set.Ici 0) := by
  have hω0 : 0 < ω := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · have hc : ContinuousOn (fun x : ℝ => 1 + x - (1 + x ^ ω) ^ (1 / ω)) (Set.Ici 0) := by
      apply ContinuousOn.sub (by fun_prop)
      apply ContinuousOn.rpow_const
      · exact continuousOn_const.add (ContinuousOn.rpow_const continuousOn_id
          (fun x _ => Or.inr hω0.le))
      · intro x hx
        left
        have := Real.rpow_nonneg (Set.mem_Ici.mp hx) ω
        positivity
    refine hc.congr fun x _ => ?_
    exact budykoRatio_real x ω
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(budykoRatio_hasDerivAt hx0).deriv]
    have hxp : 0 < x ^ ω := Real.rpow_pos_of_pos hx0 ω
    have hneg : 1 / ω - 1 < 0 := by
      rw [sub_neg, div_lt_one hω0]; exact hω
    have hlt : (1 + x ^ ω) ^ (1 / ω - 1) < (x ^ ω) ^ (1 / ω - 1) :=
      Real.rpow_lt_rpow_of_neg hxp (by linarith) hneg
    have hpow : (x ^ ω) ^ (1 / ω - 1) = x ^ (1 - ω) := by
      rw [← Real.rpow_mul hx0.le]; congr 1; field_simp
    have hone : x ^ (ω - 1) * x ^ (1 - ω) = 1 := by
      rw [← Real.rpow_add hx0]; norm_num
    have hxm : 0 < x ^ (ω - 1) := Real.rpow_pos_of_pos hx0 _
    have : x ^ (ω - 1) * (1 + x ^ ω) ^ (1 / ω - 1) < 1 := by
      calc x ^ (ω - 1) * (1 + x ^ ω) ^ (1 / ω - 1) < x ^ (ω - 1) * (x ^ ω) ^ (1 / ω - 1) :=
            mul_lt_mul_of_pos_left hlt hxm
        _ = 1 := by rw [hpow, hone]
    have e : ω * x ^ (ω - 1) * (1 / ω) * (1 + x ^ ω) ^ (1 / ω - 1) =
        x ^ (ω - 1) * (1 + x ^ ω) ^ (1 / ω - 1) := by
      field_simp
    rw [e]; linarith

/-- B, strict lower bound: `0 < F_ω(φ)` for `φ > 0`, `ω > 1`. -/
theorem budykoRatio_pos {φ ω : ℝ} (hφ : 0 < φ) (hω : 1 < ω) : 0 < budykoRatio φ ω := by
  have h := budykoRatio_strictMonoOn hω (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hφ.le) hφ
  simp only at h
  rwa [budykoRatio_zero (by linarith)] at h

/-- M (stretch, closed): `F_ω(φ)` is non-decreasing in `ω ≥ 1` (p-norms decrease in `p`). -/
theorem budykoRatio_mono_omega {φ w₁ w₂ : ℝ} (hφ : 0 ≤ φ) (h1 : 1 ≤ w₁) (h12 : w₁ ≤ w₂) :
    budykoRatio φ w₁ ≤ budykoRatio φ w₂ := by
  rw [budykoRatio_eq_norm, budykoRatio_eq_norm]
  have := Real.rpow_add_rpow_le (a := 1) (b := φ) zero_le_one hφ (by linarith) h12
  linarith

/-- Corollary: the docs constant `2.6` gives a ratio no larger than the paper's `2.63`. -/
theorem budykoRatio_26_le_263 {φ : ℝ} (hφ : 0 ≤ φ) :
    budykoRatio φ (2.6 : ℝ) ≤ budykoRatio φ (2.63 : ℝ) :=
  budykoRatio_mono_omega hφ (by norm_num) (by norm_num)

/-- L (stretch, closed): `F_ω(φ) → 1` as `φ → ∞` for `ω > 1` (the water limit). -/
theorem budykoRatio_tendsto_one {ω : ℝ} (hω : 1 < ω) :
    Tendsto (fun φ : ℝ => budykoRatio φ ω) atTop (𝓝 1) := by
  have hω0 : 0 < ω := by linarith
  -- 0 ≤ 1 - F_ω(φ) ≤ φ^(1-ω)/ω for φ ≥ 1
  have hupper : ∀ φ : ℝ, 1 ≤ φ → 1 - budykoRatio φ ω ≤ φ ^ (1 - ω) / ω := by
    intro φ hφ
    have hφ0 : 0 < φ := by linarith
    have hs : 0 ≤ φ ^ (-ω) := Real.rpow_nonneg hφ0.le _
    have hsplit : 1 + φ ^ ω = φ ^ ω * (1 + φ ^ (-ω)) := by
      rw [mul_add, mul_one, ← Real.rpow_add hφ0]; simp [add_comm]
    have hroot : (1 + φ ^ ω) ^ (1 / ω) = φ * (1 + φ ^ (-ω)) ^ (1 / ω) := by
      rw [hsplit, Real.mul_rpow (Real.rpow_nonneg hφ0.le _) (by linarith),
        Water.rpow_inv_rpow' hφ0.le hω0.ne']
    have hb : (1 + φ ^ (-ω)) ^ (1 / ω) ≤ 1 + 1 / ω * φ ^ (-ω) :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by positivity)
        (by rw [div_le_one hω0]; linarith)
    have hprod : φ * φ ^ (-ω) = φ ^ (1 - ω) := by
      rw [show (1 - ω) = 1 + (-ω) by ring, Real.rpow_add hφ0, Real.rpow_one]
    rw [budykoRatio_real, hroot]
    have : φ * (1 + φ ^ (-ω)) ^ (1 / ω) ≤ φ * (1 + 1 / ω * φ ^ (-ω)) :=
      mul_le_mul_of_nonneg_left hb hφ0.le
    have e : φ * (1 + 1 / ω * φ ^ (-ω)) = φ + φ ^ (1 - ω) / ω := by
      rw [← hprod]; field_simp
    linarith
  have hlower : ∀ φ : ℝ, 0 ≤ φ → 0 ≤ 1 - budykoRatio φ ω := fun φ hφ => by
    linarith [budykoRatio_le_one hφ hω0]
  have hlim : Tendsto (fun φ : ℝ => φ ^ (1 - ω) / ω) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := ω - 1) (by linarith)).div_const ω
    simp only [zero_div] at this
    refine this.congr fun φ => ?_
    rw [neg_sub]
  have hsq : Tendsto (fun φ : ℝ => 1 - budykoRatio φ ω) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.eventually_atTop.mpr ⟨0, fun φ hφ => hlower φ hφ⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun φ hφ => hupper φ hφ⟩)
  have := hsq.const_sub 1
  simpa using this

/-- E: the kernel at `ω = 2.63` is the expression reemt.sh:194 evaluates
(`1+(PET_topo/prcp)-(1+(PET_topo/prcp)^2.63)^(1/2.63)`), transcribed separately as
`Legacy.Reemt.budykoInline`; the same expression is VZJ Eq. 8. -/
theorem budykoRatio_eq_reemt (φ : ℝ) : budykoRatio φ 2.63 = Legacy.Reemt.budykoInline φ := by
  rw [budykoRatio_real, Legacy.Reemt.budykoInline_real]; norm_num

/-- X: the docs constant `ω = 2.6` differs from `2.63` by more than `0.003` at `φ = 1`:
`F_2.63(1) − F_2.6(1) = 2^(1/2.6) − 2^(1/2.63) > 0.003`. -/
theorem budykoRatio_263_sub_26 :
    budykoRatio (1 : ℝ) 2.63 - budykoRatio 1 2.6 = 2 ^ (1 / (2.6 : ℝ)) - 2 ^ (1 / (2.63 : ℝ)) ∧
      (0.003 : ℝ) < 2 ^ (1 / (2.6 : ℝ)) - 2 ^ (1 / (2.63 : ℝ)) := by
  refine ⟨by rw [budykoRatio_one, budykoRatio_one]; ring, ?_⟩
  set a : ℝ := 1 / 2.63
  set d : ℝ := 1 / 2.6 - 1 / 2.63
  have hd : d = 15 / 3419 := by simp only [d]; norm_num
  have hsplit : (2 : ℝ) ^ (1 / (2.6 : ℝ)) = 2 ^ a * 2 ^ d := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; simp only [a, d]; ring
  have ha : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) (by simp only [a]; norm_num)
  clear_value a d
  have hexp : 1 + d * Real.log 2 ≤ (2 : ℝ) ^ d := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (Real.log 2 * d), mul_comm d (Real.log 2)]
  have hlog : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hdl : (3 / 1000 : ℝ) < d * Real.log 2 := by rw [hd]; nlinarith
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2d)
  rw [hsplit, show (0.003 : ℝ) = 3 / 1000 by norm_num]
  nlinarith

/-! ## Budyko AET -/

/-- E: closed form. For `P ≥ 0`, `E ≥ 0`, `ω > 0`:
`aetBudykoW P E ω = P + E − (P^ω + E^ω)^(1/ω)`; at `P = 0` the guard branch (`0`) is the value of
the closed form. -/
theorem aetBudykoW_closed {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 0 < ω) :
    aetBudykoW P E ω = P + E - (P ^ ω + E ^ ω) ^ (1 / ω) := by
  rw [aetBudykoW_real]
  split_ifs with h
  · have : P = 0 := le_antisymm h hP
    subst this
    rw [Water.norm2_zero_left hE hω]; ring
  · have hP0 : 0 < P := lt_of_not_ge h
    rw [budykoRatio_real, mul_sub, mul_add, mul_one, mul_div_cancel₀ E hP0.ne',
      Water.mul_norm2_div hP0 hE hω]

/-- E: the closed form for `P > 0` (as stated in the registry). -/
theorem aetBudykoW_eq_closed {P E ω : ℝ} (hP : 0 < P) (hE : 0 ≤ E) (hω : 0 < ω) :
    P * budykoRatio (E / P) ω = P + E - (P ^ ω + E ^ ω) ^ (1 / ω) := by
  rw [← aetBudykoW_closed hP.le hE hω, aetBudykoW_real, ite_eq_right (not_le.mpr hP)]

/-- W: on `P ≤ 0` no division is evaluated; on `P > 0`, `E ≥ 0` the ratio argument is a true
quotient and non-negative, so `budykoRatio` is evaluated inside its domain. -/
theorem aetBudykoW_wellDefined {P E ω : ℝ} :
    (P ≤ 0 → aetBudykoW P E ω = 0) ∧
      (0 < P → 0 ≤ E → 0 ≤ E / P ∧ E / P * P = E ∧
        aetBudykoW P E ω = P * budykoRatio (E / P) ω) := by
  refine ⟨fun h => by rw [aetBudykoW_real, ite_eq_left h], fun hP hE => ?_⟩
  exact ⟨div_nonneg hE hP.le, div_mul_cancel₀ E hP.ne', by
    rw [aetBudykoW_real, ite_eq_right (not_le.mpr hP)]⟩

/-- W2 (the precondition `PET ≥ 0` is met by the published PET; the pet family owns the PET
kernel): for `Δ > 0`, `γ > 0`, `λ > 0`, `ρ_a c_p ≥ 0`, `r_a > 0`, `e_s ≥ 0`, `0 ≤ RH ≤ 1` and any
real `R_n`, supp. p.2 Eq. 2 with the p.3 clamp on `R_n` and `e_a = RH · e_s` is `≥ 0`. -/
theorem petPm_nonneg {Δ γ lam rhoCp ra es RH Rn : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ) (hl : 0 < lam)
    (hr : 0 ≤ rhoCp) (hra : 0 < ra) (hes : 0 ≤ es) (hRH1 : RH ≤ 1) :
    0 ≤ (Δ * max 0 Rn + rhoCp * (es - RH * es) / ra) / (lam * (Δ + γ)) := by
  have h1 : 0 ≤ es - RH * es := by nlinarith
  have h2 : 0 ≤ max 0 Rn := le_max_left _ _
  positivity

@[eemt_helper] theorem aetBudyko_eq_W (P E : ℝ) : aetBudyko P E = aetBudykoW P E (2.63 : ℝ) := rfl

/-- B: `0 ≤ AET ≤ min P E` for `P, E ≥ 0`, `ω ≥ 1`. -/
theorem aetBudykoW_bounds {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 1 ≤ ω) :
    0 ≤ aetBudykoW P E ω ∧ aetBudykoW P E ω ≤ min P E := by
  have hω0 : 0 < ω := by linarith
  rw [aetBudykoW_closed hP hE hω0]
  refine ⟨by linarith [Water.norm2_le_add hP hE hω], le_min ?_ ?_⟩
  · linarith [Water.le_norm2_right hP hE hω0]
  · linarith [Water.le_norm2_left hP hE hω0]

theorem aetBudyko_bounds {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ aetBudyko P E ∧ aetBudyko P E ≤ min P E :=
  aetBudykoW_bounds hP hE (by norm_num)

/-- L: `AET(P, 0) = 0` and `AET(0, E) = 0`; the guard at `P = 0` adds no jump:
`|AET(P, E) − AET(0, E)| ≤ P`. -/
theorem aetBudykoW_zero_and_continuity {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 1 ≤ ω) :
    aetBudykoW P 0 ω = 0 ∧ aetBudykoW 0 E ω = 0 ∧
      |aetBudykoW P E ω - aetBudykoW 0 E ω| ≤ P := by
  have hω0 : 0 < ω := by linarith
  have h0 : aetBudykoW 0 E ω = 0 := by rw [aetBudykoW_real, ite_eq_left le_rfl]
  refine ⟨?_, h0, ?_⟩
  · rw [aetBudykoW_closed hP le_rfl hω0, Water.norm2_zero_right hP hω0]; ring
  · rw [h0, sub_zero, abs_of_nonneg (aetBudykoW_bounds hP hE hω).1]
    exact (aetBudykoW_bounds hP hE hω).2.trans (min_le_left _ _)

/-- L: symmetry, `AET(P, E) = AET(E, P)` for `P, E ≥ 0`. -/
theorem aetBudykoW_symm {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 0 < ω) :
    aetBudykoW P E ω = aetBudykoW E P ω := by
  rw [aetBudykoW_closed hP hE hω, aetBudykoW_closed hE hP hω]; ring_nf

/-- M: non-decreasing in `E` for fixed `P ≥ 0` (`ω ≥ 1`). -/
theorem aetBudykoW_mono_pet {P E E' ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hEE : E ≤ E')
    (hω : 1 ≤ ω) : aetBudykoW P E ω ≤ aetBudykoW P E' ω := by
  have hω0 : 0 < ω := by linarith
  have hE' : 0 ≤ E' := hE.trans hEE
  rw [aetBudykoW_closed hP hE hω0, aetBudykoW_closed hP hE' hω0]
  have h := Water.norm2_add_le (a := P) (b := E) (c := 0) (d := E' - E) hP hE le_rfl
    (by linarith) hω
  rw [add_zero, add_sub_cancel, Water.norm2_zero_left (by linarith) hω0] at h
  linarith

/-- M: non-decreasing in `P` for fixed `E ≥ 0` (`ω ≥ 1`). -/
theorem aetBudykoW_mono_ppt {P P' E ω : ℝ} (hP : 0 ≤ P) (hPP : P ≤ P') (hE : 0 ≤ E)
    (hω : 1 ≤ ω) : aetBudykoW P E ω ≤ aetBudykoW P' E ω := by
  have hω0 : 0 < ω := by linarith
  rw [aetBudykoW_symm hP hE hω0, aetBudykoW_symm (hP.trans hPP) hE hω0]
  exact aetBudykoW_mono_pet hE hP hPP hω

/-- M: strictly increasing in `E ≥ 0` for `P > 0`, `ω > 1`. -/
theorem aetBudykoW_strictMonoOn_pet {P ω : ℝ} (hP : 0 < P) (hω : 1 < ω) :
    StrictMonoOn (fun E : ℝ => aetBudykoW P E ω) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [aetBudykoW_real, ite_eq_right (not_le.mpr hP)]
  apply mul_lt_mul_of_pos_left _ hP
  exact budykoRatio_strictMonoOn hω (Set.mem_Ici.mpr (div_nonneg ha hP.le))
    (Set.mem_Ici.mpr (div_nonneg hb hP.le)) (div_lt_div_of_pos_right hab hP)

/-- U: homogeneous of degree 1: `AET(cP, cE) = c · AET(P, E)` for `c ≥ 0` (any depth unit, any
common period length). -/
theorem aetBudykoW_homogeneous {P E c ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hω : 0 < ω) : aetBudykoW (c * P) (c * E) ω = c * aetBudykoW P E ω := by
  rw [aetBudykoW_closed (mul_nonneg hc hP) (mul_nonneg hc hE) hω, aetBudykoW_closed hP hE hω,
    Water.norm2_smul hP hE hc hω]; ring

/-- X (SDR-015, Minkowski): applying the curve per sub-period never gives more AET than applying
it to the period totals: `AET(P₁,E₁) + AET(P₂,E₂) ≤ AET(P₁+P₂, E₁+E₂)` (`ω ≥ 1`). -/
theorem aetBudykoW_superadditive {P₁ E₁ P₂ E₂ ω : ℝ} (h1 : 0 ≤ P₁) (h2 : 0 ≤ E₁) (h3 : 0 ≤ P₂)
    (h4 : 0 ≤ E₂) (hω : 1 ≤ ω) :
    aetBudykoW P₁ E₁ ω + aetBudykoW P₂ E₂ ω ≤ aetBudykoW (P₁ + P₂) (E₁ + E₂) ω := by
  have hω0 : 0 < ω := by linarith
  rw [aetBudykoW_closed h1 h2 hω0, aetBudykoW_closed h3 h4 hω0,
    aetBudykoW_closed (add_nonneg h1 h3) (add_nonneg h2 h4) hω0]
  linarith [Water.norm2_add_le h1 h2 h3 h4 hω]

/-- X (SDR-015): equality when the sub-period pairs are proportional. -/
theorem aetBudykoW_additive_of_proportional {P E c ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hω : 0 < ω) :
    aetBudykoW P E ω + aetBudykoW (c * P) (c * E) ω = aetBudykoW (P + c * P) (E + c * E) ω := by
  rw [show P + c * P = (1 + c) * P by ring, show E + c * E = (1 + c) * E by ring,
    aetBudykoW_homogeneous hP hE hc hω, aetBudykoW_homogeneous hP hE (by linarith) hω]; ring

/-- X (SDR-015): the inequality is strict in general, so daily and monthly evaluation are not
equivalent: one wet day without demand and one dry day with demand give no AET, the month gives
`2 − 2^(1/2.63) > 0`. -/
theorem aetBudyko_daily_ne_monthly :
    aetBudyko (1 : ℝ) 0 + aetBudyko 0 1 = 0 ∧ 0 < aetBudyko (1 + 0 : ℝ) (0 + 1) := by
  have hω : (0 : ℝ) < 2.63 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [aetBudyko_eq_W, aetBudyko_eq_W,
      (aetBudykoW_zero_and_continuity zero_le_one le_rfl (by norm_num)).1,
      (aetBudykoW_zero_and_continuity le_rfl zero_le_one (by norm_num)).2.1]; ring
  · rw [aetBudyko_eq_W, aetBudykoW_real, ite_eq_right (by norm_num)]
    norm_num
    exact budykoRatio_pos one_pos (by norm_num)

/-- X: the legacy Python AET (`prcp_safe = max(prcp, 1e-10)`, no temperature gate) agrees with the
kernel for `P ≥ 1e-10` and for `P ≤ 0`; on `0 < P < 1e-10` both lie in `[0, P]`, so they differ by
less than `1e-10` (`E ≥ 0`). -/
@[eemt_divergence] theorem legacyPython_aetBudyko_agree {P E : ℝ} (hE : 0 ≤ E) :
    ((1 / 10000000000 : ℝ) ≤ P → Legacy.Python.aetBudyko P E = aetBudyko P E) ∧
      (P ≤ 0 → Legacy.Python.aetBudyko P E = aetBudyko P E) ∧
      (0 < P → P < 1 / 10000000000 →
        |Legacy.Python.aetBudyko P E - aetBudyko P E| < 1 / 10000000000) := by
  have hω : (1 : ℝ) ≤ 263 / 100 := by norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h0 h1 => ?_⟩
  · have hP : 0 < P := lt_of_lt_of_le (by norm_num) h
    rw [Legacy.Python.aetBudyko_real, Legacy.Python.petRatio_real, ite_eq_left hP,
      max_eq_left h, aetBudyko_real, aetBudykoW_real, ite_eq_right (not_le.mpr hP)]
  · rw [Legacy.Python.aetBudyko_real, Legacy.Python.petRatio_real, ite_eq_right (not_lt.mpr h),
      budykoRatio_zero (by norm_num), mul_zero, aetBudyko_real, aetBudykoW_real, ite_eq_left h]
  · have hm : max P (1 / 10000000000) = 1 / 10000000000 := max_eq_right h1.le
    have hr0 : 0 ≤ E / max P (1 / 10000000000) := by rw [hm]; positivity
    have hL0 : 0 ≤ P * budykoRatio (E / max P (1 / 10000000000)) (263 / 100) :=
      mul_nonneg h0.le (budykoRatio_nonneg hr0 hω)
    have hL1 : P * budykoRatio (E / max P (1 / 10000000000)) (263 / 100) ≤ P := by
      have := budykoRatio_le_one hr0 (by norm_num : (0 : ℝ) < 263 / 100)
      nlinarith
    have hK := aetBudykoW_bounds h0.le hE hω
    rw [Legacy.Python.aetBudyko_real, Legacy.Python.petRatio_real, ite_eq_left h0, aetBudyko_real]
    rw [abs_lt]
    constructor <;> nlinarith [min_le_left P E]

/-! ## Temperature gate (implementation rule) -/

/-- B: `0 ≤ gate(T, AET) ≤ AET` for `AET ≥ 0`. -/
theorem aetGated_bounds {T A : ℝ} (hA : 0 ≤ A) : 0 ≤ aetGated T A ∧ aetGated T A ≤ A := by
  rw [aetGated_real]; split_ifs <;> constructor <;> linarith

/-- L: `T ≤ 0 → 0`, `T > 0 → AET`. The gate jumps by `AET` at `T = 0`: it is not continuous
there for `AET ≠ 0`, and no continuity is claimed. -/
theorem aetGated_cases (T A : ℝ) :
    (T ≤ 0 → aetGated T A = 0) ∧ (0 < T → aetGated T A = A) := by
  rw [aetGated_real]
  exact ⟨fun h => ite_eq_right (not_lt.mpr h), fun h => ite_eq_left h⟩

/-- X: the gate is unobservable in `E_PPT`, which is gated by the same condition
(reemt.sh:215). -/
theorem aetGated_unobservable_eppt (T P A a c : ℝ) :
    (if 0 < P ∧ 0 < T then a * (P - aetGated T A) * c * T else 0) =
      (if 0 < P ∧ 0 < T then a * (P - A) * c * T else 0) := by
  split_ifs with h
  · rw [(aetGated_cases T A).2 h.2]
  · rfl

/-- X (SDR-068): with the approved freezing rule on PET (`PET = 0` for `T ≤ 0`, applied to the same
temperature), the gate is redundant: AET of a frozen period is already `0`. -/
theorem aetGated_redundant_sdr068 {T P E : ℝ} (hP : 0 ≤ P) :
    aetGated T (aetBudyko P (if T ≤ 0 then 0 else E)) = aetBudyko P (if T ≤ 0 then 0 else E) := by
  rw [aetGated_real]
  by_cases hT : 0 < T
  · rw [ite_eq_left hT]
  · rw [ite_eq_right hT, ite_eq_left (not_lt.mp hT), aetBudyko_eq_W,
      (aetBudykoW_zero_and_continuity hP le_rfl (by norm_num : (1 : ℝ) ≤ 2.63)).1]

end EEMT
