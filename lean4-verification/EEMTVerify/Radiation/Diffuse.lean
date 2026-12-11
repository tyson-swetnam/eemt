-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Beam
/-!
# Diffuse irradiance on a horizontal surface, global horizontal, beam clearness

Kernels in `EEMTKernel.Radiation` (Hofierka & Suri 2002 Eq. 21-24; GRASS 8.5.0 `rsunlib.c`
`drad`). The Linke turbidity domain of the registry rows is `[1, 8]`; the default is 1.9
(SDR-069 A).
-/
namespace EEMT.Radiation
open Real

/-! ## Diffuse transmission function (`radiation.diffuse_transmission`) -/

@[eemt_bridge] theorem diffuseTransmission_real' (t : ℝ) :
    diffuseTransmission t = -0.015843 + t * (0.030543 + 0.0003797 * t) := rfl

@[eemt_bridge] theorem diffuseTransmission_real (t : ℝ) :
    diffuseTransmission t = 0.0003797 * t ^ 2 + 0.030543 * t - 0.015843 := by
  rw [diffuseTransmission_real']; ring

/-- B: for `T_LK ≥ 1`, `Tn ≥ Tn(1) = 0.0150797 > 0`; on `[1, 8]`, `Tn ≤ Tn(8) = 0.2528018`. -/
theorem diffuseTransmission_bounds {t : ℝ} (h1 : 1 ≤ t) :
    0.0150797 ≤ diffuseTransmission t ∧ 0 < diffuseTransmission t ∧
      (t ≤ 8 → diffuseTransmission t ≤ 0.2528018) := by
  rw [diffuseTransmission_real']
  refine ⟨by nlinarith, by nlinarith, fun h8 => by nlinarith⟩

theorem diffuseTransmission_pos {t : ℝ} (h1 : 1 ≤ t) : 0 < diffuseTransmission t :=
  (diffuseTransmission_bounds h1).2.1

/-- M: `Tn` is strictly increasing on `[0, ∞)`. -/
theorem diffuseTransmission_strictMonoOn :
    StrictMonoOn (diffuseTransmission : ℝ → ℝ) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [diffuseTransmission_real', diffuseTransmission_real']
  nlinarith [mul_pos (sub_pos.2 hab) (by linarith : (0 : ℝ) < 0.030543 + 0.0003797 * (a + b))]

/-! ## `A₁'`, `A₁`, `A₂`, `A₃` -/

@[eemt_bridge] theorem diffuseA1Raw_real' (t : ℝ) :
    diffuseA1Raw t = 0.26463 + t * (-0.061581 + 0.0031408 * t) := rfl

@[eemt_bridge] theorem diffuseA1Raw_real (t : ℝ) :
    diffuseA1Raw t = 0.0031408 * t ^ 2 - 0.061581 * t + 0.26463 := by
  rw [diffuseA1Raw_real']; ring

/-- M: `A₁'` is strictly decreasing on `[1, 8]`. -/
theorem diffuseA1Raw_strictAntiOn : StrictAntiOn (diffuseA1Raw : ℝ → ℝ) (Set.Icc 1 8) := by
  intro a ⟨ha1, ha8⟩ b ⟨hb1, hb8⟩ hab
  rw [diffuseA1Raw_real', diffuseA1Raw_real']
  nlinarith [mul_pos (sub_pos.2 hab) (by linarith : (0 : ℝ) < 0.061581 - 0.0031408 * (a + b))]

@[eemt_bridge] theorem diffuseA1_real' (t : ℝ) :
    diffuseA1 t = if diffuseA1Raw t * diffuseTransmission t < 0.0022 then 0.0022 / diffuseTransmission t
      else diffuseA1Raw t := rfl

@[eemt_bridge] theorem diffuseA1_real (t : ℝ) :
    diffuseA1 t =
      if (0.26463 + t * (-0.061581 + 0.0031408 * t)) * (-0.015843 + t * (0.030543 + 0.0003797 * t)) < 0.0022
      then 0.0022 / (-0.015843 + t * (0.030543 + 0.0003797 * t))
      else 0.26463 + t * (-0.061581 + 0.0031408 * t) := rfl

/-- The `max` form of `A₁` used by the legacy Lean project
(`EEMTVerify/Solar/DiffuseRadiation.lean:143` in v4.16.0). -/
noncomputable def diffuseA1MaxForm (t : ℝ) : ℝ := max (0.0022 / diffuseTransmission t) (diffuseA1Raw t)

/-- E: where `Tn > 0`, the published `if` form equals the `max` form. -/
theorem diffuseA1_eq_maxForm {t : ℝ} (htn : 0 < diffuseTransmission t) :
    diffuseA1 t = diffuseA1MaxForm t := by
  rw [diffuseA1_real', diffuseA1MaxForm]
  split_ifs with h
  · have : diffuseA1Raw t < 0.0022 / diffuseTransmission t := by rwa [lt_div_iff₀ htn]
    exact (max_eq_left this.le).symm
  · have : 0.0022 / diffuseTransmission t ≤ diffuseA1Raw t := by
      rw [div_le_iff₀ htn]; linarith [not_lt.1 h]
    exact (max_eq_right this).symm

/-- B: on `[1, 8]`, `A₁ Tn ≥ 0.0022` and `A₁ > 0`. -/
theorem diffuseA1_bounds {t : ℝ} (h1 : 1 ≤ t) :
    0.0022 ≤ diffuseA1 t * diffuseTransmission t ∧ 0 < diffuseA1 t := by
  have htn := diffuseTransmission_pos h1
  rw [diffuseA1_real']
  split_ifs with h
  · rw [div_mul_cancel₀ _ htn.ne']
    exact ⟨le_rfl, by positivity⟩
  · have h' := not_lt.1 h
    refine ⟨by linarith, ?_⟩
    by_contra hneg
    have : diffuseA1Raw t * diffuseTransmission t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) htn.le
    linarith

/-- W: for `T_LK ≥ 1`, the divisor `Tn` of the guard branch is non-zero (positive), so the
quotient is a true quotient; the Float clause (no division by a rounded zero) is a vector rule:
vectors keep `T_LK ≥ 1`, far from the root 0.515409 of `Tn`. -/
theorem diffuseA1_wd {t : ℝ} (h1 : 1 ≤ t) :
    diffuseTransmission t ≠ 0 ∧ (0.0022 / diffuseTransmission t) * diffuseTransmission t = 0.0022 := by
  have htn := diffuseTransmission_pos h1
  exact ⟨htn.ne', div_mul_cancel₀ _ htn.ne'⟩

@[eemt_bridge] theorem diffuseA2_real' (t : ℝ) : diffuseA2 t = 2.04020 + t * (0.018945 - 0.011161 * t) := rfl
@[eemt_bridge] theorem diffuseA2_real (t : ℝ) :
    diffuseA2 t = -0.011161 * t ^ 2 + 0.018945 * t + 2.0402 := by
  rw [diffuseA2_real']; ring

/-- B: on `[1, 8]`, `A₂ ≥ A₂(8) = 1.477456 > 0`. -/
theorem diffuseA2_bounds {t : ℝ} (h1 : 1 ≤ t) (h8 : t ≤ 8) : 1.477456 ≤ diffuseA2 t ∧ 0 < diffuseA2 t := by
  rw [diffuseA2_real']
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h8) (by linarith : (0 : ℝ) ≤ t - 1)]

@[eemt_bridge] theorem diffuseA3_real' (t : ℝ) : diffuseA3 t = -1.3025 + t * (0.039231 + 0.0085079 * t) := rfl
@[eemt_bridge] theorem diffuseA3_real (t : ℝ) :
    diffuseA3 t = 0.0085079 * t ^ 2 + 0.039231 * t - 1.3025 := by
  rw [diffuseA3_real']; ring

/-- B: on `[1, 8]`, `A₃ ≤ A₃(8) = -0.4441464 < 0` and `A₂ + A₃ ≥ 0.79322 > 0`. -/
theorem diffuseA3_bounds {t : ℝ} (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    diffuseA3 t ≤ -0.4441464 ∧ diffuseA3 t < 0 ∧ 0.79322 ≤ diffuseA2 t + diffuseA3 t := by
  rw [diffuseA3_real', diffuseA2_real']
  have hbox := mul_nonneg (sub_nonneg.2 h8) (by linarith : (0 : ℝ) ≤ t - 1)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## Diffuse altitude function and diffuse horizontal irradiance -/

@[eemt_bridge] theorem diffuseAltitudeFn_real' (t h : ℝ) :
    diffuseAltitudeFn t h = diffuseA1 t + diffuseA2 t * Real.sin h + diffuseA3 t * Real.sin h * Real.sin h :=
  rfl

@[eemt_bridge] theorem diffuseAltitudeFn_real (t h : ℝ) :
    diffuseAltitudeFn t h = diffuseA1 t + Real.sin h * (diffuseA2 t + diffuseA3 t * Real.sin h) := by
  rw [diffuseAltitudeFn_real']; ring

/-- `A₂ s + A₃ s² ≥ 0` for `s ∈ [0, 1]` on `[1, 8]`. -/
theorem diffuse_poly_nonneg {t s : ℝ} (h1 : 1 ≤ t) (h8 : t ≤ 8) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ s * (diffuseA2 t + diffuseA3 t * s) := by
  obtain ⟨-, h3, h23⟩ := diffuseA3_bounds h1 h8
  have : 0 ≤ diffuseA2 t + diffuseA3 t * s := by nlinarith
  exact mul_nonneg hs0 this

/-- B: for `T_LK ∈ [1, 8]` and `h₀ ∈ [0, π/2]`: `F_d ≥ A₁ > 0`. -/
theorem diffuseAltitudeFn_bounds {t h : ℝ} (h1 : 1 ≤ t) (h8 : t ≤ 8) (hh0 : 0 ≤ h) (hh1 : h ≤ π / 2) :
    diffuseA1 t ≤ diffuseAltitudeFn t h ∧ 0 < diffuseAltitudeFn t h := by
  have hs0 : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh0 (by linarith [Real.pi_pos])
  have := diffuse_poly_nonneg h1 h8 hs0 (Real.sin_le_one h)
  have hA1 := (diffuseA1_bounds h1).2
  rw [diffuseAltitudeFn_real]
  constructor <;> linarith

/-- L: `F_d = A₁` at `h₀ = 0`; `F_d = A₁ + A₂ + A₃` at `h₀ = π/2`. -/
theorem diffuseAltitudeFn_limits (t : ℝ) :
    diffuseAltitudeFn t 0 = diffuseA1 t ∧
      diffuseAltitudeFn t (π / 2) = diffuseA1 t + diffuseA2 t + diffuseA3 t := by
  simp [diffuseAltitudeFn_real']

@[eemt_bridge] theorem diffuseHorizontal_real' (g0 t h : ℝ) :
    diffuseHorizontal g0 t h = g0 * diffuseAltitudeFn t h * diffuseTransmission t := rfl

@[eemt_bridge] theorem diffuseHorizontal_real (g0 t h : ℝ) :
    diffuseHorizontal g0 t h = g0 * diffuseTransmission t * diffuseAltitudeFn t h := by
  rw [diffuseHorizontal_real']; ring

/-- B: for `T_LK ∈ [1, 8]`, `h₀ ∈ [0, π/2]`, `G₀ > 0`: `D_hc ≥ 0.0022 G₀ > 0`. -/
theorem diffuseHorizontal_lower {g0 t h : ℝ} (hg : 0 < g0) (h1 : 1 ≤ t) (h8 : t ≤ 8) (hh0 : 0 ≤ h)
    (hh1 : h ≤ π / 2) : 0.0022 * g0 ≤ diffuseHorizontal g0 t h ∧ 0 < diffuseHorizontal g0 t h := by
  obtain ⟨hFd, -⟩ := diffuseAltitudeFn_bounds h1 h8 hh0 hh1
  obtain ⟨hA1, -⟩ := diffuseA1_bounds h1
  have htn := diffuseTransmission_pos h1
  have : 0.0022 ≤ diffuseAltitudeFn t h * diffuseTransmission t := by nlinarith
  rw [diffuseHorizontal_real', mul_assoc]
  constructor <;> nlinarith

/-- On the guard branch: `Tn · s (A₂ + A₃ s) ≤ 0.2678` on `[1, 8] × [0, 1]`. -/
theorem diffuse_upper_guard {t s : ℝ} (h1 : 1 ≤ t) (h8 : t ≤ 8) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diffuseTransmission t * (s * (diffuseA2 t + diffuseA3 t * s)) ≤ 0.2678 := by
  rw [diffuseTransmission_real', diffuseA2_real', diffuseA3_real']
  have ht := mul_nonneg (sub_nonneg.2 h8) (by linarith : (0 : ℝ) ≤ t - 1)
  have hs := mul_nonneg hs0 (sub_nonneg.2 hs1)
  have htn : 0 < -0.015843 + t * (0.030543 + 0.0003797 * t) := by nlinarith
  nlinarith [mul_nonneg ht hs, mul_nonneg ht hs0, mul_nonneg (mul_nonneg ht hs0) hs0,
    mul_nonneg hs (by linarith : (0 : ℝ) ≤ t - 1), mul_nonneg hs (sub_nonneg.2 h8),
    mul_nonneg (mul_nonneg hs (by linarith : (0 : ℝ) ≤ t - 1)) (by linarith : (0 : ℝ) ≤ t - 1),
    mul_nonneg (mul_nonneg hs0 hs0) ht]

/-- On the unguarded branch with `T_LK ≤ 5.83`: `Tn (A₁' + s (A₂ + A₃ s)) ≤ 0.27`. -/
theorem diffuse_upper_low {t s : ℝ} (h1 : 1 ≤ t) (h8 : t ≤ 5.83) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    diffuseTransmission t * (diffuseA1Raw t + s * (diffuseA2 t + diffuseA3 t * s)) ≤ 0.27 := by
  rw [diffuseTransmission_real', diffuseA1Raw_real', diffuseA2_real', diffuseA3_real']
  have ht := mul_nonneg (sub_nonneg.2 h8) (by linarith : (0 : ℝ) ≤ t - 1)
  have hs := mul_nonneg hs0 (sub_nonneg.2 hs1)
  nlinarith [mul_nonneg ht hs, mul_nonneg ht hs0, mul_nonneg (mul_nonneg ht hs0) hs0,
    mul_nonneg hs (by linarith : (0 : ℝ) ≤ t - 1), mul_nonneg hs (sub_nonneg.2 h8),
    mul_nonneg (mul_nonneg hs0 hs0) ht, mul_nonneg ht ht,
    mul_nonneg ht (by linarith : (0 : ℝ) ≤ t - 1)]

/-- For `T_LK ∈ [5.83, 8]` the guard of `A₁` is active (`A₁' Tn < 0.0022`; it switches on at
5.821229). -/
theorem diffuseA1_guard_active {t : ℝ} (h1 : 5.83 ≤ t) (h8 : t ≤ 8) :
    diffuseA1Raw t * diffuseTransmission t < 0.0022 := by
  rw [diffuseA1Raw_real', diffuseTransmission_real']
  have ht := mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 h1)
  nlinarith [mul_nonneg ht (sub_nonneg.2 h1), mul_nonneg ht ht, mul_nonneg ht (sub_nonneg.2 h8),
    sq_nonneg (t - 7)]

/-- B: for `T_LK ∈ [1, 8]`, `h₀ ∈ [0, π/2]`, `G₀ ≥ 0`: `D_hc ≤ 0.27 G₀` (the maximum of
`Tn F_d` on that box is 0.26342, at `T_LK = 8`). -/
theorem diffuseHorizontal_upper {g0 t h : ℝ} (hg : 0 ≤ g0) (h1 : 1 ≤ t) (h8 : t ≤ 8) (hh0 : 0 ≤ h)
    (hh1 : h ≤ π / 2) : diffuseHorizontal g0 t h ≤ 0.27 * g0 := by
  have hs0 : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh0 (by linarith [Real.pi_pos])
  have hs1 := Real.sin_le_one h
  have htn := diffuseTransmission_pos h1
  have key : diffuseAltitudeFn t h * diffuseTransmission t ≤ 0.27 := by
    rw [diffuseAltitudeFn_real, diffuseA1_real']
    split_ifs with hc
    · rw [add_mul, div_mul_cancel₀ _ htn.ne']
      have := diffuse_upper_guard h1 h8 hs0 hs1
      linarith
    · by_cases ht : t ≤ 5.83
      · have := diffuse_upper_low h1 ht hs0 hs1
        linarith
      · exact absurd (diffuseA1_guard_active (le_of_lt (not_le.1 ht)) h8) hc
  rw [diffuseHorizontal_real', mul_assoc]
  nlinarith

/-- `D_hc` as an irradiance. -/
noncomputable def diffuseHorizontalQ (g0 : EEMT.Units.Qty EEMT.Units.Dim.energyFlux) (t h : ℝ) :
    EEMT.Units.Qty EEMT.Units.Dim.energyFlux := (diffuseAltitudeFn t h * diffuseTransmission t) • g0

/-- U: `[W m⁻²] · [1] · [1] = [W m⁻²]`. -/
@[eemt_unit_bridge] theorem diffuseHorizontal_units (g0 t h : ℝ) :
    (diffuseHorizontalQ (EEMT.Units.Qty.of g0 EEMT.Units.wPerM2) t h).valIn EEMT.Units.wPerM2 =
      diffuseHorizontal g0 t h := by
  have := EEMT.Units.wPerM2.pos.ne'
  simp only [diffuseHorizontalQ, EEMT.Units.Qty.valIn, EEMT.Units.Qty.smul_si, EEMT.Units.Qty.of_si,
    diffuseHorizontal_real']
  field_simp

/-! ## Global horizontal and beam clearness -/

@[eemt_bridge] theorem globalHorizontal_real' (bhc dhc : ℝ) : globalHorizontal bhc dhc = bhc + dhc := rfl
@[eemt_bridge] theorem globalHorizontal_real (g0 tau h dhc : ℝ) :
    globalHorizontal (beamHorizontal (beamNormal g0 tau) h) dhc = g0 * tau * Real.sin h + dhc := rfl

/-- B: for `B_hc, D_hc ≥ 0`: `G_hc ≥ D_hc ≥ 0` and `G_hc ≥ B_hc`. -/
theorem globalHorizontal_bounds {bhc dhc : ℝ} (hb : 0 ≤ bhc) (hd : 0 ≤ dhc) :
    dhc ≤ globalHorizontal bhc dhc ∧ 0 ≤ dhc ∧ bhc ≤ globalHorizontal bhc dhc := by
  rw [globalHorizontal_real']; exact ⟨by linarith, hd, by linarith⟩

/-- U: the sum of two W m⁻² quantities (`Qty` addition only elaborates for equal dimensions). -/
@[eemt_unit_bridge] theorem globalHorizontal_units (bhc dhc : ℝ) :
    (EEMT.Units.Qty.of bhc EEMT.Units.wPerM2 + EEMT.Units.Qty.of dhc EEMT.Units.wPerM2).valIn
      EEMT.Units.wPerM2 = globalHorizontal bhc dhc := by
  have := EEMT.Units.wPerM2.pos.ne'
  simp only [EEMT.Units.Qty.valIn, EEMT.Units.Qty.add_si, EEMT.Units.Qty.of_si, globalHorizontal_real']
  field_simp

@[eemt_bridge] theorem beamClearness_real' (bhc g0 h : ℝ) : beamClearness bhc g0 h = bhc / (g0 * Real.sin h) := rfl
@[eemt_bridge] theorem beamClearness_real (g0 tau h : ℝ) :
    beamClearness (beamHorizontal (beamNormal g0 tau) h) g0 h = g0 * tau * Real.sin h / (g0 * Real.sin h) := rfl

/-- E: for `G₀ > 0`, `0 < h₀ < π` and `K_c^b = 1`: `K_b = τ_b`. -/
theorem beamClearness_eq_tau {g0 tau h : ℝ} (hg : 0 < g0) (h0 : 0 < h) (hpi : h < π) :
    beamClearness (beamHorizontal (beamNormal g0 tau) h) g0 h = tau := by
  have := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [beamClearness_real]; field_simp

/-- B: when sunlit (`B_hc = G₀ τ_b sin h₀`, `T_LK ≥ 0`, `m ≥ 0`): `0 < K_b ≤ 1`; when the
horizontal beam passed in is 0 (shadow): `K_b = 0`. -/
theorem beamClearness_bounds {g0 linke m h : ℝ} (hg : 0 < g0) (hl : 0 ≤ linke) (hm : 0 ≤ m) (h0 : 0 < h)
    (hpi : h < π) :
    0 < beamClearness (beamHorizontal (beamNormal g0 (beamTransmittance linke m)) h) g0 h ∧
      beamClearness (beamHorizontal (beamNormal g0 (beamTransmittance linke m)) h) g0 h ≤ 1 ∧
      beamClearness 0 g0 h = 0 := by
  rw [beamClearness_eq_tau hg h0 hpi]
  obtain ⟨h1, h2, -⟩ := beamTransmittance_bounds hl hm
  exact ⟨h1, h2, by simp [beamClearness_real']⟩

/-- W: for `G₀ > 0` and `0 < h₀ < π` (the caller evaluates only samples with `h₀ > 0`), the
divisor `G₀ sin h₀` is positive and the kernel is a true quotient. -/
theorem beamClearness_wd {bhc g0 h : ℝ} (hg : 0 < g0) (h0 : 0 < h) (hpi : h < π) :
    0 < g0 * Real.sin h ∧ beamClearness bhc g0 h * (g0 * Real.sin h) = bhc := by
  have hd : 0 < g0 * Real.sin h := mul_pos hg (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
  exact ⟨hd, by rw [beamClearness_real', div_mul_cancel₀ _ hd.ne']⟩

end EEMT.Radiation
