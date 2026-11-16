-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Tilted
/-!
# Angle of incidence on an inclined surface (SDR-021 A)

The canonical kernel `cosIncidence φ δ T γ A_N` (EEMTKernel.Radiation) is the dot product of the
unit normal of a surface with slope `γ` and compass aspect `A_N` and the unit sun vector, written
with the Jenco quantities `sin φ' = jencoSinLat`, `p = jencoP`, `q = jencoQ`:
`sin δ_exp = sin φ' sin δ + cos δ (q cos T - p sin T)`; astronomical latitude and declination,
no inverse trigonometric function and no branch.

Proved here: `|sin δ_exp| ≤ 1` for every real input (the legacy project's
`cosIncidence_bounded`, which was `sorry`); the flat-surface reduction for every latitude (the
legacy `flat_surface_eq_altitude`, false as stated there for its arcsin form); equality with the
Jenco `atan2` form, with the GRASS `arctan` + 12-hour-shift form, with the documented horizon form;
the rsun kernel equals the canonical one in the frame `π - A_N`; the GRASS `lumcline2` value is
`max 0` of the canonical one with GRASS's negated latitude and declination; and the rsun pipeline
(the `90 - c` / `450 - c` aspect conversion) computes the incidence of the aspect rotated by
`+π/2` (divergence, with a numerical witness).
-/
namespace EEMT.Radiation
open Real

/-! ## Bridges -/

@[eemt_bridge] theorem jencoSinLat_real' (φ γ an : ℝ) :
    jencoSinLat φ γ an = Real.sin φ * Real.cos γ + Real.cos φ * Real.sin γ * Real.cos an := rfl
@[eemt_bridge] theorem jencoSinLat_real (φ γ an : ℝ) :
    jencoSinLat φ γ an = Real.sin φ * Real.cos γ + Real.sin γ * (Real.cos φ * Real.cos an) := by
  rw [jencoSinLat_real']; ring

@[eemt_bridge] theorem jencoP_real' (γ an : ℝ) : jencoP γ an = Real.sin γ * Real.sin an := rfl
@[eemt_bridge] theorem jencoQ_real' (φ γ an : ℝ) :
    jencoQ φ γ an = Real.cos φ * Real.cos γ - Real.sin φ * Real.sin γ * Real.cos an := rfl

@[eemt_bridge] theorem jencoPQ_real' (φ γ an : ℝ) :
    jencoPQ φ γ an = (jencoP γ an, jencoQ φ γ an) := rfl
@[eemt_bridge] theorem jencoPQ_real (φ γ an : ℝ) :
    jencoPQ φ γ an = (Real.sin γ * Real.sin an,
      Real.cos φ * Real.cos γ - Real.sin φ * Real.sin γ * Real.cos an) := rfl

@[eemt_bridge] theorem jencoLambda_real' (p q : ℝ) : jencoLambda p q = atan2R p q := rfl
@[eemt_bridge] theorem jencoLambda_real (p q : ℝ) : jencoLambda p q = Complex.arg ⟨q, p⟩ := rfl

@[eemt_bridge] theorem jencoLambdaGrass_real' (p q an : ℝ) :
    jencoLambdaGrass p q an =
      if q < 0.0 ∨ 0.0 < q then
        (if 0.0 < an ∧ an ≤ π then
          (if 0.0 < p / q then Real.arctan (p / q) else Real.arctan (p / q) - π)
        else (if 0.0 < p / q then Real.arctan (p / q) - π else Real.arctan (p / q)))
      else (if 0.0 < an ∧ an ≤ π then π / 2.0 else π / 2.0 - π) := rfl

@[eemt_bridge] theorem jencoLambdaGrass_real (p q an : ℝ) :
    jencoLambdaGrass p q an =
      if q < 0 ∨ 0 < q then
        (if 0 < an ∧ an ≤ π then
          (if 0 < p / q then Real.arctan (p / q) else Real.arctan (p / q) - π)
        else (if 0 < p / q then Real.arctan (p / q) - π else Real.arctan (p / q)))
      else (if 0 < an ∧ an ≤ π then π / 2 else π / 2 - π) := by
  rw [jencoLambdaGrass_real', show (0.0 : ℝ) = 0 by norm_num, show (2.0 : ℝ) = 2 by norm_num]

@[eemt_bridge] theorem cosIncidence_real' (φ δ T γ an : ℝ) :
    cosIncidence φ δ T γ an = jencoSinLat φ γ an * Real.sin δ +
      Real.cos δ * (jencoQ φ γ an * Real.cos T - jencoP γ an * Real.sin T) := rfl

@[eemt_bridge] theorem cosIncidence_real (φ δ T γ an : ℝ) :
    cosIncidence φ δ T γ an =
      (Real.sin φ * Real.cos γ + Real.cos φ * Real.sin γ * Real.cos an) * Real.sin δ +
      Real.cos δ * ((Real.cos φ * Real.cos γ - Real.sin φ * Real.sin γ * Real.cos an) * Real.cos T -
        Real.sin γ * Real.sin an * Real.sin T) := rfl

@[eemt_bridge] theorem cosIncidenceJenco_real' (δ T φl lam : ℝ) :
    cosIncidenceJenco δ T φl lam = Real.cos φl * Real.cos δ * Real.cos (T + lam) + Real.sin φl * Real.sin δ := rfl
@[eemt_bridge] theorem cosIncidenceJenco_real (δ T φl lam : ℝ) :
    cosIncidenceJenco δ T φl lam =
      Real.cos φl * Real.cos δ * (Real.cos T * Real.cos lam - Real.sin T * Real.sin lam) +
        Real.sin φl * Real.sin δ := by
  rw [cosIncidenceJenco_real', Real.cos_add]

@[eemt_bridge] theorem cosIncidenceHorizon_real' (β Z φs φn : ℝ) :
    cosIncidenceHorizon β Z φs φn = Real.cos β * Real.cos Z + Real.sin β * Real.sin Z * Real.cos (φs - φn) := rfl
@[eemt_bridge] theorem cosIncidenceHorizon_real (β Z φs φn : ℝ) :
    cosIncidenceHorizon β Z φs φn = Real.cos β * Real.cos Z +
      Real.sin β * Real.sin Z * (Real.cos φs * Real.cos φn + Real.sin φs * Real.sin φn) := by
  rw [cosIncidenceHorizon_real', Real.cos_sub]

@[eemt_bridge] theorem incidenceAngleDeg_real' (s : ℝ) : incidenceAngleDeg s = 180.0 / π * Real.arcsin s := rfl
@[eemt_bridge] theorem incidenceAngleDeg_real (s : ℝ) : incidenceAngleDeg s = 180 / π * Real.arcsin s := by
  rw [incidenceAngleDeg_real']; norm_num

/-! Legacy (rsun) sub-expressions over ℝ -/

@[eemt_bridge] theorem rsunSinPhiL_real (slope aspect lat : ℝ) :
    Legacy.rsunSinPhiL slope aspect lat =
      -Real.cos lat * Real.sin slope * Real.cos aspect + Real.sin lat * Real.cos slope := by
  show -Real.cos lat * Real.cos (π / 2.0 - slope) * Real.sin (π / 2.0 + aspect) +
    Real.sin lat * Real.sin (π / 2.0 - slope) = _
  rw [show (2.0 : ℝ) = 2 by norm_num, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm (π / 2),
    Real.sin_add_pi_div_two]

@[eemt_bridge] theorem rsunQ1_real (slope aspect lat : ℝ) :
    Legacy.rsunQ1 slope aspect lat =
      Real.sin lat * Real.sin slope * Real.cos aspect + Real.cos lat * Real.cos slope := by
  show Real.sin lat * Real.cos (π / 2.0 - slope) * Real.sin (π / 2.0 + aspect) +
    Real.cos lat * Real.sin (π / 2.0 - slope) = _
  rw [show (2.0 : ℝ) = 2 by norm_num, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm (π / 2),
    Real.sin_add_pi_div_two]

@[eemt_bridge] theorem rsunNum_real (slope aspect : ℝ) :
    Legacy.rsunNum slope aspect = Real.sin slope * Real.sin aspect := by
  show -Real.cos (π / 2.0 - slope) * Real.cos (π / 2.0 + aspect) = _
  rw [show (2.0 : ℝ) = 2 by norm_num, Real.cos_pi_div_two_sub, add_comm (π / 2), Real.cos_add_pi_div_two]
  ring

@[eemt_bridge] theorem rsunLambda_real (num q1 a : ℝ) :
    Legacy.rsunLambda num q1 a =
      if 0.0000000001 < |q1| then
        (if 0 < a ∧ a ≤ π then
          (if 0 < num / q1 then Real.arctan (num / q1) else Real.arctan (num / q1) - π)
        else (if 0 < num / q1 then Real.arctan (num / q1) - π else Real.arctan (num / q1)))
      else (if 0 < a ∧ a ≤ π then π / 2 else π / 2 - π) := by
  show (if 0.0000000001 < |q1| then
        (if (0.0 : ℝ) < a ∧ a ≤ π then
          (if (0.0 : ℝ) < num / q1 then Real.arctan (num / q1) else Real.arctan (num / q1) - π)
        else (if (0.0 : ℝ) < num / q1 then Real.arctan (num / q1) - π else Real.arctan (num / q1)))
      else (if (0.0 : ℝ) < a ∧ a ≤ π then π / 2.0 else π / 2.0 - π)) = _
  rw [show (0.0 : ℝ) = 0 by norm_num, show (2.0 : ℝ) = 2 by norm_num]

/-! ## The Jenco quantities -/

/-- `p² + q² + sin² φ' = 1`. -/
theorem jenco_sq_sum (φ γ an : ℝ) :
    jencoP γ an ^ 2 + jencoQ φ γ an ^ 2 + jencoSinLat φ γ an ^ 2 = 1 := by
  rw [jencoP_real', jencoQ_real', jencoSinLat_real']
  have hφ := Real.sin_sq_add_cos_sq φ
  have hγ := Real.sin_sq_add_cos_sq γ
  have hA := Real.sin_sq_add_cos_sq an
  linear_combination (Real.cos γ ^ 2 + Real.sin γ ^ 2 * Real.cos an ^ 2) * hφ +
    Real.sin γ ^ 2 * hA + hγ

/-- B: `|sin φ'| ≤ 1`. -/
theorem jencoSinLat_abs_le (φ γ an : ℝ) : |jencoSinLat φ γ an| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [jenco_sq_sum φ γ an, sq_nonneg (jencoP γ an), sq_nonneg (jencoQ φ γ an)]

/-- L: `γ = 0`: `sin φ' = sin φ`; north-facing `A_N = 0`: `sin(φ + γ)`; south-facing `A_N = π`:
`sin(φ - γ)`. -/
theorem jencoSinLat_limits (φ γ an : ℝ) :
    jencoSinLat φ 0 an = Real.sin φ ∧ jencoSinLat φ γ 0 = Real.sin (φ + γ) ∧
      jencoSinLat φ γ π = Real.sin (φ - γ) := by
  simp only [jencoSinLat_real', Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_add, Real.sin_sub]
  refine ⟨by ring, by ring, by ring⟩

/-- X: the rsun expression `sin_phi_l` at the aspect `π - A_N` is the canonical `sin φ'`; the GRASS
expression (latitude negated, main.c:1916-1917) at `A_N` is `-sin φ'`. -/
theorem jencoSinLat_rsun_grass (φ γ an : ℝ) :
    Legacy.rsunSinPhiL γ (π - an) φ = jencoSinLat φ γ an ∧
      Legacy.rsunSinPhiL γ an (-φ) = -jencoSinLat φ γ an := by
  rw [rsunSinPhiL_real, rsunSinPhiL_real, jencoSinLat_real', Real.cos_pi_sub, Real.cos_neg, Real.sin_neg]
  constructor <;> ring

/-- E: `p² + q² + sin² φ' = 1`, hence `cos(arcsin(sin φ')) = √(p² + q²) ≥ 0`. -/
theorem jencoPQ_identity (φ γ an : ℝ) :
    (jencoPQ φ γ an).1 ^ 2 + (jencoPQ φ γ an).2 ^ 2 + jencoSinLat φ γ an ^ 2 = 1 ∧
      Real.cos (Real.arcsin (jencoSinLat φ γ an)) =
        Real.sqrt ((jencoPQ φ γ an).1 ^ 2 + (jencoPQ φ γ an).2 ^ 2) := by
  have h := jenco_sq_sum φ γ an
  refine ⟨h, ?_⟩
  rw [Real.cos_arcsin]
  congr 1
  simp only [jencoPQ_real']
  linarith

/-- L: `γ = 0`: `p = 0` and `q = cos φ`. -/
theorem jencoPQ_flat (φ an : ℝ) : jencoPQ φ 0 an = (0, Real.cos φ) := by
  simp [jencoPQ_real]

/-- X: rsun's numerator `-cos u cos v` and `q1` at the aspect `π - A_N` are `(p, q)`; GRASS's at
`(-φ, A_N)` are `(p, q)` too. -/
theorem jencoPQ_rsun_grass (φ γ an : ℝ) :
    (Legacy.rsunNum γ (π - an), Legacy.rsunQ1 γ (π - an) φ) = jencoPQ φ γ an ∧
      (Legacy.rsunNum γ an, Legacy.rsunQ1 γ an (-φ)) = jencoPQ φ γ an := by
  simp only [rsunNum_real, rsunQ1_real, jencoPQ_real, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_neg,
    Real.cos_neg, Prod.mk.injEq]
  exact ⟨⟨trivial, by ring⟩, ⟨trivial, by ring⟩⟩

/-! ## Relative longitude -/

/-- E: for every `(p, q)` (also `(0, 0)` over ℝ): `√(p² + q²) cos λ' = q`,
`√(p² + q²) sin λ' = p` with `λ' = atan2(p, q)`. -/
theorem jencoLambda_cos_sin (p q : ℝ) :
    Real.sqrt (p ^ 2 + q ^ 2) * Real.cos (jencoLambda p q) = q ∧
      Real.sqrt (p ^ 2 + q ^ 2) * Real.sin (jencoLambda p q) = p := by
  have hn : ‖(⟨q, p⟩ : ℂ)‖ = Real.sqrt (p ^ 2 + q ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  rw [jencoLambda_real, ← hn]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

/-- W (restated): over ℝ `atan2` is total with values in `(-π, π]`; `(p, q) = (0, 0)` (normal
parallel to the Earth's axis) and negative zeros are where `Float.atan2` and `atan2R` differ, and
are kept out of the vectors. -/
theorem jencoLambda_mem (p q : ℝ) : jencoLambda p q ∈ Set.Ioc (-π) π := atan2R_mem_Ioc p q

/-- L: east-facing (`A_N = π/2`), `0 < γ < π/2`, `|φ| < π/2`: `q > 0`, `p > 0` and
`λ' ∈ (0, π/2)`. -/
theorem jencoLambda_east {φ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < π / 2) (hφ0 : -(π / 2) < φ) (hφ1 : φ < π / 2) :
    0 < jencoQ φ γ (π / 2) ∧ 0 < jencoP γ (π / 2) ∧
      0 < jencoLambda (jencoP γ (π / 2)) (jencoQ φ γ (π / 2)) ∧
      jencoLambda (jencoP γ (π / 2)) (jencoQ φ γ (π / 2)) < π / 2 := by
  have hcφ := Real.cos_pos_of_mem_Ioo ⟨hφ0, hφ1⟩
  have hcγ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ1⟩
  have hsγ := Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])
  have hq : 0 < jencoQ φ γ (π / 2) := by rw [jencoQ_real', Real.cos_pi_div_two]; nlinarith
  have hp : 0 < jencoP γ (π / 2) := by rw [jencoP_real', Real.sin_pi_div_two]; linarith
  refine ⟨hq, hp, ?_, ?_⟩
  · rw [jencoLambda_real]
    have h0 : 0 ≤ Complex.arg ⟨jencoQ φ γ (π / 2), jencoP γ (π / 2)⟩ := Complex.arg_nonneg_iff.2 hp.le
    refine lt_of_le_of_ne h0 (fun h => ?_)
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    simp at this
    linarith
  · rw [jencoLambda_real]
    exact Complex.arg_lt_pi_div_two_iff.2 (Or.inl hq)

/-- For `q ≠ 0`: `arctan(p/q)` shifted by `π` when `q < 0` has `√(p² + q²) cos = q` and
`√(p² + q²) sin = p`. -/
@[eemt_helper] theorem atan_shift_cos_sin (p q : ℝ) (hq : q ≠ 0) :
    Real.sqrt (p ^ 2 + q ^ 2) * Real.cos (Real.arctan (p / q) - (if q < 0 then π else 0)) = q ∧
      Real.sqrt (p ^ 2 + q ^ 2) * Real.sin (Real.arctan (p / q) - (if q < 0 then π else 0)) = p := by
  have hs : Real.sqrt (p ^ 2 + q ^ 2) = |q| * Real.sqrt (1 + (p / q) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp; ring
  have hpos : 0 < Real.sqrt (1 + (p / q) ^ 2) := Real.sqrt_pos.2 (by positivity)
  split_ifs with hneg
  · rw [Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_arctan, Real.sin_arctan, hs, abs_of_neg hneg]
    constructor <;> field_simp
  · have hq' : 0 < q := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hq)
    rw [sub_zero, Real.cos_arctan, Real.sin_arctan, hs, abs_of_pos hq']
    constructor <;> field_simp

/-- The GRASS relative longitude with its 12-hour shift is `arctan(p/q)` shifted by `π` exactly
when `q < 0`, provided the aspect test agrees with the sign of `p`. -/
theorem jencoLambdaGrass_eq_shift {p q an : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) (hs : (0 < an ∧ an ≤ π) ↔ 0 < p) :
    jencoLambdaGrass p q an = Real.arctan (p / q) - (if q < 0 then π else 0) := by
  rw [jencoLambdaGrass_real, ite_eq_left (lt_or_gt_of_ne hq)]
  rcases lt_or_gt_of_ne hp with hp' | hp' <;> rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [ite_eq_right (fun h => absurd (hs.1 h) (not_lt.2 hp'.le)), ite_eq_left (div_pos_of_neg_of_neg hp' hq'),
      ite_eq_left hq']
  · rw [ite_eq_right (fun h => absurd (hs.1 h) (not_lt.2 hp'.le)),
      ite_eq_right (not_lt.2 (div_neg_of_neg_of_pos hp' hq').le), ite_eq_right (not_lt.2 hq'.le), sub_zero]
  · rw [ite_eq_left (hs.2 hp'), ite_eq_right (not_lt.2 (div_neg_of_pos_of_neg hp' hq').le), ite_eq_left hq']
  · rw [ite_eq_left (hs.2 hp'), ite_eq_left (div_pos hp' hq'), ite_eq_right (not_lt.2 hq'.le), sub_zero]

/-- On the row domain the aspect test agrees with the sign of `p = sin γ sin A_N`: for
`sin γ > 0`, `A_N ∈ (0, 2π]` and `sin A_N ≠ 0`. -/
@[eemt_helper] theorem grass_aspect_test {γ an : ℝ} (hγ : 0 < Real.sin γ) (h0 : 0 < an) (h1 : an ≤ 2 * π)
    (hA : Real.sin an ≠ 0) : (0 < an ∧ an ≤ π) ↔ 0 < Real.sin γ * Real.sin an := by
  constructor
  · rintro ⟨-, hle⟩
    rcases eq_or_lt_of_le hle with h | h
    · exact absurd (by rw [h, Real.sin_pi]) hA
    · exact mul_pos hγ (Real.sin_pos_of_pos_of_lt_pi h0 h)
  · intro hpos
    have hsa : 0 < Real.sin an := pos_of_mul_pos_right hpos hγ.le
    refine ⟨h0, not_lt.1 fun hgt => ?_⟩
    have : 0 ≤ Real.sin (an - π) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

/-- E: on the row domain (`sin γ > 0`, `A_N ∈ (0, 2π]`, `sin A_N ≠ 0`, `q ≠ 0`), the GRASS form
`cos(-T - arctan(p/q) + shift)` equals `cos(T + atan2(p, q))` for every hour angle `T`. -/
theorem jencoLambdaGrass_eq_atan2 {φ γ an : ℝ} (hγ : 0 < Real.sin γ) (h0 : 0 < an) (h1 : an ≤ 2 * π)
    (hA : Real.sin an ≠ 0) (hq : jencoQ φ γ an ≠ 0) (T : ℝ) :
    Real.cos (-T - jencoLambdaGrass (jencoP γ an) (jencoQ φ γ an) an) =
      Real.cos (T + jencoLambda (jencoP γ an) (jencoQ φ γ an)) := by
  set p := jencoP γ an with hpdef
  set q := jencoQ φ γ an
  have hp : p ≠ 0 := by rw [hpdef, jencoP_real']; exact mul_ne_zero hγ.ne' hA
  have hsign : (0 < an ∧ an ≤ π) ↔ 0 < p := by rw [hpdef, jencoP_real']; exact grass_aspect_test hγ h0 h1 hA
  rw [jencoLambdaGrass_eq_shift hq hp hsign]
  obtain ⟨c1, s1⟩ := atan_shift_cos_sin p q hq
  obtain ⟨c2, s2⟩ := jencoLambda_cos_sin p q
  have hr : 0 < Real.sqrt (p ^ 2 + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  set l1 := Real.arctan (p / q) - (if q < 0 then π else 0)
  set l2 := jencoLambda p q
  have hc : Real.cos l1 = Real.cos l2 := mul_left_cancel₀ hr.ne' (c1.trans c2.symm)
  have hsn : Real.sin l1 = Real.sin l2 := mul_left_cancel₀ hr.ne' (s1.trans s2.symm)
  rw [show -T - l1 = -(T + l1) by ring, Real.cos_neg, Real.cos_add, Real.cos_add, hc, hsn]

/-- X: rsun (`|q1| > 1e-10` test) and GRASS (`q1 ≠ 0` test) give the same relative longitude except
for `0 < |q| ≤ 1e-10`. -/
theorem rsunLambda_eq_grass {p q an : ℝ} (h : 0.0000000001 < |q| ∨ q = 0) :
    Legacy.rsunLambda p q an = jencoLambdaGrass p q an := by
  rw [rsunLambda_real, jencoLambdaGrass_real]
  rcases h with h | h
  · have hq : q ≠ 0 := by intro h0; rw [h0, abs_zero] at h; norm_num at h
    rw [ite_eq_left h, ite_eq_left (lt_or_gt_of_ne hq)]
  · subst h
    norm_num

/-! ## The canonical incidence -/

/-- The Jenco form with any relative longitude whose cosine and sine are `q/√(p²+q²)` and
`p/√(p²+q²)` equals the canonical expanded form. -/
@[eemt_helper] theorem jenco_core {S p q δ T lam : ℝ} (hid : p ^ 2 + q ^ 2 + S ^ 2 = 1)
    (hc : Real.sqrt (p ^ 2 + q ^ 2) * Real.cos lam = q) (hs : Real.sqrt (p ^ 2 + q ^ 2) * Real.sin lam = p) :
    Real.cos (Real.arcsin S) * Real.cos δ * Real.cos (T + lam) + S * Real.sin δ =
      S * Real.sin δ + Real.cos δ * (q * Real.cos T - p * Real.sin T) := by
  rw [Real.cos_arcsin, show 1 - S ^ 2 = p ^ 2 + q ^ 2 by linarith, Real.cos_add]
  linear_combination (Real.cos δ * Real.cos T) * hc - (Real.cos δ * Real.sin T) * hs

/-- B (the legacy `cosIncidence_bounded`, there `sorry`): `|sin δ_exp| ≤ 1` for every real input
(a dot product of two unit vectors). -/
theorem cosIncidence_abs_le (φ δ T γ an : ℝ) : |cosIncidence φ δ T γ an| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, cosIncidence_real']
  set S := jencoSinLat φ γ an
  set p := jencoP γ an
  set q := jencoQ φ γ an
  have hpq : p ^ 2 + q ^ 2 + S ^ 2 = 1 := jenco_sq_sum φ γ an
  have hδ := Real.sin_sq_add_cos_sq δ
  have hT := Real.sin_sq_add_cos_sq T
  set W := q * Real.cos T - p * Real.sin T
  have key : 1 - (S * Real.sin δ + Real.cos δ * W) ^ 2 =
      (q * Real.sin T + p * Real.cos T) ^ 2 + (S * Real.cos δ - W * Real.sin δ) ^ 2 := by
    simp only [W]
    linear_combination (-1 : ℝ) * hpq - (p ^ 2 + q ^ 2) * hT - (S ^ 2 + (q * Real.cos T - p * Real.sin T) ^ 2) * hδ
  nlinarith [sq_nonneg (q * Real.sin T + p * Real.cos T), sq_nonneg (S * Real.cos δ - W * Real.sin δ)]

/-- L (the legacy `flat_surface_eq_altitude`, false as stated there): on a horizontal surface the
canonical form is `sin φ sin δ + cos φ cos δ cos T` (the sine of the solar altitude) for every real
latitude. -/
theorem cosIncidence_flat (φ δ T an : ℝ) :
    cosIncidence φ δ T 0 an = Real.sin φ * Real.sin δ + Real.cos φ * Real.cos δ * Real.cos T := by
  rw [cosIncidence_real]; simp; ring

/-- L: south-facing (`A_N = π`): the horizontal plane at latitude `φ - γ`. -/
theorem cosIncidence_south (φ δ T γ : ℝ) :
    cosIncidence φ δ T γ π =
      Real.sin (φ - γ) * Real.sin δ + Real.cos (φ - γ) * Real.cos δ * Real.cos T := by
  rw [cosIncidence_real, Real.cos_pi, Real.sin_pi, Real.sin_sub, Real.cos_sub]; ring

/-- E: the canonical form equals the Jenco form `cos φ' cos δ cos(T + atan2(p, q)) + sin φ' sin δ`
(H&S Eq. 16-18), for every real input. -/
theorem cosIncidence_eq_jenco (φ δ T γ an : ℝ) :
    cosIncidence φ δ T γ an =
      cosIncidenceJenco δ T (Real.arcsin (jencoSinLat φ γ an)) (jencoLambda (jencoP γ an) (jencoQ φ γ an)) := by
  have hS := abs_le.1 (jencoSinLat_abs_le φ γ an)
  obtain ⟨hc, hs⟩ := jencoLambda_cos_sin (jencoP γ an) (jencoQ φ γ an)
  rw [cosIncidenceJenco_real', Real.sin_arcsin hS.1 hS.2,
    jenco_core (jenco_sq_sum φ γ an) hc hs, cosIncidence_real']

/-- E: with the solar altitude `h₀` and compass azimuth `A₀` of the sun vector
(`sin h₀ = sin φ sin δ + cos φ cos δ cos T`, `cos h₀ sin A₀ = -cos δ sin T`,
`cos h₀ cos A₀ = cos φ sin δ - sin φ cos δ cos T`) and `Z = π/2 - h₀`, the documented horizon form
equals the canonical one. -/
theorem cosIncidence_eq_horizon {φ δ T γ an h0 a0 : ℝ}
    (hs : Real.sin h0 = Real.sin φ * Real.sin δ + Real.cos φ * Real.cos δ * Real.cos T)
    (he : Real.cos h0 * Real.sin a0 = -(Real.cos δ * Real.sin T))
    (hn : Real.cos h0 * Real.cos a0 = Real.cos φ * Real.sin δ - Real.sin φ * Real.cos δ * Real.cos T) :
    cosIncidenceHorizon γ (π / 2 - h0) a0 an = cosIncidence φ δ T γ an := by
  rw [cosIncidenceHorizon_real, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, cosIncidence_real]
  linear_combination Real.cos γ * hs + Real.sin γ * Real.sin an * he + Real.sin γ * Real.cos an * hn

/-- B (documented horizon form): `|cos θ_i| ≤ 1` for all inputs. -/
theorem cosIncidenceHorizon_abs_le (β Z φs φn : ℝ) : |cosIncidenceHorizon β Z φs φn| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, cosIncidenceHorizon_real']
  have hb := Real.sin_sq_add_cos_sq β
  have hz := Real.sin_sq_add_cos_sq Z
  have hd := Real.cos_sq_le_one (φs - φn)
  nlinarith [sq_nonneg (Real.cos β * Real.sin Z * Real.cos (φs - φn) - Real.sin β * Real.cos Z),
    mul_nonneg (sq_nonneg (Real.sin Z)) (sub_nonneg.2 hd)]

/-! ## Cross-implementation statements (SDR-021) -/

/-- X: rsun `cos_incidence(γ, π - A_N, φ, δ, T)` equals the canonical value on the row domain
(`sin γ > 0`, `A_N ∈ (0, 2π)`, `sin A_N ≠ 0`, `|q| > 1e-10`). -/
theorem rsunCosIncidence_eq {φ δ T γ an : ℝ} (hγ : 0 < Real.sin γ) (h0 : 0 < an) (h1 : an < 2 * π)
    (hA : Real.sin an ≠ 0) (hq : 0.0000000001 < |jencoQ φ γ an|) :
    Legacy.rsunCosIncidence γ (π - an) φ δ T = cosIncidence φ δ T γ an := by
  have hq0 : jencoQ φ γ an ≠ 0 := by intro h; rw [h, abs_zero] at hq; norm_num at hq
  obtain ⟨hpq1, hpq2⟩ := jencoPQ_rsun_grass φ γ an
  simp only [jencoPQ_real', Prod.mk.injEq] at hpq1
  have hS := (jencoSinLat_rsun_grass φ γ an).1
  have hp : jencoP γ an ≠ 0 := by rw [jencoP_real']; exact mul_ne_zero hγ.ne' hA
  have hsign : (0 < π - an ∧ π - an ≤ π) ↔ 0 < jencoP γ an := by
    rw [jencoP_real', ← grass_aspect_test hγ h0 h1.le hA]
    constructor
    · rintro ⟨ha, -⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨-, hb⟩
      refine ⟨?_, by linarith⟩
      rcases eq_or_lt_of_le hb with h | h
      · exact absurd (by rw [h, Real.sin_pi]) hA
      · linarith
  have hlam : Legacy.rsunLongitOffset γ (π - an) φ =
      Real.arctan (jencoP γ an / jencoQ φ γ an) - (if jencoQ φ γ an < 0 then π else 0) := by
    show Legacy.rsunLambda (Legacy.rsunNum γ (π - an)) (Legacy.rsunQ1 γ (π - an) φ) (π - an) = _
    rw [hpq1.1, hpq1.2, rsunLambda_eq_grass (Or.inl hq), jencoLambdaGrass_eq_shift hq0 hp hsign]
  obtain ⟨c1, s1⟩ := atan_shift_cos_sin (jencoP γ an) (jencoQ φ γ an) hq0
  show Real.cos (Real.arcsin (Legacy.rsunSinPhiL γ (π - an) φ)) * Real.cos δ *
      Real.cos (-T - Legacy.rsunLongitOffset γ (π - an) φ) + Legacy.rsunSinPhiL γ (π - an) φ * Real.sin δ = _
  rw [hS, hlam, show -T - (Real.arctan (jencoP γ an / jencoQ φ γ an) - (if jencoQ φ γ an < 0 then π else 0)) =
      -(T + (Real.arctan (jencoP γ an / jencoQ φ γ an) - (if jencoQ φ γ an < 0 then π else 0))) by ring,
    Real.cos_neg, jenco_core (jenco_sq_sum φ γ an) c1 s1, cosIncidence_real']

/-- GRASS r.sun `lumcline2` incidence (main.c:1925-1960, rsunlib.c:414-423), transcribed over ℝ:
GRASS-internal latitude `-φ` and declination `-δ`, compass aspect `A_N ∈ (0, 2π]` (north stored as
`2π`), `q1 ≠ 0` branch with the 12-hour shift, negative values clamped to 0. -/
noncomputable def grassLumcline2 (φ δ T γ an : ℝ) : ℝ :=
  max 0 (Real.cos (Real.arcsin (Legacy.rsunSinPhiL γ an (-φ))) * Real.cos (-δ) *
      Real.cos (-T - jencoLambdaGrass (Legacy.rsunNum γ an) (Legacy.rsunQ1 γ an (-φ)) an) +
    Legacy.rsunSinPhiL γ an (-φ) * Real.sin (-δ))

/-- X: the GRASS `lumcline2` value is `max 0` of the canonical incidence, on the row domain
(`sin γ > 0`, `A_N ∈ (0, 2π]`, `sin A_N ≠ 0`, `q ≠ 0`). -/
theorem grassLumcline2_eq {φ δ T γ an : ℝ} (hγ : 0 < Real.sin γ) (h0 : 0 < an) (h1 : an ≤ 2 * π)
    (hA : Real.sin an ≠ 0) (hq : jencoQ φ γ an ≠ 0) :
    grassLumcline2 φ δ T γ an = max 0 (cosIncidence φ δ T γ an) := by
  obtain ⟨-, hpq2⟩ := jencoPQ_rsun_grass φ γ an
  simp only [jencoPQ_real', Prod.mk.injEq] at hpq2
  have hS := (jencoSinLat_rsun_grass φ γ an).2
  rw [grassLumcline2, hS, hpq2.1, hpq2.2, Real.arcsin_neg, Real.cos_neg, Real.cos_neg, Real.sin_neg,
    jencoLambdaGrass_eq_atan2 hγ h0 h1 hA hq T]
  obtain ⟨c2, s2⟩ := jencoLambda_cos_sin (jencoP γ an) (jencoQ φ γ an)
  rw [show -jencoSinLat φ γ an * -Real.sin δ = jencoSinLat φ γ an * Real.sin δ by ring,
    jenco_core (jenco_sq_sum φ γ an) c2 s2, cosIncidence_real']

/-- The rsun pipeline's aspect conversion for a compass aspect `A_N ∈ (0, π/2)`:
`(90 - c) π/180 = π/2 - A_N`. -/
theorem rsunAspectInternal_first_quadrant {an : ℝ} (h0 : 0 < an) (h1 : an < π / 2) :
    Legacy.rsunAspectInternal (an * (180.0 / π)) = π / 2 - an := by
  have hpi := Real.pi_pos
  have hc0 : 0 < an * (180 / π) := by positivity
  have hc90 : an * (180 / π) < 90 := by
    calc an * (180 / π) < π / 2 * (180 / π) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 90 := by field_simp; ring
  show (if an * (180.0 / π) < 0.0 ∨ 0.0 < an * (180.0 / π) then
      (if an * (180.0 / π) < 90.0 then (90.0 - an * (180.0 / π)) * (π / 180.0)
       else (450.0 - an * (180.0 / π)) * (π / 180.0)) else 0.0) = _
  rw [show (180.0 : ℝ) = 180 by norm_num, show (0.0 : ℝ) = 0 by norm_num, show (90.0 : ℝ) = 90 by norm_num,
    ite_eq_left (Or.inr hc0), ite_eq_left hc90]
  field_simp; ring

/-- Divergence (SDR-021 A): for a compass aspect `A_N ∈ (0, π/2)` the rsun pipeline (aspect
conversion `90 - c`, then `cos_incidence`, lib.rs:77-86,120) returns the canonical incidence of the
aspect `A_N + π/2`: the surface is turned by 90° (provided `|q(A_N + π/2)| > 1e-10`). -/
@[eemt_divergence] theorem rsunPipeline_eq_rotated {φ δ T γ an : ℝ} (hγ : 0 < Real.sin γ) (h0 : 0 < an)
    (h1 : an < π / 2) (hq : 0.0000000001 < |jencoQ φ γ (an + π / 2)|) :
    Legacy.rsunPipelineCosIncidence φ δ T γ an = cosIncidence φ δ T γ (an + π / 2) := by
  have hpi := Real.pi_pos
  show Legacy.rsunCosIncidence γ (Legacy.rsunAspectInternal (an * (180.0 / π))) φ δ T = _
  rw [rsunAspectInternal_first_quadrant h0 h1, show π / 2 - an = π - (an + π / 2) by ring]
  have hA : Real.sin (an + π / 2) ≠ 0 := by
    rw [Real.sin_add_pi_div_two]; exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  exact rsunCosIncidence_eq hγ (by linarith) (by linarith) hA hq

/-- Divergence witness (SDR-021 A): latitude 30°, slope 30°, aspect 45° (north-east), equinox
noon: the canonical value is `3/4 - √2/8`, the rsun pipeline returns `3/4 + √2/8`. -/
@[eemt_divergence] theorem rsunPipeline_witness :
    cosIncidence (π / 6) 0 0 (π / 6) (π / 4) = 3 / 4 - Real.sqrt 2 / 8 ∧
      Legacy.rsunPipelineCosIncidence (π / 6) 0 0 (π / 6) (π / 4) = 3 / 4 + Real.sqrt 2 / 8 ∧
      Legacy.rsunPipelineCosIncidence (π / 6) 0 0 (π / 6) (π / 4) ≠ cosIncidence (π / 6) 0 0 (π / 6) (π / 4) := by
  have hpi := Real.pi_pos
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hcan : ∀ a : ℝ, cosIncidence (π / 6) 0 0 (π / 6) a = 3 / 4 - Real.cos a / 4 := by
    intro a
    rw [cosIncidence_real, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_six, Real.cos_pi_div_six]
    field_simp
    nlinarith
  have hq : 0.0000000001 < |jencoQ (π / 6) (π / 6) (π / 4 + π / 2)| := by
    rw [jencoQ_real', Real.cos_add_pi_div_two, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_four]
    rw [abs_of_pos (by nlinarith)]
    nlinarith
  have hrot := rsunPipeline_eq_rotated (φ := π / 6) (δ := 0) (T := 0)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) (by positivity) (by linarith) hq
  have v1 : cosIncidence (π / 6) 0 0 (π / 6) (π / 4) = 3 / 4 - Real.sqrt 2 / 8 := by
    rw [hcan, Real.cos_pi_div_four]; ring
  have v2 : Legacy.rsunPipelineCosIncidence (π / 6) 0 0 (π / 6) (π / 4) = 3 / 4 + Real.sqrt 2 / 8 := by
    rw [hrot, hcan, Real.cos_add_pi_div_two, Real.sin_pi_div_four]; ring
  refine ⟨v1, v2, ?_⟩
  rw [v1, v2]
  intro h
  linarith

/-! ## Incidence angle output (`radiation.incidence_angle_output`, GRASS mode 1) -/

/-- B: for `s > 0` (in particular on `(0, 1]`): `0 < θ ≤ 90` (degrees). -/
theorem incidenceAngleDeg_bounds {s : ℝ} (h0 : 0 < s) :
    0 < incidenceAngleDeg s ∧ incidenceAngleDeg s ≤ 90 := by
  have hpi := Real.pi_pos
  have ha : 0 < Real.arcsin s := Real.arcsin_pos.2 h0
  have hb : Real.arcsin s ≤ π / 2 := Real.arcsin_le_pi_div_two s
  rw [incidenceAngleDeg_real]
  constructor
  · positivity
  · calc 180 / π * Real.arcsin s ≤ 180 / π * (π / 2) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 90 := by field_simp; ring

/-- L: on a horizontal surface (`s = sin h₀`, `0 < h₀ ≤ π/2`): `θ = h₀` in degrees. -/
theorem incidenceAngleDeg_flat {h : ℝ} (h0 : 0 < h) (h1 : h ≤ π / 2) :
    incidenceAngleDeg (Real.sin h) = h * (180 / π) := by
  rw [incidenceAngleDeg_real, Real.arcsin_sin (by linarith [Real.pi_pos]) h1]; ring

/-- M: strictly increasing in `s` on `(0, 1]`. -/
theorem incidenceAngleDeg_strictMonoOn : StrictMonoOn (incidenceAngleDeg : ℝ → ℝ) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have := Real.strictMonoOn_arcsin ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ hab
  simp only [incidenceAngleDeg_real]
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- W (restated): for `s ∈ [-1, 1]` (so on `(0, 1]`) `arcsin` is applied inside its domain:
`sin(arcsin s) = s`. The Float clause (`asin` of a value rounded above 1 is NaN, GRASS does not
clamp) is a vector rule: vectors keep `s ≤ 1`. -/
theorem incidenceAngleDeg_wd {s : ℝ} (h0 : -1 ≤ s) (h1 : s ≤ 1) :
    Real.sin (incidenceAngleDeg s * (π / 180)) = s := by
  have hpi := Real.pi_pos
  rw [incidenceAngleDeg_real, show 180 / π * Real.arcsin s * (π / 180) = Real.arcsin s by field_simp,
    Real.sin_arcsin h0 h1]

/-! ## The Jenco form itself (`radiation.cos_incidence_jenco`) -/

/-- E: `cos(arcsin x) = √(1 - x²)`, so `C'₃₁ = cos φ' cos δ = √(p² + q²) cos δ`. -/
theorem cosIncidenceJenco_C31 (φ δ γ an : ℝ) :
    Real.cos (Real.arcsin (jencoSinLat φ γ an)) * Real.cos δ =
      Real.sqrt (jencoP γ an ^ 2 + jencoQ φ γ an ^ 2) * Real.cos δ := by
  rw [Real.cos_arcsin, show 1 - jencoSinLat φ γ an ^ 2 = jencoP γ an ^ 2 + jencoQ φ γ an ^ 2 by
    linarith [jenco_sq_sum φ γ an]]

/-- E: the paper form `cos(T - l)` with `tan l = -p/q` equals the implemented `cos(-T - l')` with
`tan l' = p/q` (`l' = -l`, `arctan` is odd). -/
theorem cosIncidenceJenco_paper_form (p q T : ℝ) :
    Real.cos (T - Real.arctan (-p / q)) = Real.cos (-T - Real.arctan (p / q)) := by
  rw [neg_div, Real.arctan_neg, show -T - Real.arctan (p / q) = -(T - -Real.arctan (p / q)) by ring, Real.cos_neg]

/-- W (restated): `|sin φ'| ≤ 1`, so the `arcsin` of the Jenco form is applied inside its domain
(`sin(arcsin(sin φ')) = sin φ'`). The Float clause (CPU and GRASS do not clamp a value rounded
above 1; WGSL and CUDA do) is a vector rule. -/
theorem cosIncidenceJenco_wd (φ γ an : ℝ) :
    Real.sin (Real.arcsin (jencoSinLat φ γ an)) = jencoSinLat φ γ an := by
  have h := abs_le.1 (jencoSinLat_abs_le φ γ an)
  exact Real.sin_arcsin h.1 h.2

end EEMT.Radiation
