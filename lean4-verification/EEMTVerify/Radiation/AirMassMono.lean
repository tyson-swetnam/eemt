-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Beam
/-!
# Optical air mass: monotone in the solar altitude (`radiation.optical_air_mass`)

For fixed elevation, `h ↦ m(h, z)` is strictly decreasing on `[0, 1.57]`. Not on all of
`[0, π/2]`: the registry records (do_not_plan) that at `z = 0` the air mass has its minimum at
`h = 1.57034` and rises by `1.04e-7` up to `π/2`, because the refracted altitude passes `π/2`.

Proof: `m = (p/p₀) / g(h_ref)` with `g(u) = sin u + 0.50572 (u·180/π + 6.07995)^(-1.6364)`.
`h ↦ h_ref` is strictly increasing (`refractedAltitude_strictMonoOn`) and maps `[0, 1.57]` into
`[0, 1.5702]`; on `[0, 1.5702]`, `g' = cos u - K B^(-2.6364) > 0` with `K = 0.50572·1.6364·180/π`
and `B = u·180/π + 6.07995`, shown on five sub-intervals from `B^(-2.6364) ≤ B^(-5/2)` and
elementary lower bounds of `cos` (`1 - u²/2 ≤ cos u`; `cos u = sin(π/2 - u) > x - x³/6`).
-/
namespace EEMT.Radiation
open Real

/-- The air-mass denominator as a function of the refracted altitude `u`. -/
noncomputable def airMassDenom (u : ℝ) : ℝ :=
  Real.sin u + 0.50572 * (u * (180 / π) + 6.07995) ^ (-1.6364 : ℝ)

theorem airMassDenom_hasDerivAt {u : ℝ} (hu : 0 < u * (180 / π) + 6.07995) :
    HasDerivAt airMassDenom (Real.cos u + 0.50572 * (180 / π * (-1.6364) *
      (u * (180 / π) + 6.07995) ^ ((-1.6364 : ℝ) - 1))) u := by
  have h1 : HasDerivAt (fun u : ℝ => u * (180 / π) + 6.07995) (180 / π) u := by
    simpa using ((hasDerivAt_id u).mul_const (180 / π)).add_const 6.07995
  exact (Real.hasDerivAt_sin u).add ((h1.rpow_const (p := (-1.6364 : ℝ)) (Or.inl hu.ne')).const_mul 0.50572)

/-- `B^(-2.6364) ≤ 1 / (b₀² r)` for `B ≥ b₀ ≥ 1` and `0 < r ≤ √b₀`. -/
@[eemt_helper] theorem rpow_neg_26364_le {B b0 r : ℝ} (hb0 : 1 ≤ b0) (hB : b0 ≤ B) (hr : 0 < r) (hr2 : r ^ 2 ≤ b0) :
    B ^ ((-1.6364 : ℝ) - 1) ≤ 1 / (b0 ^ 2 * r) := by
  have hB1 : 1 ≤ B := le_trans hb0 hB
  have hB0 : 0 < B := by linarith
  have e1 : B ^ ((-1.6364 : ℝ) - 1) ≤ B ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have e2 : B ^ (-(5 / 2 : ℝ)) = 1 / (B ^ 2 * Real.sqrt B) := by
    rw [Real.rpow_neg hB0.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hB0,
      Real.rpow_two, ← Real.sqrt_eq_rpow, one_div]
  have hs : r ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (le_trans hr2 hB)
  have hden : b0 ^ 2 * r ≤ B ^ 2 * Real.sqrt B := by
    have : b0 ^ 2 ≤ B ^ 2 := by nlinarith
    exact mul_le_mul this hs hr.le (by positivity)
  rw [e2] at e1
  exact le_trans e1 (one_div_le_one_div_of_le (by positivity) hden)

/-- `cos u ≥ 3/4 (π/2 - u)` for `π/2 - 1 ≤ u < π/2`. -/
@[eemt_helper] theorem cos_ge_of_near_halfPi {u : ℝ} (h0 : π / 2 - 1 ≤ u) (h1 : u < π / 2) :
    3 / 4 * (π / 2 - u) ≤ Real.cos u := by
  have hx0 : 0 < π / 2 - u := by linarith
  have hx1 : π / 2 - u ≤ 1 := by linarith
  have h := Real.sin_gt_sub_cube hx0
  rw [Real.sin_pi_div_two_sub] at h
  nlinarith [mul_le_mul hx1 hx1 hx0.le zero_le_one, sq_nonneg (π / 2 - u)]

/-- `g' > 0` on `(0, 1.5702)`, stated on the expanded derivative (no project definition): a
helper of `airMassDenom_strictMonoOn`. -/
@[eemt_helper] theorem airMassDenom_deriv_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1.5702) :
    0 < Real.cos u + 0.50572 * (180 / π * (-1.6364) * (u * (180 / π) + 6.07995) ^ ((-1.6364 : ℝ) - 1)) := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  have hpi := Real.pi_pos
  have hk1 : 180 / π < 57.296 := by rw [div_lt_iff₀ hpi]; linarith
  have hk0 : 57.29 < 180 / π := by rw [lt_div_iff₀ hpi]; linarith
  set B := u * (180 / π) + 6.07995 with hBdef
  set P := B ^ ((-1.6364 : ℝ) - 1)
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  -- the negative term is at most `0.50572 · 1.6364 · 57.296 · P`
  have key : ∀ c e : ℝ, 0.50572 * 1.6364 * 57.296 * e < c → P ≤ e → c ≤ Real.cos u →
      0 < Real.cos u + 0.50572 * (180 / π * (-1.6364) * P) := by
    intro c e hce hPe hc
    have : 180 / π * P ≤ 57.296 * e := mul_le_mul hk1.le hPe hP0 (by norm_num)
    nlinarith
  have hcos_sq : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  rcases le_or_gt u 0.5 with ha | ha
  · -- [0, 0.5]: cos ≥ 0.875, B ≥ 6
    refine key 0.875 (1 / (6 ^ 2 * 2.4)) (by norm_num) (rpow_neg_26364_le (by norm_num) ?_ (by norm_num) (by norm_num)) (by nlinarith)
    have : 0 ≤ u * (180 / π) := by positivity
    linarith
  rcases le_or_gt u 1.2 with hb | hb
  · -- [0.5, 1.2]: cos ≥ 0.28, B ≥ 34
    refine key 0.28 (1 / (34 ^ 2 * 5.8)) (by norm_num) (rpow_neg_26364_le (by norm_num) ?_ (by norm_num) (by norm_num)) (by nlinarith)
    nlinarith
  have hnear : π / 2 - 1 ≤ u := by linarith
  have hc := cos_ge_of_near_halfPi hnear (by linarith)
  rcases le_or_gt u 1.49 with hc1 | hc1
  · -- [1.2, 1.49]: cos ≥ 0.06, B ≥ 74
    refine key 0.06 (1 / (74 ^ 2 * 8.6)) (by norm_num) (rpow_neg_26364_le (by norm_num) ?_ (by norm_num) (by norm_num)) (by linarith)
    nlinarith
  rcases le_or_gt u 1.55 with hd | hd
  · -- [1.49, 1.55]: cos ≥ 0.015, B ≥ 91
    refine key 0.015 (1 / (91 ^ 2 * 9.5)) (by norm_num) (rpow_neg_26364_le (by norm_num) ?_ (by norm_num) (by norm_num)) (by linarith)
    nlinarith
  · -- [1.55, 1.5702): cos ≥ 3/4 (π/2 - u) is too weak here; use sin x > x - x³/4 directly
    have hx0 : 0 < π / 2 - u := by linarith
    have hs := Real.sin_gt_sub_cube hx0
    rw [Real.sin_pi_div_two_sub] at hs
    have hx2 : π / 2 - u ≤ 0.021 := by linarith
    have hcos : 0.000595 ≤ Real.cos u := by
      nlinarith [mul_le_mul hx2 hx2 hx0.le (by norm_num : (0 : ℝ) ≤ 0.021),
        mul_nonneg (mul_nonneg hx0.le hx0.le) hx0.le]
    refine key 0.000595 (1 / (94 ^ 2 * 9.69)) (by norm_num) (rpow_neg_26364_le (by norm_num) ?_ (by norm_num) (by norm_num)) hcos
    nlinarith

theorem airMassDenom_strictMonoOn : StrictMonoOn airMassDenom (Set.Icc 0 1.5702) := by
  have hpi := Real.pi_pos
  have hB : ∀ u ∈ Set.Icc (0 : ℝ) 1.5702, 0 < u * (180 / π) + 6.07995 := by
    intro u hu
    have : 0 ≤ u * (180 / π) := mul_nonneg hu.1 (by positivity)
    linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1.5702)
  · intro u hu
    exact (airMassDenom_hasDerivAt (hB u hu)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(airMassDenom_hasDerivAt (hB u (Set.Ioo_subset_Icc_self hu))).deriv]
    exact airMassDenom_deriv_pos hu.1 hu.2

/-- `h_ref` maps `[0, 1.57]` into `[0, 1.5702]`. -/
theorem refractedAltitude_mem {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1.57) :
    refractedAltitude h ∈ Set.Icc (0 : ℝ) 1.5702 := by
  obtain ⟨hp, hle⟩ := refractionCorrection_bounds h0
  rw [refractedAltitude_real']
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt h 1.5 with h15 | h15
  · linarith
  · have hmono := refractionCorrection_strictAntiOn.antitoneOn (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1.5))
      (Set.mem_Ici.2 h0) h15.le
    have h15v : refractionCorrection (1.5 : ℝ) ≤ 0.0002 := by
      rw [refractionCorrection_real]; norm_num
    linarith

/-- M: for fixed `z`, `h ↦ m(h, z)` is strictly decreasing on `[0, 1.57]`. -/
theorem opticalAirMass_strictAntiOn_h (z : ℝ) :
    StrictAntiOn (fun h => opticalAirMass h z) (Set.Icc 0 1.57) := by
  have hpi := Real.pi_gt_d2
  intro a ha b hb hab
  have hra := refractedAltitude_mem ha.1 ha.2
  have hrb := refractedAltitude_mem hb.1 hb.2
  have hlt := refractedAltitude_strictMonoOn (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hb.1) hab
  have hg := airMassDenom_strictMonoOn hra hrb hlt
  obtain ⟨-, -, hda⟩ := opticalAirMass_wd ha.1 (by linarith [ha.2])
  have hp := (pressureCorrection_bounds z).1
  simp only [opticalAirMass_real, ← pressureCorrection_real]
  simp only [airMassDenom] at hg
  exact div_lt_div_of_pos_left hp hda hg

/-- `B^(209/128) ≥ 1714` for `B ≥ 96.07` (`209/128 = 3/2 + 1/8 + 1/128`; `√B ≥ 9.8`,
`B^(1/8) ≥ 1.76`, `B^(1/128) ≥ 1.0356`). -/
@[eemt_helper] theorem rpow_209_128_ge {B : ℝ} (hB : 96.07 ≤ B) : 1714 ≤ B ^ ((209 : ℝ) / 128) := by
  have hB0 : 0 < B := by linarith
  have e : ((209 : ℝ) / 128) = 3 / 2 + ((8 : ℕ) : ℝ)⁻¹ + ((128 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e, Real.rpow_add hB0, Real.rpow_add hB0]
  have h1 : 941 ≤ B ^ ((3 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hB0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have : 9.8 ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  have root : ∀ (r : ℝ) (n : ℕ), 0 ≤ r → n ≠ 0 → r ^ n ≤ B → r ≤ B ^ ((n : ℝ)⁻¹) := by
    intro r n hr hn hle
    calc r = (r ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hr hn).symm
      _ ≤ B ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hle (by positivity)
  have h2 : 1.76 ≤ B ^ (((8 : ℕ) : ℝ)⁻¹) := root 1.76 8 (by norm_num) (by norm_num) (by norm_num; linarith)
  have h3 : 1.0356 ≤ B ^ (((128 : ℕ) : ℝ)⁻¹) :=
    root 1.0356 128 (by norm_num) (by norm_num) (by norm_num; linarith)
  calc (1714 : ℝ) ≤ 941 * 1.76 * 1.0356 := by norm_num
    _ ≤ B ^ ((3 : ℝ) / 2) * B ^ (((8 : ℕ) : ℝ)⁻¹) * B ^ (((128 : ℕ) : ℝ)⁻¹) :=
      mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num) (by positivity)

/-- L: at the zenith and sea level the air mass is within `3e-4` of 1 (value 0.9997121; it is
below 1 because the refracted altitude passes `π/2`). -/
theorem opticalAirMass_zenith_close : |opticalAirMass (π / 2) (0 : ℝ) - 1| < 3e-4 := by
  have hpi := Real.pi_gt_d2
  obtain ⟨hp, -⟩ := refractionCorrection_bounds (h := π / 2) (by positivity)
  have hdl : refractionCorrection (π / 2) ≤ 0.0002 := by
    have hmono := refractionCorrection_strictAntiOn.antitoneOn
      (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1.5)) (Set.mem_Ici.2 (by positivity))
      (by linarith : (1.5 : ℝ) ≤ π / 2)
    have h15v : refractionCorrection (1.5 : ℝ) ≤ 0.0002 := by
      rw [refractionCorrection_real]; norm_num
    linarith
  rw [opticalAirMass_real, show -((0 : ℝ) / 8434.5) = 0 by norm_num, Real.exp_zero]
  have hu : refractedAltitude (π / 2) = refractionCorrection (π / 2) + π / 2 := by
    rw [refractedAltitude_real', add_comm]
  set d := refractionCorrection (π / 2)
  have hs1 : Real.sin (refractedAltitude (π / 2)) ≤ 1 := Real.sin_le_one _
  have hs0 : 1 - 0.00000002 ≤ Real.sin (refractedAltitude (π / 2)) := by
    rw [hu, Real.sin_add_pi_div_two]
    have := Real.one_sub_sq_div_two_le_cos (x := d)
    nlinarith
  have hB : 96.07 ≤ refractedAltitude (π / 2) * (180 / π) + 6.07995 := by
    have h90 : π / 2 * (180 / π) = 90 := by field_simp; ring
    have : 0 ≤ d * (180 / π) := by positivity
    rw [hu, add_mul, h90]
    linarith
  set B := refractedAltitude (π / 2) * (180 / π) + 6.07995
  have hP : B ^ (-1.6364 : ℝ) ≤ 1 / 1714 := by
    have hB1 : (1 : ℝ) ≤ B := by linarith
    calc B ^ (-1.6364 : ℝ) ≤ B ^ (-((209 : ℝ) / 128)) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      _ = 1 / B ^ ((209 : ℝ) / 128) := by rw [Real.rpow_neg (by linarith), one_div]
      _ ≤ 1 / 1714 := one_div_le_one_div_of_le (by norm_num) (rpow_209_128_ge hB)
  have hP0 : 0 ≤ B ^ (-1.6364 : ℝ) := Real.rpow_nonneg (by linarith) _
  set D := Real.sin (refractedAltitude (π / 2)) + 0.50572 * B ^ (-1.6364 : ℝ) with hDdef
  have hD0 : 0 < D := by rw [hDdef]; linarith
  have hD1 : D ≤ 1 + 0.50572 / 1714 := by rw [hDdef]; linarith
  have hD2 : 1 - 0.00000002 ≤ D := by rw [hDdef]; linarith
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hD0]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD0]; nlinarith

end EEMT.Radiation
