-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Climate.Temperature
/-!
# Climate family: vapour-pressure rows

Rows `climate.svp_tetens`, `climate.svp_tetens_base10`, `climate.svp_mean`,
`climate.vapour_pressure_actual_tmin`, `climate.vapour_pressure_actual_daymet`, `climate.vpd`,
`climate.svp_slope`, `climate.svp_slope_exp_fit`, `climate.dew_point`,
`climate.relative_humidity`, `climate.specific_humidity`, `climate.vapour_pressure_actual_rh`,
`climate.svp_clausius_clapeyron`.

Canonical forms: SDR-047 A (17.27), SDR-044 A (unguarded `e°`, `e_s` the mean of `e°(T_max)` and
`e°(T_min)`), SDR-008e A (one kernel in kPa), SDR-008c A (`e_a = e°(T_min)` as the proxy),
SDR-008i A (`e_a = vp / 1000` from Daymet), SDR-045 S (`Δ = 0.04145 e^{0.06088 T}`).

Float/ℝ differences: `x / 0` (at `T = -237.3`, `S_flat = 0`, `e_s = 0`), `log` of a non-positive
number (dew point at `e_a ≤ 0`) and `rpow` with a negative base never occur at a vector point:
the registry domains exclude them.
-/
namespace EEMT.Climate
open Real Set Filter Topology

/-! ## `climate.svp_tetens` -/

@[eemt_helper] theorem tetens_denom_pos {T : ℝ} (h : -237.3 < T) : 0 < T + 237.3 := by linarith

/-- W (restated): the Tetens exponent is a true division for `T ≠ -237.3`. -/
theorem svp_tetensExponent_mul {T : ℝ} (hT : T + 237.3 ≠ 0) :
    tetensExponent T * (T + 237.3) = 17.27 * T := by
  rw [tetensExponent_real]; field_simp

theorem svp_pos (T : ℝ) : 0 < svp T := by rw [svp_real]; positivity

/-- L: `e°(0) = 0.6108` kPa. -/
theorem svp_zero : svp (0 : ℝ) = 0.6108 := by rw [svp_real]; simp

/-- The Tetens exponent is strictly increasing on `T > -237.3`. -/
@[eemt_helper] theorem tetensExp_lt {a b : ℝ} (ha : -237.3 < a) (hab : a < b) :
    17.27 * a / (a + 237.3) < 17.27 * b / (b + 237.3) := by
  have h1 : 0 < a + 237.3 := by linarith
  have h2 : 0 < b + 237.3 := by linarith
  rw [div_lt_div_iff₀ h1 h2]; nlinarith

/-- M: strictly increasing on `T > -237.3`. -/
theorem svp_strictMonoOn : StrictMonoOn (svp : ℝ → ℝ) (Ioi (-237.3)) := by
  intro a ha b _ hab
  simp only [svp_real]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (tetensExp_lt ha hab)) (by norm_num)

/-- B: positive everywhere, and on the working range `[-60, 60]` between its endpoint values. -/
theorem svp_bounds :
    (∀ T : ℝ, 0 < svp T) ∧
      (∀ T : ℝ, -60 ≤ T → T ≤ 60 → svp (-60) ≤ svp T ∧ svp T ≤ svp 60) := by
  refine ⟨svp_pos, fun T h1 h2 => ⟨?_, ?_⟩⟩
  · exact svp_strictMonoOn.monotoneOn (show (-237.3 : ℝ) < -60 by norm_num)
      (show (-237.3 : ℝ) < T by linarith) h1
  · exact svp_strictMonoOn.monotoneOn (show (-237.3 : ℝ) < T by linarith)
      (show (-237.3 : ℝ) < 60 by norm_num) h2

/-- The derivative of `e°` (used for convexity and for `climate.svp_slope`). -/
theorem svp_hasDerivAt {T : ℝ} (hT : T + 237.3 ≠ 0) :
    HasDerivAt svp (17.27 * 237.3 * svp T / (T + 237.3) ^ 2) T := by
  have hf : (svp : ℝ → ℝ) = fun x => 0.6108 * Real.exp (17.27 * x / (x + 237.3)) :=
    funext svp_real
  have h1 : HasDerivAt (fun x : ℝ => 17.27 * x) 17.27 T := by
    simpa using (hasDerivAt_id' T).const_mul 17.27
  have h2 : HasDerivAt (fun x : ℝ => x + 237.3) 1 T := (hasDerivAt_id' T).add_const 237.3
  have h4 := ((h1.div h2 hT).exp).const_mul 0.6108
  convert h4 using 1
  rw [svp_real]; simp only [Pi.div_apply]; field_simp; ring

/-- `e°(T) / (T + 237.3)²` is strictly increasing on `(-237.3, 1811.7)` (there
`T + 237.3 < 17.27 · 237.3 / 2`). -/
theorem svp_div_sq_strictMonoOn :
    StrictMonoOn (fun T : ℝ => svp T / (T + 237.3) ^ 2) (Ioo (-237.3) 1811.7) := by
  intro a ha b hb hab
  obtain ⟨ha1, _⟩ := ha
  obtain ⟨_, hb2⟩ := hb
  simp only [svp_real]
  have hx0 : 0 < a + 237.3 := by linarith
  have hy0 : 0 < b + 237.3 := by linarith
  have hr : 1 < (b + 237.3) / (a + 237.3) := by rw [one_lt_div hx0]; linarith
  have hlog : Real.log ((b + 237.3) / (a + 237.3)) < (b + 237.3) / (a + 237.3) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) hr.ne'
  have hd : 17.27 * b / (b + 237.3) - 17.27 * a / (a + 237.3) =
      17.27 * 237.3 * (b - a) / ((a + 237.3) * (b + 237.3)) := by field_simp; ring
  have hle : 2 * ((b + 237.3) / (a + 237.3) - 1) ≤
      17.27 * 237.3 * (b - a) / ((a + 237.3) * (b + 237.3)) := by
    have e : 2 * ((b + 237.3) / (a + 237.3) - 1) = 2 * (b - a) / (a + 237.3) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ hx0 (by positivity)]
    have hba : 0 < b - a := by linarith
    have : 0 < (b - a) * (a + 237.3) := mul_pos hba hx0
    nlinarith
  have hkey : 2 * Real.log ((b + 237.3) / (a + 237.3)) <
      17.27 * b / (b + 237.3) - 17.27 * a / (a + 237.3) := by rw [hd]; linarith
  have hsq : ((b + 237.3) / (a + 237.3)) ^ 2 =
      Real.exp (2 * Real.log ((b + 237.3) / (a + 237.3))) := by
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity)]; ring
  have hexp : ((b + 237.3) / (a + 237.3)) ^ 2 <
      Real.exp (17.27 * b / (b + 237.3) - 17.27 * a / (a + 237.3)) := by
    rw [hsq]; exact Real.exp_lt_exp.mpr hkey
  have e1 : Real.exp (17.27 * b / (b + 237.3)) = Real.exp (17.27 * a / (a + 237.3)) *
      Real.exp (17.27 * b / (b + 237.3) - 17.27 * a / (a + 237.3)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : (b + 237.3) ^ 2 = ((b + 237.3) / (a + 237.3)) ^ 2 * (a + 237.3) ^ 2 := by
    field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity), e1, e2]
  have hE := Real.exp_pos (17.27 * a / (a + 237.3))
  have hA : 0 < (a + 237.3) ^ 2 := by positivity
  have := mul_lt_mul_of_pos_left hexp (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 0.6108) hE) hA)
  nlinarith [this]

/-- `e°` is convex on the working range `[-60, 60]`. -/
theorem svp_convexOn : ConvexOn ℝ (Icc (-60 : ℝ) 60) (svp : ℝ → ℝ) := by
  have hne : ∀ x : ℝ, -60 ≤ x → x + 237.3 ≠ 0 := fun x hx => (by linarith : (0 : ℝ) < x + 237.3).ne'
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · intro x hx; exact (svp_hasDerivAt (hne x hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (svp_hasDerivAt (hne x hx.1.le)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(svp_hasDerivAt (hne a ha.1.le)).deriv, (svp_hasDerivAt (hne b hb.1.le)).deriv]
    have h := svp_div_sq_strictMonoOn.monotoneOn
      (show a ∈ Ioo (-237.3 : ℝ) 1811.7 from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
      (show b ∈ Ioo (-237.3 : ℝ) 1811.7 from ⟨by linarith [hb.1], by linarith [hb.2]⟩) hab
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- `e°` is convex on `(-237.3, 1811.7)`, the whole range where `e°/(T + 237.3)²` increases. -/
theorem svp_convexOn_Ioo : ConvexOn ℝ (Ioo (-237.3 : ℝ) 1811.7) (svp : ℝ → ℝ) := by
  have hne : ∀ x : ℝ, -237.3 < x → x + 237.3 ≠ 0 := fun x hx =>
    (by linarith : (0 : ℝ) < x + 237.3).ne'
  apply MonotoneOn.convexOn_of_deriv (convex_Ioo _ _)
  · intro x hx; exact (svp_hasDerivAt (hne x hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (svp_hasDerivAt (hne x hx.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro a ha b hb hab
    rw [(svp_hasDerivAt (hne a ha.1)).deriv, (svp_hasDerivAt (hne b hb.1)).deriv]
    have h := svp_div_sq_strictMonoOn.monotoneOn ha hb hab
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- B: midpoint convexity on `[-60, 60]` (FAO-56: `e°(T_mean)` underestimates the mean of
`e°(T_max)` and `e°(T_min)`). -/
theorem svp_midpoint_le {a b : ℝ} (ha : a ∈ Icc (-60 : ℝ) 60) (hb : b ∈ Icc (-60 : ℝ) 60) :
    svp ((a + b) / 2) ≤ (svp a + svp b) / 2 := by
  have h := svp_convexOn.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h; linarith

/-- U: kPa, hPa and Pa forms differ by exact powers of ten. -/
@[eemt_unit_bridge] theorem svp_units (T x : ℝ) :
    (Units.Qty.of (svp T) Units.kilopascal).valIn Units.hectopascal =
        6.108 * Real.exp (17.27 * T / (T + 237.3)) ∧
      (Units.Qty.of (svp T) Units.kilopascal).valIn Units.pascal =
        610.8 * Real.exp (17.27 * T / (T + 237.3)) ∧
      6.108 * Real.exp x = 10 * (0.6108 * Real.exp x) ∧
      610.8 * Real.exp x = 1000 * (0.6108 * Real.exp x) := by
  simp only [Units.Qty.valIn, Units.Qty.of_si, Units.kilopascal, Units.hectopascal, Units.pascal,
    svp_real]
  refine ⟨by ring, by ring, by ring, by ring⟩

namespace Doc
/-- docs/algorithms/climate-integration.md:311: `611 exp(17.27 T / (T + 237.3))` Pa. -/
noncomputable def svpDocsPa (T : ℝ) : ℝ := 611 * Real.exp (17.27 * T / (T + 237.3))
/-- FAO-56 Eq. 48 coefficient: `0.611 exp(17.27 T / (T + 237.3))` kPa. -/
noncomputable def svpFao48 (T : ℝ) : ℝ := 0.611 * Real.exp (17.27 * T / (T + 237.3))
end Doc

/-- E: the docs Pa form is `(611/610.8) · 1000 · e°`, the factor exceeding 1 by `0.2/610.8`; the
FAO-56 Eq. 48 form is `(0.611/0.6108) · e°`. -/
theorem svp_doc_forms (T : ℝ) :
    Doc.svpDocsPa T = 611 / 610.8 * 1000 * svp T ∧ 611 / 610.8 - 1 = (0.2 : ℝ) / 610.8 ∧
      Doc.svpFao48 T = 0.611 / 0.6108 * svp T := by
  simp only [Doc.svpDocsPa, Doc.svpFao48, svp_real]
  refine ⟨by ring, by norm_num, by ring⟩

@[eemt_helper] theorem svpGuarded_eq (T : ℝ) : Legacy.svpGuarded T = if 0 < T then svp T else 0 := by
  rw [Legacy.svpGuarded_real, svp_real]

/-- Finding (legacy guard, SDR-044): `if(T > 0, e°(T), 0)` equals `e°` for `T > 0`, is `0 < e°(T)`
for `T ≤ 0`, is monotone, and is not continuous at 0. -/
@[eemt_divergence] theorem svpGuarded_diverges :
    (∀ T : ℝ, 0 < T → Legacy.svpGuarded T = svp T) ∧
      (∀ T : ℝ, T ≤ 0 → Legacy.svpGuarded T = 0 ∧ 0 < svp T) ∧
      Monotone (Legacy.svpGuarded : ℝ → ℝ) ∧
      ¬ ContinuousAt (Legacy.svpGuarded : ℝ → ℝ) 0 := by
  refine ⟨fun T hT => by rw [svpGuarded_eq, ite_eq_left hT],
    fun T hT => ⟨by rw [svpGuarded_eq, ite_eq_right (not_lt.mpr hT)], svp_pos T⟩, ?_, ?_⟩
  · intro a b hab
    simp only [svpGuarded_eq]
    split_ifs with h1 h2 h2
    · exact svp_strictMonoOn.monotoneOn (show (-237.3 : ℝ) < a by linarith)
        (show (-237.3 : ℝ) < b by linarith) hab
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact (svp_pos b).le
    · exact le_refl _
  · intro hc
    have h0 : Legacy.svpGuarded (0 : ℝ) = 0 := by rw [svpGuarded_eq, ite_eq_right (lt_irrefl _)]
    have ht := hc.tendsto
    rw [h0] at ht
    have hev := ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 0.3))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hx : dist (ε / 2) (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
    have h1 := hball hx
    rw [svpGuarded_eq, ite_eq_left (half_pos hε)] at h1
    have h2 : svp 0 < svp (ε / 2) := svp_strictMonoOn (show (-237.3 : ℝ) < 0 by norm_num)
      (show (-237.3 : ℝ) < ε / 2 by linarith) (half_pos hε)
    rw [svp_zero] at h2
    have : svp (ε / 2) < 0.3 := h1
    linarith

/-- X (SDR-047 A): the supplement as printed (12.27) divides the canonical kernel by
`exp(5 T / (T + 237.3))`: lower for every `T > 0`, equal at 0. -/
@[eemt_divergence] theorem svpPrinted12_diverges :
    (∀ T : ℝ, Legacy.svpPrinted12 T / svp T = Real.exp (-5 * T / (T + 237.3))) ∧
      (∀ T : ℝ, 0 < T → Legacy.svpPrinted12 T < svp T) ∧
      Legacy.svpPrinted12 (0 : ℝ) = svp 0 := by
  refine ⟨fun T => ?_, fun T hT => ?_, ?_⟩
  · rw [Legacy.svpPrinted12_real, svp_real, mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]
    congr 1; ring
  · rw [Legacy.svpPrinted12_real, svp_real]
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    apply Real.exp_lt_exp.mpr
    have hx : 0 < T + 237.3 := by linarith
    rw [div_lt_div_iff_of_pos_right hx]; linarith
  · rw [Legacy.svpPrinted12_real, svp_real]; simp

/-! ## `log 10` enclosure (for the base-10 Tetens form) -/

/-- `2.302584 < log 10 < 2.302586`, from `log 2` (Mathlib, 9 digits) and the series of
`log (1 - 1/5)` to eight terms. -/
@[eemt_helper] theorem log_ten_bounds : 2.302584 < Real.log 10 ∧ Real.log 10 < 2.302586 := by
  have h10 : Real.log 10 = 3 * Real.log 2 - Real.log (1 - 1 / 5) := by
    have : (10 : ℝ) = 2 ^ 3 * (1 - 1 / 5)⁻¹ := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_inv]
    push_cast; ring
  have hs := Real.abs_log_sub_add_sum_range_le (x := 1 / 5) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  norm_num at hs
  rw [abs_le] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rw [h10]
  constructor <;> linarith

/-! ## `climate.svp_tetens_base10` (legacy hPa form) -/

/-- W (restated): the exponent is a true division for `T ≠ -237.3`; the base 10 is positive, so
`rpow` is `exp (log 10 · y)` for every real exponent. -/
@[eemt_helper] theorem svpBase10_exponent_mul_aux {T : ℝ} (hT : 237.3 + T ≠ 0) :
    7.5 * T / (237.3 + T) * (237.3 + T) = 7.5 * T := by field_simp

/-- W (restated, through the kernel): `Legacy.svpBase10 T = 6.11 · 10^(7.5 T / (237.3 + T))` and the
exponent is a true division for `T ≠ -237.3`; the base 10 is positive, so `rpow` is
`exp (log 10 · y)` for every real exponent. -/
theorem svpBase10_exponent_mul {T : ℝ} (hT : 237.3 + T ≠ 0) :
    Legacy.svpBase10 T = 6.11 * (10 : ℝ) ^ (7.5 * T / (237.3 + T)) ∧
      7.5 * T / (237.3 + T) * (237.3 + T) = 7.5 * T :=
  ⟨Legacy.svpBase10_real T, svpBase10_exponent_mul_aux hT⟩

/-- E: `6.11 · 10^(7.5 T / (237.3 + T)) = 6.11 · exp(7.5 · log 10 · T / (237.3 + T))`. -/
theorem svpBase10_eq_exp (T : ℝ) :
    Legacy.svpBase10 T = 6.11 * Real.exp (7.5 * Real.log 10 * T / (237.3 + T)) := by
  rw [Legacy.svpBase10_real, Real.rpow_def_of_pos (by norm_num)]
  congr 2; ring

/-- E: the base-10 exponent coefficient `7.5 · ln 10 = 17.2694…` is within `7e-4` of 17.27. -/
@[eemt_helper] theorem svpBase10_coeff_close_aux : |7.5 * Real.log 10 - 17.27| < 7e-4 := by
  obtain ⟨L1, L2⟩ := log_ten_bounds
  rw [abs_lt]; constructor <;> norm_num <;> linarith

/-- E (through the kernel): the legacy base-10 form is `6.11 exp(k T / (237.3 + T))` with
`k = 7.5 · ln 10 = 17.2694…`, within `7e-4` of 17.27. -/
theorem svpBase10_coeff_close (T : ℝ) :
    Legacy.svpBase10 T = 6.11 * Real.exp (7.5 * Real.log 10 * T / (237.3 + T)) ∧
      |7.5 * Real.log 10 - 17.27| < 7e-4 :=
  ⟨svpBase10_eq_exp T, svpBase10_coeff_close_aux⟩

/-- M: strictly increasing on `T > -237.3`. -/
theorem svpBase10_strictMonoOn : StrictMonoOn (Legacy.svpBase10 : ℝ → ℝ) (Ioi (-237.3)) := by
  intro a ha b _ hab
  simp only [Legacy.svpBase10_real]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have ha' : -237.3 < a := ha
  have h1 : 0 < 237.3 + a := by linarith
  have h2 : 0 < 237.3 + b := by linarith
  rw [div_lt_div_iff₀ h1 h2]; nlinarith

/-- B: on `[-40, 50]` the base-10 hPa form is 0.02 % to 0.05 % above ten times the canonical kPa
kernel. -/
theorem svpBase10_ratio {T : ℝ} (h1 : -40 ≤ T) (h2 : T ≤ 50) :
    1.0002 ≤ Legacy.svpBase10 T / (10 * svp T) ∧ Legacy.svpBase10 T / (10 * svp T) ≤ 1.0005 := by
  obtain ⟨L1, L2⟩ := log_ten_bounds
  have hx : 0 < T + 237.3 := by linarith
  set u := T / (T + 237.3) with hu
  have hu1 : -0.2028 ≤ u := by rw [hu, le_div_iff₀ hx]; linarith
  have hu2 : u ≤ 0.1741 := by rw [hu, div_le_iff₀ hx]; linarith
  set d := 7.5 * Real.log 10 - 17.27 with hd
  have hd1 : -0.00063 ≤ d := by rw [hd]; linarith
  have hd2 : d ≤ 0 := by rw [hd]; linarith
  set y := d * u with hy
  have hy1 : -0.00011 ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ 0.000128 := by rw [hy]; nlinarith
  have hratio : Legacy.svpBase10 T / (10 * svp T) = 6.11 / 6.108 * Real.exp y := by
    rw [svpBase10_eq_exp, svp_real, hy, hd, hu]
    have hx' : T + 237.3 ≠ 0 := hx.ne'
    have e : 7.5 * Real.log 10 * T / (237.3 + T) =
        17.27 * T / (T + 237.3) + (7.5 * Real.log 10 - 17.27) * (T / (T + 237.3)) := by
      rw [add_comm (237.3 : ℝ) T]; field_simp; ring
    rw [e, Real.exp_add]; field_simp; norm_num
  rw [hratio]
  have hE := Real.exp_pos y
  have hlow := Real.add_one_le_exp y
  have hup : Real.exp y * (1 - y) ≤ 1 := by
    have h := Real.add_one_le_exp (-y)
    have e : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  constructor <;> nlinarith

/-- Finding: reemt.sh:171 closes the exponent's parenthesis early. At `T = 5` the legacy value
exceeds `10³⁵` hPa while the intended base-10 form is below 9 hPa. -/
@[eemt_divergence] theorem vpLocReemt_diverges :
    (10 : ℝ) ^ 35 < Legacy.vpLocReemt 5 ∧ Legacy.svpBase10 (5 : ℝ) < 9 := by
  constructor
  · rw [Legacy.vpLocReemt_real]
    have e : (7.5 : ℝ) * 5 = 37.5 := by norm_num
    rw [e]
    have h1 : (10 : ℝ) ^ (37 : ℝ) ≤ (10 : ℝ) ^ (37.5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ^ (37 : ℝ) = 10 ^ (37 : ℕ) := by
      rw [show (37 : ℝ) = ((37 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at h1
    have h4 : (6.11 : ℝ) * ((10 : ℝ) ^ (37 : ℕ) / (237.3 + 5)) ≤
        6.11 * ((10 : ℝ) ^ (37.5 : ℝ) / (237.3 + 5)) := by gcongr
    have h5 : (10 : ℝ) ^ 35 < 6.11 * ((10 : ℝ) ^ (37 : ℕ) / (237.3 + 5)) := by norm_num
    linarith
  · rw [Legacy.svpBase10_real]
    have hexp : (7.5 : ℝ) * 5 / (237.3 + 5) < 1 / 6 := by norm_num
    have h1 : (10 : ℝ) ^ ((7.5 : ℝ) * 5 / (237.3 + 5)) < (10 : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    have h2 : (10 : ℝ) ^ ((1 : ℝ) / 6) < 1.47 := by
      by_contra h
      have h3 : (1.47 : ℝ) ^ 6 ≤ ((10 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 6
      rw [← Real.rpow_mul_natCast (by norm_num)] at h3
      norm_num at h3
    linarith

end EEMT.Climate
