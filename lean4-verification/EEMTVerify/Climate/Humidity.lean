-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Climate.Vapour
/-!
# Climate family: humidity rows built on the Tetens kernel

Rows `climate.svp_mean`, `climate.vapour_pressure_actual_tmin`,
`climate.vapour_pressure_actual_daymet`, `climate.vpd`, `climate.vapour_pressure_actual_rh`,
`climate.relative_humidity`, `climate.specific_humidity`, `climate.dew_point`, `climate.svp_slope`,
`climate.svp_slope_exp_fit`, `climate.svp_clausius_clapeyron`.
-/
namespace EEMT.Climate
open Real Set Filter Topology

/-! ## `climate.svp_mean` -/

/-- B: the mean saturation vapour pressure lies between `e°(T_min)` and `e°(T_max)`. -/
theorem svpMean_between {a b : ℝ} (ha : -237.3 < a) (hab : a ≤ b) :
    svp a ≤ svpMean a b ∧ svpMean a b ≤ svp b := by
  have h := svp_strictMonoOn.monotoneOn ha (show (-237.3 : ℝ) < b by linarith) hab
  rw [svpMean_real]; constructor <;> linarith

/-- B: on `[-60, 60]`, `e°(T_mean) ≤ e_s` (midpoint convexity of `e°`). -/
theorem svpMean_ge_svp_mean {a b : ℝ} (ha : a ∈ Icc (-60 : ℝ) 60) (hb : b ∈ Icc (-60 : ℝ) 60) :
    svp (meanTemp a b) ≤ svpMean a b := by
  rw [meanTemp_real, svpMean_real]
  have := svp_midpoint_le ha hb
  linarith

/-- L: equal extremes give `e°` itself. -/
theorem svpMean_self (a : ℝ) : svpMean a a = svp a := by rw [svpMean_real]; ring

/-- B (Jensen, the range of the folded pet row): for `T_min, T_max ∈ (-237.3, 1811.7)`,
`e°(T_mean) ≤ e_s` (`e°` is convex there). -/
theorem svpMean_ge_svp_mean_wide {a b : ℝ} (ha : a ∈ Ioo (-237.3 : ℝ) 1811.7)
    (hb : b ∈ Ioo (-237.3 : ℝ) 1811.7) : svp (meanTemp a b) ≤ svpMean a b := by
  have h := svp_convexOn_Ioo.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  rw [meanTemp_real, svpMean_real]; linarith

/-- M: strictly increasing in each argument on `(-237.3, ∞)`. -/
theorem svpMean_strictMonoOn :
    (∀ a : ℝ, StrictMonoOn (fun b => svpMean a b) (Ioi (-237.3))) ∧
      (∀ b : ℝ, StrictMonoOn (fun a => svpMean a b) (Ioi (-237.3))) := by
  refine ⟨fun a x hx y hy hxy => ?_, fun b x hx y hy hxy => ?_⟩ <;>
  · have := svp_strictMonoOn hx hy hxy
    simp only [svpMean_real]; linarith

/-- U: the hPa value of `e_s` is 10 times the kPa value; in hPa the kernel reads with 6.108. -/
@[eemt_unit_bridge] theorem svpMean_units (a b : ℝ) :
    (Units.Qty.of (svpMean a b) Units.kilopascal).valIn Units.hectopascal = 10 * svpMean a b ∧
      10 * svpMean a b = (6.108 * Real.exp (17.27 * b / (b + 237.3)) +
        6.108 * Real.exp (17.27 * a / (a + 237.3))) / 2 := by
  simp only [Units.Qty.valIn, Units.Qty.of_si, Units.kilopascal, Units.hectopascal, svpMean_real,
    svp_real]
  refine ⟨by ring, by ring⟩

@[eemt_helper] theorem esGuarded_eq (a b : ℝ) :
    Legacy.esGuarded a b = if 0 < (b + a) / 2 then (Legacy.svpGuarded b + Legacy.svpGuarded a) / 2
      else 0 := by
  rw [Legacy.esGuarded_real]

/-- Finding (legacy guards, SDR-044): for `T_min ≤ 0 < T_max` with a positive mean the legacy value
is `e°(T_max)/2`, short of `e_s` by `e°(T_min)/2`. -/
@[eemt_divergence] theorem esGuarded_diverges {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b) (hab : 0 < a + b) :
    Legacy.esGuarded a b = svp b / 2 ∧ svpMean a b - Legacy.esGuarded a b = svp a / 2 := by
  have hm : 0 < (b + a) / 2 := by linarith
  have e : Legacy.esGuarded a b = svp b / 2 := by
    rw [esGuarded_eq, ite_eq_left hm, (svpGuarded_diverges.1 b hb),
      ((svpGuarded_diverges.2.1 a ha).1)]
    ring
  refine ⟨e, ?_⟩
  rw [e, svpMean_real]; ring

/-- X (legacy guard witness, SDR-044): for `T_max > 0` the legacy value at `T_min = 0` is
`e°(T_max)/2`, while its right limit as `T_min → 0⁺` is `(e°(T_max) + 0.6108)/2`: the guard jumps. -/
@[eemt_divergence] theorem esGuarded_right_limit {b : ℝ} (hb : 0 < b) :
    Legacy.esGuarded 0 b = svp b / 2 ∧
      Tendsto (fun a => Legacy.esGuarded a b) (𝓝[>] 0) (𝓝 ((svp b + 0.6108) / 2)) := by
  refine ⟨(esGuarded_diverges (le_refl 0) hb (by linarith)).1, ?_⟩
  have hc : ContinuousAt (svp : ℝ → ℝ) 0 :=
    (svp_hasDerivAt (by norm_num : (0 : ℝ) + 237.3 ≠ 0)).continuousAt
  have e : (svp b + 0.6108) / 2 = (svp b + svp 0) / 2 := by rw [svp_zero]
  rw [e]
  have h1 : Tendsto (fun a => (svp b + svp a) / 2) (𝓝[>] (0 : ℝ)) (𝓝 ((svp b + svp 0) / 2)) :=
    ((tendsto_const_nhds.add hc.tendsto).div_const 2).mono_left nhdsWithin_le_nhds
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  rw [esGuarded_eq, ite_eq_left (show 0 < (b + a) / 2 by linarith), svpGuarded_diverges.1 b hb,
    svpGuarded_diverges.1 a ha']

/-! ## `climate.vapour_pressure_actual_tmin` -/

/-- B, M: the proxy `e_a = e°(T_min)` is positive, and strictly increasing on `(-237.3, ∞)`. -/
theorem vpTmin_pos_strictMonoOn :
    (∀ T : ℝ, 0 < vapourPressureFromTmin T) ∧
      StrictMonoOn (vapourPressureFromTmin : ℝ → ℝ) (Ioi (-237.3)) := by
  refine ⟨fun T => ?_, fun a ha b hb hab => ?_⟩
  · rw [vapourPressureFromTmin_real']; exact svp_pos T
  · simp only [vapourPressureFromTmin_real']; exact svp_strictMonoOn ha hb hab

/-- U: the hPa value of the proxy is 10 times its kPa value (coefficients 6.108 and 0.6108). -/
@[eemt_unit_bridge] theorem vpTmin_units (T : ℝ) :
    (Units.Qty.of (vapourPressureFromTmin T) Units.kilopascal).valIn Units.hectopascal =
      10 * vapourPressureFromTmin T ∧
      10 * vapourPressureFromTmin T = 6.108 * Real.exp (17.27 * T / (T + 237.3)) := by
  simp only [Units.Qty.valIn, Units.Qty.of_si, Units.kilopascal, Units.hectopascal,
    vapourPressureFromTmin_real]
  refine ⟨by ring, by ring⟩

/-- B: for `T_min ≤ T_max` the proxy never exceeds `e_s`. -/
theorem vpTmin_le_svpMean {a b : ℝ} (ha : -237.3 < a) (hab : a ≤ b) :
    vapourPressureFromTmin a ≤ svpMean a b := by
  rw [vapourPressureFromTmin_real']; exact (svpMean_between ha hab).1

/-- Finding: when `T_max,topo < T_min` (possible in the EEMT_TOPO chain) the deficit with the proxy
is negative; e.g. `T_min = 5`, `T_max = 7 + (0.3 - 1/0.3)`. -/
@[eemt_divergence] theorem vpTmin_negative_deficit :
    (∀ a b : ℝ, -237.3 < b → b < a → svpMean a b - vapourPressureFromTmin a < 0) ∧
      (Legacy.tmaxTopoReemt (7 : ℝ) 0.3 < 5 ∧
        svpMean 5 (Legacy.tmaxTopoReemt (7 : ℝ) 0.3) - vapourPressureFromTmin 5 < 0) := by
  have gen : ∀ a b : ℝ, -237.3 < b → b < a → svpMean a b - vapourPressureFromTmin a < 0 := by
    intro a b hb hba
    have := svp_strictMonoOn hb (show (-237.3 : ℝ) < a by linarith) hba
    rw [svpMean_real, vapourPressureFromTmin_real']; linarith
  have ht : Legacy.tmaxTopoReemt (7 : ℝ) 0.3 < 5 := by rw [Legacy.tmaxTopoReemt_real]; norm_num
  have ht2 : (-237.3 : ℝ) < Legacy.tmaxTopoReemt (7 : ℝ) 0.3 := by
    rw [Legacy.tmaxTopoReemt_real]; norm_num
  exact ⟨gen, ht, gen 5 _ ht2 ht⟩

/-- E: with the proxy, the deficit is `(e°(T_max) - e°(T_min)) / 2`. -/
theorem vpd_with_tmin_proxy (a b : ℝ) :
    vpd (svpMean a b) (vapourPressureFromTmin a) = (svp b - svp a) / 2 := by
  rw [vpd_real, svpMean_real, vapourPressureFromTmin_real']; ring

@[eemt_helper] theorem vpSTopo_eq (a b : ℝ) : Legacy.vpSTopo a b = 10 * Legacy.esGuarded a b := by
  simp only [Legacy.vpSTopo_real, Legacy.esGuarded_real, Legacy.svpGuardedHPa_real,
    Legacy.svpGuarded_real]
  split_ifs <;> ring

/-- Finding (restated, SDR-008c/e): mixing coefficient sets gives a negative deficit at
`T_min = T_max`. For `0 < T ≤ 50` the legacy saturation term `vp_s_topo` (6.108, 17.27, hPa) is
below the base-10 `vp_loc` (6.11, 7.5, hPa) evaluated at the same temperature, while the single
kernel gives exactly 0. -/
@[eemt_divergence] theorem legacy_mixed_coefficients_deficit {T : ℝ} (h0 : 0 < T) (h50 : T ≤ 50) :
    Legacy.vpSTopo T T - Legacy.svpBase10 T < 0 ∧ vpd (svpMean T T) (vapourPressureFromTmin T) = 0 := by
  constructor
  · have hr := (svpBase10_ratio (by linarith : (-40 : ℝ) ≤ T) h50).1
    have hs := svp_pos T
    have h10 : 0 < 10 * svp T := by positivity
    rw [le_div_iff₀ h10] at hr
    rw [vpSTopo_eq, esGuarded_eq, ite_eq_left (by linarith), (svpGuarded_diverges.1 T h0)]
    nlinarith
  · rw [vpd_with_tmin_proxy]; ring

/-- X (SDR-008c): the shell and Python copies of `vp_loc` differ already at `T = 0`:
`6.11 / 237.3` against `6.11` hPa. -/
@[eemt_divergence] theorem vpLoc_shell_vs_python :
    Legacy.vpLocReemt (0 : ℝ) = 6.11 / 237.3 ∧ Legacy.vpLocPython (0 : ℝ) = 6.11 := by
  rw [Legacy.vpLocReemt_real, Legacy.vpLocPython_real]; norm_num

/-! ## `climate.vapour_pressure_actual_daymet` -/

/-- U: Pa to kPa is division by 1000, to hPa by 100. -/
@[eemt_unit_bridge] theorem paToKPa_units (vp : ℝ) :
    (Units.Qty.of vp Units.pascal).valIn Units.kilopascal = paToKPa vp ∧
      (Units.Qty.of vp Units.pascal).valIn Units.hectopascal = paToKPa vp * 10 ∧
      paToKPa vp * 10 = vp / 100 := by
  simp only [Units.Qty.valIn, Units.Qty.of_si, Units.pascal, Units.kilopascal, Units.hectopascal,
    paToKPa_real]
  refine ⟨by ring, by ring, by ring⟩

/-- B: non-negative and strictly increasing. -/
theorem paToKPa_bounds : (∀ vp : ℝ, 0 ≤ vp → 0 ≤ paToKPa vp) ∧ StrictMono (paToKPa : ℝ → ℝ) := by
  refine ⟨fun vp h => by rw [paToKPa_real]; positivity, fun a b h => ?_⟩
  simp only [paToKPa_real]; linarith

/-! ## `climate.vpd` -/

/-- B: non-negative for `e_a ≤ e_s`, at most `e_s` for `e_a ≥ 0`. -/
theorem vpd_bounds (es ea : ℝ) : (ea ≤ es → 0 ≤ vpd es ea) ∧ (0 ≤ ea → vpd es ea ≤ es) := by
  rw [vpd_real]; constructor <;> intro h <;> linarith

/-- U: homogeneous of degree 1; a deficit of two pressures read in one unit is the kernel, and a kPa
deficit is 10 times smaller than the hPa deficit. -/
@[eemt_unit_bridge] theorem vpd_units (es ea k : ℝ) (u : Units.Unit Units.Dim.pressure) :
    vpd (k * es) (k * ea) = k * vpd es ea ∧
      (Units.Qty.of es u - Units.Qty.of ea u).valIn u = vpd es ea ∧
      (Units.Qty.of es Units.kilopascal - Units.Qty.of ea Units.kilopascal).valIn
        Units.hectopascal = 10 * vpd es ea := by
  have hu := u.pos.ne'
  simp only [Units.Qty.valIn, Units.Qty.sub_si, Units.Qty.of_si, Units.kilopascal,
    Units.hectopascal, vpd_real]
  refine ⟨by ring, by field_simp, by ring⟩

/-- M: strictly increasing in `e_s`, strictly decreasing in `e_a`. -/
theorem vpd_mono (es ea : ℝ) :
    StrictMono (fun x => vpd x ea) ∧ StrictAnti (fun x => vpd es x) := by
  refine ⟨fun a b h => ?_, fun a b h => ?_⟩ <;> simp only [vpd_real] <;> linarith

/-- X (SDR-008e): the legacy deficit is formed in hPa: `vp_s_topo` is ten times the kPa-guarded
mean, and each hPa term ten times the kPa term. -/
@[eemt_divergence] theorem legacy_deficit_hPa (a b T : ℝ) :
    Legacy.vpSTopo a b = 10 * Legacy.esGuarded a b ∧
      Legacy.svpGuardedHPa T = 10 * Legacy.svpGuarded T := by
  refine ⟨vpSTopo_eq a b, ?_⟩
  rw [Legacy.svpGuardedHPa_real, Legacy.svpGuarded_real]; split_ifs <;> ring

/-- B: with the `T_min` proxy and `-237.3 < T_min ≤ T_max`, the deficit is non-negative, and it is
0 iff `T_min = T_max`. -/
theorem vpd_proxy_nonneg_zero_iff {a b : ℝ} (ha : -237.3 < a) (hab : a ≤ b) :
    0 ≤ vpd (svpMean a b) (vapourPressureFromTmin a) ∧
      (vpd (svpMean a b) (vapourPressureFromTmin a) = 0 ↔ a = b) := by
  rw [vpd_with_tmin_proxy]
  have hb : -237.3 < b := by linarith
  refine ⟨?_, ⟨fun h => ?_, fun h => by rw [h]; ring⟩⟩
  · have := svp_strictMonoOn.monotoneOn ha hb hab; linarith
  · by_contra hne
    have := svp_strictMonoOn ha hb (lt_of_le_of_ne hab hne); linarith

/-- M: with the `T_min` proxy the deficit is strictly increasing in `T_max` and strictly
decreasing in `T_min` on `(-237.3, ∞)`. -/
theorem vpd_proxy_mono (a b : ℝ) :
    StrictMonoOn (fun t => vpd (svpMean a t) (vapourPressureFromTmin a)) (Ioi (-237.3)) ∧
      StrictAntiOn (fun t => vpd (svpMean t b) (vapourPressureFromTmin t)) (Ioi (-237.3)) := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩ <;>
  · have := svp_strictMonoOn hx hy hxy
    simp only [vpd_with_tmin_proxy]; linarith

/-- X (legacy Python witness, SDR-008c/e): with `T_min = 0` and `T_max = 5` the legacy deficit
`vp_s_topo - vp_loc = f(5)/2 - 6.11` hPa is negative (`f(5) = 6.108 exp(17.27·5/242.3)`). -/
@[eemt_divergence] theorem legacy_python_deficit_witness :
    Legacy.vpSTopo (0 : ℝ) 5 - Legacy.vpLocPython 0 < 0 := by
  have h1 := (esGuarded_diverges (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 5) (by norm_num)).1
  rw [vpSTopo_eq, h1, vpLoc_shell_vs_python.2, svp_real]
  have hx0 : (0 : ℝ) < 17.27 * 5 / (5 + 237.3) := by norm_num
  have hx1 : (17.27 * 5 / (5 + 237.3) : ℝ) < 1 := by norm_num
  have he := Real.exp_bound_div_one_sub_of_interval' hx0 hx1
  have h2 : 1 / (1 - 17.27 * 5 / (5 + 237.3)) < (2 : ℝ) := by norm_num
  linarith

/-! ## `climate.vapour_pressure_actual_rh` -/

/-- W (restated): a product, continuous on ℝ². -/
theorem eaFromRh_continuous : Continuous (fun p : ℝ × ℝ => eaFromRh p.1 p.2) := by
  simp only [eaFromRh_real]; fun_prop

/-- B: for `0 ≤ RH ≤ 100` and `e_s ≥ 0`, `0 ≤ e_a ≤ e_s`, hence a non-negative deficit. -/
theorem eaFromRh_bounds {rh es : ℝ} (h0 : 0 ≤ rh) (h100 : rh ≤ 100) (hes : 0 ≤ es) :
    0 ≤ eaFromRh rh es ∧ eaFromRh rh es ≤ es ∧ 0 ≤ vpd es (eaFromRh rh es) := by
  rw [eaFromRh_real, vpd_real]
  refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith

/-- L: saturated and dry air. -/
theorem eaFromRh_special (es : ℝ) : eaFromRh 100 es = es ∧ eaFromRh 0 es = 0 := by
  simp only [eaFromRh_real]; constructor <;> ring

/-- E: the deficit with `e_a` from RH is `e_s (1 - RH/100)` (the LOICZ form). -/
theorem eaFromRh_deficit (rh es : ℝ) : es - eaFromRh rh es = es * (1 - rh / 100) := by
  rw [eaFromRh_real]; ring

/-- M: strictly increasing in `RH` for `e_s > 0` and in `e_s` for `RH > 0`. -/
theorem eaFromRh_mono :
    (∀ es : ℝ, 0 < es → StrictMono (fun rh => eaFromRh rh es)) ∧
      (∀ rh : ℝ, 0 < rh → StrictMono (fun es => eaFromRh rh es)) := by
  refine ⟨fun es hes a b h => ?_, fun rh hrh a b h => ?_⟩ <;> simp only [eaFromRh_real]
  · have : a / 100 < b / 100 := by linarith
    exact mul_lt_mul_of_pos_right this hes
  · exact mul_lt_mul_of_pos_left h (by positivity)

namespace Doc
/-- Relative humidity against a given saturation pressure, `100 e_a / e_s`. -/
noncomputable def relHumWrt (ea es : ℝ) : ℝ := 100 * ea / es
end Doc

/-- E: inverse of the relative-humidity definition with the same reference pressure. -/
theorem eaFromRh_relHumWrt {es : ℝ} (hes : es ≠ 0) (ea : ℝ) :
    eaFromRh (Doc.relHumWrt ea es) es = ea := by
  rw [eaFromRh_real, Doc.relHumWrt]; field_simp

/-- U: `Qty(1) × Qty(pressure) = Qty(pressure)`; the result carries the unit of `e_s`. -/
@[eemt_unit_bridge] theorem eaFromRh_units (rh es : ℝ) (u : Units.Unit Units.Dim.pressure) :
    ((rh / 100) • Units.Qty.of es u).valIn u = eaFromRh rh es := by
  have hu := u.pos.ne'
  simp only [Units.Qty.valIn, Units.Qty.smul_si, Units.Qty.of_si, eaFromRh_real]
  field_simp

/-! ## `climate.relative_humidity` -/

/-- W: `e°(T) > 0`, so the kernel is a true quotient. -/
theorem relHum_mul_svp (ea T : ℝ) : relHum ea T * svp T = 100 * ea := by
  have := (svp_pos T).ne'
  rw [relHum_real]; field_simp

/-- B: `0 ≤ RH ≤ 100` for `0 ≤ e_a ≤ e°(T)`. -/
theorem relHum_bounds {ea T : ℝ} (h0 : 0 ≤ ea) (h1 : ea ≤ svp T) :
    0 ≤ relHum ea T ∧ relHum ea T ≤ 100 := by
  have hs := svp_pos T
  rw [relHum_real]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs]; nlinarith

/-- L: saturated air has 100 %; humidity from a dew point. -/
theorem relHum_special (T Td : ℝ) :
    relHum (svp T) T = 100 ∧ relHum (svp Td) T = 100 * svp Td / svp T := by
  have := (svp_pos T).ne'
  rw [relHum_real, relHum_real]; exact ⟨by field_simp, rfl⟩

/-- E: the inverse used at docs/workflows/index.md:633, `e_a = RH e° / 100`. -/
theorem relHum_inverse (ea T : ℝ) : relHum ea T * svp T / 100 = ea := by
  rw [relHum_mul_svp]; ring

/-- U: a ratio of pressures, unchanged under a common pressure unit. -/
@[eemt_unit_bridge] theorem relHum_units (ea T k : ℝ) (hk : k ≠ 0) :
    100 * (k * ea) / (k * svp T) = relHum ea T := by
  rw [relHum_real, show 100 * (k * ea) = k * (100 * ea) by ring, mul_div_mul_left _ _ hk]

/-! ## `climate.specific_humidity` -/

/-- W: for `p > 0` and `0 ≤ e_a ≤ p` the denominator is positive. -/
@[eemt_helper] theorem specHum_denom_pos_aux {ea p : ℝ} (hp : 0 < p) (_h0 : 0 ≤ ea) (h1 : ea ≤ p) :
    0 < p - 0.378 * ea := by nlinarith

/-- W (through the kernel): for `p > 0` and `0 ≤ e_a ≤ p`, `specHum e_a p` is
`0.622 e_a / (p - 0.378 e_a)` with a positive denominator. -/
theorem specHum_denom_pos {ea p : ℝ} (hp : 0 < p) (h0 : 0 ≤ ea) (h1 : ea ≤ p) :
    specHum ea p = 0.622 * ea / (p - 0.378 * ea) ∧ 0 < p - 0.378 * ea :=
  ⟨specHum_real ea p, specHum_denom_pos_aux hp h0 h1⟩

/-- B: `0 ≤ q ≤ 1`, and `q = 1` at `e_a = p` (`0.622 + 0.378 = 1`). -/
theorem specHum_bounds {ea p : ℝ} (hp : 0 < p) (h0 : 0 ≤ ea) (h1 : ea ≤ p) :
    0 ≤ specHum ea p ∧ specHum ea p ≤ 1 ∧ specHum p p = 1 := by
  have hd := specHum_denom_pos_aux hp h0 h1
  refine ⟨by rw [specHum_real]; positivity, ?_, ?_⟩
  · rw [specHum_real, div_le_one hd]; nlinarith
  · rw [specHum_real]
    have : p - 0.378 * p = 0.622 * p := by ring
    rw [this, div_self (by positivity)]

/-- M: strictly increasing in `e_a` on `[0, p]`. -/
theorem specHum_strictMonoOn {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun e => specHum e p) (Icc 0 p) := by
  intro a ha b hb hab
  simp only [specHum_real]
  have h1 := specHum_denom_pos_aux hp ha.1 ha.2
  have h2 := specHum_denom_pos_aux hp hb.1 hb.2
  rw [div_lt_div_iff₀ h1 h2]; nlinarith

/-- U: a ratio of pressures, unchanged under a common pressure unit. -/
@[eemt_unit_bridge] theorem specHum_units (ea p k : ℝ) (hk : k ≠ 0) :
    specHum (k * ea) (k * p) = specHum ea p := by
  rw [specHum_real, specHum_real, show 0.622 * (k * ea) = k * (0.622 * ea) by ring,
    show k * p - 0.378 * (k * ea) = k * (p - 0.378 * ea) by ring, mul_div_mul_left _ _ hk]

/-! ## `climate.dew_point` -/

/-- Left inverse of `e0 · exp(17.27 T / (T + 237.3))` for any `e0 > 0`. -/
theorem dewPointWith_left_inv {e0 T : ℝ} (he0 : 0 < e0) (hT : -237.3 < T) :
    dewPointWith e0 (e0 * Real.exp (17.27 * T / (T + 237.3))) = T := by
  have hx : 0 < T + 237.3 := by linarith
  rw [dewPointWith_real, mul_div_cancel_left₀ _ he0.ne', Real.log_exp]
  have hden : 17.27 - 17.27 * T / (T + 237.3) = 17.27 * 237.3 / (T + 237.3) := by
    field_simp; ring
  rw [hden, div_eq_iff (by positivity)]
  field_simp

/-- Right inverse on `0 < e_a < e0 · exp 17.27`. -/
theorem dewPointWith_right_inv {e0 ea : ℝ} (he0 : 0 < e0) (hea : 0 < ea)
    (hlt : ea < e0 * Real.exp 17.27) :
    e0 * Real.exp (17.27 * dewPointWith e0 ea / (dewPointWith e0 ea + 237.3)) = ea := by
  rw [dewPointWith_real]
  set u := Real.log (ea / e0) with hu
  have hu17 : u < 17.27 := by
    rw [hu, Real.log_lt_iff_lt_exp (div_pos hea he0), div_lt_iff₀ he0]; linarith
  have h17 : 0 < 17.27 - u := by linarith
  have hd : 237.3 * u / (17.27 - u) + 237.3 = 237.3 * 17.27 / (17.27 - u) := by
    field_simp; ring
  have key : 17.27 * (237.3 * u / (17.27 - u)) / (237.3 * u / (17.27 - u) + 237.3) = u := by
    rw [hd]; field_simp
  rw [key, hu, Real.exp_log (div_pos hea he0)]; field_simp

/-- W: on `0 < e_a < 0.6108 exp 17.27` the logarithm has a positive argument and the
denominator is positive. -/
@[eemt_helper] theorem dewPoint_welldefined_aux {ea : ℝ} (h0 : 0 < ea) (h1 : ea < 0.6108 * Real.exp 17.27) :
    0 < ea / 0.6108 ∧ 0 < 17.27 - Real.log (ea / 0.6108) := by
  refine ⟨by positivity, ?_⟩
  have : Real.log (ea / 0.6108) < 17.27 := by
    rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ (by norm_num)]; linarith
  linarith

/-- W (through the kernel): on `0 < e_a < 0.6108 exp 17.27`, `dewPoint e_a` is the closed form
whose logarithm has a positive argument and whose denominator is positive. -/
theorem dewPoint_welldefined {ea : ℝ} (h0 : 0 < ea) (h1 : ea < 0.6108 * Real.exp 17.27) :
    dewPoint ea = 237.3 * Real.log (ea / 0.6108) / (17.27 - Real.log (ea / 0.6108)) ∧
      0 < ea / 0.6108 ∧ 0 < 17.27 - Real.log (ea / 0.6108) :=
  ⟨dewPoint_real ea, dewPoint_welldefined_aux h0 h1⟩

/-- E: `dewPoint` is the left inverse of `e°`. -/
theorem dewPoint_svp {T : ℝ} (hT : -237.3 < T) : dewPoint (svp T) = T := by
  rw [dewPoint_real', svp_real]; exact dewPointWith_left_inv (by norm_num) hT

/-- E: `dewPoint` is the right inverse of `e°` on its domain. -/
theorem svp_dewPoint {ea : ℝ} (h0 : 0 < ea) (h1 : ea < 0.6108 * Real.exp 17.27) :
    svp (dewPoint ea) = ea := by
  rw [svp_real, dewPoint_real']; exact dewPointWith_right_inv (by norm_num) h0 h1

/-- M: strictly increasing on its domain. -/
theorem dewPoint_strictMonoOn :
    StrictMonoOn (dewPoint : ℝ → ℝ) (Ioo 0 (0.6108 * Real.exp 17.27)) := by
  intro a ha b hb hab
  have hla := (dewPoint_welldefined_aux ha.1 ha.2).2
  have hlb := (dewPoint_welldefined_aux hb.1 hb.2).2
  have hlog : Real.log (a / 0.6108) < Real.log (b / 0.6108) :=
    Real.log_lt_log (by have := ha.1; positivity) (div_lt_div_of_pos_right hab (by norm_num))
  rw [dewPoint_real, dewPoint_real, div_lt_div_iff₀ hla hlb]
  nlinarith

/-- L: `T_dew = 0` at `e_a = 0.6108` kPa. -/
theorem dewPoint_at_e0 : dewPoint (0.6108 : ℝ) = 0 := by
  rw [dewPoint_real]; simp

namespace Doc
/-- docs/algorithms/climate-integration.md:323-327, Pa: `237.3 ln(vp/611) / (17.27 - ln(vp/611))`. -/
noncomputable def dewPointDocsPa (vp : ℝ) : ℝ :=
  237.3 * Real.log (vp / 611) / (17.27 - Real.log (vp / 611))
end Doc

/-- E: the docs Pa form is the exact inverse of `611 exp(17.27 T/(T + 237.3))` and equals the kernel
form with `e0 = 0.611` kPa evaluated at `vp / 1000`. -/
theorem dewPointDocsPa_eq :
    (∀ T : ℝ, -237.3 < T → Doc.dewPointDocsPa (611 * Real.exp (17.27 * T / (T + 237.3))) = T) ∧
      (∀ vp : ℝ, 0 < vp → vp < 611 * Real.exp 17.27 →
        611 * Real.exp (17.27 * Doc.dewPointDocsPa vp / (Doc.dewPointDocsPa vp + 237.3)) = vp) ∧
      (∀ vp : ℝ, Doc.dewPointDocsPa vp = dewPointWith 0.611 (vp / 1000)) := by
  have e : ∀ vp : ℝ, Doc.dewPointDocsPa vp = dewPointWith 611 vp := fun vp => by
    rw [Doc.dewPointDocsPa, dewPointWith_real]
  refine ⟨fun T hT => by rw [e]; exact dewPointWith_left_inv (by norm_num) hT,
    fun vp h0 h1 => by rw [e]; exact dewPointWith_right_inv (by norm_num) h0 h1, fun vp => ?_⟩
  rw [e, dewPointWith_real, dewPointWith_real]
  have : vp / 1000 / 0.611 = vp / 611 := by rw [div_div]; norm_num
  rw [this]

/-- U: the logarithm takes a ratio of pressures: the result does not depend on the pressure unit. -/
@[eemt_unit_bridge] theorem dewPoint_units (e0 ea k : ℝ) (hk : k ≠ 0)
    (q0 qa : Units.Qty Units.Dim.pressure) (u : Units.Unit Units.Dim.pressure) :
    dewPointWith (k * e0) (k * ea) = dewPointWith e0 ea ∧
      dewPointWith (q0.valIn u) (qa.valIn u) = dewPointWith q0.si qa.si := by
  have hu := u.pos.ne'
  refine ⟨?_, ?_⟩
  · rw [dewPointWith_real, dewPointWith_real, mul_div_mul_left _ _ hk]
  · rw [dewPointWith_real, dewPointWith_real]
    simp only [Units.Qty.valIn]
    rw [div_div_div_cancel_right₀ hu]

/-! ## `climate.svp_slope` (FAO-56 Eq. 13; documented, not the approved pipeline form) -/

/-- W (restated): for `T ≠ -237.3` the kernel is a true quotient. -/
theorem svpSlope_mul_sq {T : ℝ} (hT : T + 237.3 ≠ 0) :
    svpSlope T * (T + 237.3) ^ 2 = 4098 * svp T := by
  rw [svpSlope_real', svp_real]
  have : (T + 237.3) * (T + 237.3) ≠ 0 := mul_ne_zero hT hT
  field_simp; norm_num

/-- B: positive on `T > -237.3`. -/
theorem svpSlope_pos {T : ℝ} (hT : -237.3 < T) : 0 < svpSlope T := by
  have := tetens_denom_pos hT
  rw [svpSlope_real]; positivity

@[eemt_helper] theorem svpSlope_eq_div_sq (T : ℝ) : svpSlope T = 4098 * (svp T / (T + 237.3) ^ 2) := by
  rw [svpSlope_real', svp_real]; norm_num; ring

/-- L: `Δ(0) = 4098 · 0.6108 / 237.3²` kPa °C⁻¹ (≈ 0.04445), a rational. -/
theorem svpSlope_zero : svpSlope (0 : ℝ) = 4098 * 0.6108 / 237.3 ^ 2 := by
  rw [svpSlope_eq_div_sq, svp_zero]; norm_num

/-- E: the slope formula is the derivative of `e°` with `17.27 · 237.3 = 4098.171` rounded to 4098:
`svpSlope = (4098 / 4098.171) · de°/dT`, and the printed 4098 is low by less than `4.2e-5`
relative. -/
theorem svpSlope_deriv {T : ℝ} (hT : T + 237.3 ≠ 0) :
    HasDerivAt svp (17.27 * 237.3 * svp T / (T + 237.3) ^ 2) T ∧
      svpSlope T = 4098 / (17.27 * 237.3) * deriv svp T ∧
      |4098 / (17.27 * 237.3) - (1 : ℝ)| < 4.2e-5 := by
  have h := svp_hasDerivAt hT
  refine ⟨h, ?_, by rw [abs_lt]; constructor <;> norm_num⟩
  rw [h.deriv, svpSlope_eq_div_sq]
  field_simp

/-- E: `4098 · 0.6108 = 2503.0584`, so FAO Annex 3's 2504 and the 2503.06 of the page cited by
reemt.sh are roundings of the same constant. -/
theorem svpSlope_annex3_form (T : ℝ) :
    svpSlope T = 2503.0584 * Real.exp (17.27 * T / (T + 237.3)) / (T + 237.3) ^ 2 ∧
      (4098 : ℝ) * 0.6108 = 2503.0584 := by
  refine ⟨?_, by norm_num⟩
  rw [svpSlope_real]; ring

/-- M: strictly increasing on `(-237.3, 1811.7)` (where `e°` is strictly convex). -/
theorem svpSlope_strictMonoOn : StrictMonoOn (svpSlope : ℝ → ℝ) (Ioo (-237.3) 1811.7) := by
  intro a ha b hb hab
  rw [svpSlope_eq_div_sq, svpSlope_eq_div_sq]
  have := svp_div_sq_strictMonoOn ha hb hab
  simp only at this
  linarith

/-- U: kPa K⁻¹; in Pa K⁻¹ the value is 1000 times larger. -/
@[eemt_unit_bridge] theorem svpSlope_units (T : ℝ) :
    (Units.Qty.of (svpSlope T) Units.kPaPerK).valIn Units.paPerK = 1000 * svpSlope T := by
  simp only [Units.Qty.valIn, Units.Qty.of_si, Units.kPaPerK, Units.paPerK, Units.kilopascal,
    Units.pascal, Units.kelvin, Units.Unit.div_factor]
  ring

/-! ## `climate.svp_slope_exp_fit` (SDR-045 S: the published and implemented form) -/

/-- W (restated): total (no division); continuous on ℝ. -/
theorem svpSlopeFit_continuous : Continuous (svpSlopeFit : ℝ → ℝ) := by
  have : (svpSlopeFit : ℝ → ℝ) = fun T => 0.04145 * Real.exp (0.06088 * T) := funext svpSlopeFit_real
  rw [this]; fun_prop

/-- B: positive; `Δ(0) = 0.04145`. -/
theorem svpSlopeFit_bounds : (∀ T : ℝ, 0 < svpSlopeFit T) ∧ svpSlopeFit (0 : ℝ) = 0.04145 := by
  refine ⟨fun T => by rw [svpSlopeFit_real]; positivity, by rw [svpSlopeFit_real]; simp⟩

/-- M: strictly increasing. -/
theorem svpSlopeFit_strictMono : StrictMono (svpSlopeFit : ℝ → ℝ) := by
  intro a b h
  simp only [svpSlopeFit_real]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Transcription check (SDR-045), not a theorem: `Legacy.mVp` (reemt.sh:167 on master `m_vp` and
the Python copies) is written as the same expression as `svpSlopeFit`, so they agree by `rfl` for
every carrier. Tagged as a bridge and not counted; the evidence is the transcription itself. -/
@[eemt_bridge] theorem mVp_eq_svpSlopeFit {α : Type} [Elem α] (T : α) :
    Legacy.mVp T = svpSlopeFit T := rfl

/-- X (SDR-045): the approved fit is not the derivative of the 17.27 kernel: at 0 °C it is below
94 % of the FAO-56 Eq. 13 slope. -/
@[eemt_divergence] theorem svpSlopeFit_vs_fao :
    svpSlopeFit (0 : ℝ) < 0.94 * svpSlope 0 := by
  rw [svpSlopeFit_real, svpSlope_real]; norm_num

/-! ## `climate.svp_clausius_clapeyron` (Rasmussen 2012 HESS Eq. 5) -/

/-- W (restated): for `T ≠ 0` the exponent is a true division. -/
@[eemt_helper] theorem svpCC_exponent_mul_aux {T : ℝ} (hT : T ≠ 0) :
    (1 / 273.16 - 1 / T) * T = T / 273.16 - 1 := by field_simp

/-- W (restated, through the kernel): `svpCC T = 611.73 exp((L/R_v)(1/273.16 - 1/T))` and, for
`T ≠ 0`, the exponent is a true division. -/
theorem svpCC_exponent_mul {T : ℝ} (hT : T ≠ 0) :
    svpCC T = 611.73 * Real.exp (2501000 / 461.5 * (1 / 273.16 - 1 / T)) ∧
      (1 / 273.16 - 1 / T) * T = T / 273.16 - 1 :=
  ⟨svpCC_real T, svpCC_exponent_mul_aux hT⟩

/-- L: `e_s(T_o) = e_o`. -/
theorem svpCC_at_ref : svpCC (273.16 : ℝ) = 611.73 := by rw [svpCC_real]; simp

/-- B: positive. -/
theorem svpCC_pos (T : ℝ) : 0 < svpCC T := by rw [svpCC_real]; positivity

/-- M: strictly increasing on `T > 0`. -/
theorem svpCC_strictMonoOn : StrictMonoOn (svpCC : ℝ → ℝ) (Ioi 0) := by
  intro a ha b _ hab
  simp only [svpCC_real]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.exp_lt_exp.mpr
  have ha' : (0 : ℝ) < a := ha
  have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha' hab
  have hk : (0 : ℝ) < 2501000 / 461.5 := by norm_num
  nlinarith

/-- U: `L_V / R_V` is a temperature and `1/T_o - 1/T` an inverse temperature, so the exponent is
dimensionless; the result has the unit of `e_o` (Pa) and is `1/1000` of that in kPa. -/
@[eemt_unit_bridge] theorem svpCC_units (t : Units.AbsTemp) :
    ((Units.Qty.of 2501000 Units.jPerKg / Units.Qty.of 461.5 Units.jPerKgK : Units.Qty Units.Dim.temp) *
        (Units.Qty.of (1 / 273.16) (Units.unitOne / Units.kelvin) -
          Units.Qty.of (1 / t.kelvin) (Units.unitOne / Units.kelvin)) : Units.Qty Units.Dim.one).si =
        2501000 / 461.5 * (1 / 273.16 - 1 / t.kelvin) ∧
      (Units.Qty.of (svpCC t.kelvin) Units.pascal).valIn Units.kilopascal = svpCC t.kelvin / 1000 := by
  refine ⟨?_, ?_⟩
  · simp only [Units.Qty.mul_si, Units.Qty.div_si, Units.Qty.sub_si, Units.Qty.of_si,
      Units.jPerKg, Units.jPerKgK, Units.unitOne, Units.joule, Units.kilogram, Units.kelvin,
      Units.Unit.div_factor]
    ring
  · simp only [Units.Qty.valIn, Units.Qty.of_si, Units.pascal, Units.kilopascal]; ring

end EEMT.Climate
