-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
/-!
# Hamon PET: `pet.hamon_1963`, `pet.hamon_daily`, `pet.hamon_1961_haith_shoemaker`,
`pet.hamon_period`

The approved EEMT_TRAD form is `hamonHaithShoemaker` (SDR-007 B) with the freezing rule
`petHamon` (SDR-068 A), summed over the days of the period (`hamonPeriod`). `hamonDaily` is the
legacy linear kernel and `hamon1963` the Lu et al. (2005) restatement of Hamon (1963); both are
kept to state the comparisons.

What is proved here is a property of the formulas over ℝ, not that Hamon's regression describes
nature, nor that a Float evaluation stays within any bound of the real value.

Float/ℝ differences: the kernels divide by `T + 273.2`; at `T = -273.2` the Float value is
`±inf` or NaN while the ℝ division gives 0. Reference vectors stay in `T ∈ [-60, 60]` °C.
-/
namespace EEMT
open Real Finset

private theorem c2732 : (273.2 : ℝ) = 2732 / 10 := by norm_num
private theorem c2733 : (273.3 : ℝ) = 2733 / 10 := by norm_num

/-! ## `pet.hamon_1963` -/

/-- W: `hamon1963` has no division by a variable: it is the monomial `0.1651/12 · D ρ K`. -/
theorem hamon1963_eq_monomial (D r K : ℝ) : hamon1963 D r K = 0.1651 / 12 * D * r * K := by
  rw [hamon1963_real, show (0.1651 : ℝ) = 1651 / 10000 by norm_num]; ring

/-- W (the composed vapour density): for `T > -273.3` the denominator of `satVapourDensity` does
not vanish, so its division is a true division. -/
theorem satVapourDensity_mul_denom {e T : ℝ} (hT : -273.3 < T) :
    satVapourDensity e T * (T + 273.3) = 216.7 * e := by
  rw [satVapourDensity_real, c2733]
  rw [c2733] at hT
  have h : T + 2733 / 10 ≠ 0 := by linarith
  rw [div_mul_cancel₀ _ h]; norm_num

/-- B (`pet.sat_vapour_density`): `0 ≤ e` and `T > -273.3` give `0 ≤ ρ_sat`. -/
theorem satVapourDensity_nonneg {e T : ℝ} (he : 0 ≤ e) (hT : -273.3 < T) :
    0 ≤ satVapourDensity e T := by
  rw [satVapourDensity_real]
  rw [c2733] at hT
  have h : 0 < T + 2733 / 10 := by linarith
  exact div_nonneg (by positivity) h.le

/-- M (`pet.sat_vapour_density`): strictly increasing in `e` for fixed `T > -273.3`. -/
theorem satVapourDensity_strictMono_e {T : ℝ} (hT : -273.3 < T) :
    StrictMono (fun e : ℝ => satVapourDensity e T) := by
  intro a b hab
  simp only [satVapourDensity_real]
  rw [c2733] at hT
  have h : 0 < T + 2733 / 10 := by linarith
  apply div_lt_div_of_pos_right _ h
  linarith

/-- M (`pet.sat_vapour_density`): strictly decreasing in `T` on `T > -273.3` for fixed `e > 0`. -/
theorem satVapourDensity_strictAntiOn_T {e : ℝ} (he : 0 < e) :
    StrictAntiOn (fun T : ℝ => satVapourDensity e T) (Set.Ioi (-273.3)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [satVapourDensity_real]
  rw [c2733] at ha hb
  apply div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- U (`pet.sat_vapour_density`, constant bridge): `216.7` is `10⁵ / R_v` with
`R_v = 461.5` J kg⁻¹ K⁻¹ to within 0.02, and for `0 ≤ T ≤ 50` °C the kernel is between 0.9995 and
0.9997 times the ideal-gas density `1000 · (100 e) / (R_v (T + 273.15))` g m⁻³ (`e` in hPa). -/
theorem satVapourDensity_ideal_gas :
    |(216.7 : ℝ) - 100000 / 461.5| < 0.02 ∧
      ∀ e T : ℝ, 0 < e → 0 ≤ T → T ≤ 50 →
        0.9995 < satVapourDensity e T / (1000 * (100 * e) / (461.5 * (T + 273.15))) ∧
          satVapourDensity e T / (1000 * (100 * e) / (461.5 * (T + 273.15))) < 0.9997 := by
  refine ⟨by rw [abs_lt]; constructor <;> norm_num, fun e T he hT0 hT50 => ?_⟩
  have h1 : (0 : ℝ) < T + 2733 / 10 := by linarith
  have h2 : (0 : ℝ) < T + 27315 / 100 := by linarith
  have key : satVapourDensity e T / (1000 * (100 * e) / (461.5 * (T + 273.15))) =
      (2167 / 10 * (4615 / 10) * (T + 27315 / 100)) / (100000 * (T + 2733 / 10)) := by
    rw [satVapourDensity_real]
    norm_num
    field_simp
    ring
  rw [key]
  constructor
  · rw [lt_div_iff₀ (mul_pos (by norm_num) h1)]; nlinarith
  · rw [div_lt_iff₀ (mul_pos (by norm_num) h1)]; nlinarith

/-- B: non-negative inputs give a non-negative value. -/
theorem hamon1963_nonneg {D r K : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) (hK : 0 ≤ K) :
    0 ≤ hamon1963 D r K := by
  rw [hamon1963_real]; positivity

/-- M: monotone in each of `D`, `ρ_sat`, `K` (jointly) on non-negative arguments. -/
theorem hamon1963_mono {D D' r r' K K' : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hDD : D ≤ D') (hrr : r ≤ r') (hKK : K ≤ K') :
    hamon1963 D r K ≤ hamon1963 D' r' K' := by
  rw [hamon1963_real, hamon1963_real]
  have h1 : 0 ≤ D / 12 := by positivity
  have h2 : D / 12 ≤ D' / 12 := by linarith
  have hD' : 0 ≤ D' := le_trans hD hDD
  have hr' : 0 ≤ r' := le_trans hr hrr
  have h3 : 1651 / 10000 * (D / 12) * r ≤ 1651 / 10000 * (D' / 12) * r' := by
    apply mul_le_mul (by linarith) hrr hr (mul_nonneg (by norm_num) (by positivity))
  exact mul_le_mul h3 hKK hK (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hr')

/-- L: no daylight gives no PET. -/
theorem hamon1963_zero_daylight (r K : ℝ) : hamon1963 0 r K = 0 := by
  rw [hamon1963_real]; ring

/-- L: at 12 h of daylight and `K = 1`, `0.1651 ρ_sat`. -/
theorem hamon1963_twelve (r : ℝ) : hamon1963 12 r 1 = 0.1651 * r := by
  rw [hamon1963_real]; norm_num

/-! ## `pet.hamon_daily` (legacy linear kernel) -/

/-- W: on the active branch (`e_s > 0`) and for `T > -273.2` the division is a true division. -/
theorem hamonDaily_mul_denom {D e T : ℝ} (he : 0 < e) (hT : -273.2 < T) :
    hamonDaily D e T * (T + 273.2) = 29.8 * D * e := by
  rw [hamonDaily_real, ite_eq_left he, c2732]
  rw [c2732] at hT
  have h : T + 2732 / 10 ≠ 0 := by linarith
  rw [div_mul_cancel₀ _ h]; norm_num

/-- B: non-negative (the guard makes `e_s ≥ 0` unnecessary). -/
theorem hamonDaily_nonneg {D e T : ℝ} (hD : 0 ≤ D) (hT : -273.2 < T) :
    0 ≤ hamonDaily D e T := by
  rw [hamonDaily_real]
  split_ifs
  · have : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
    positivity
  · exact le_refl 0

/-- B: for `T ≥ 0` and `0 ≤ D ≤ 24`, at most `29.8 · 24 · e_s / 273.2`. -/
theorem hamonDaily_le {D e T : ℝ} (hD : 0 ≤ D) (hD24 : D ≤ 24) (he : 0 ≤ e) (hT : 0 ≤ T) :
    hamonDaily D e T ≤ 29.8 * 24 * e / 273.2 := by
  rw [hamonDaily_real]
  split_ifs with h
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have h1 : 0 ≤ D * e := mul_nonneg hD he
    have h2 : D * e ≤ 24 * e := by nlinarith
    nlinarith [mul_nonneg h1 hT, mul_nonneg he hT]
  · have : (0 : ℝ) ≤ 29.8 * 24 * e / 273.2 := by positivity
    linarith

/-- M: strictly increasing in the daylight hours `D` when `e_s > 0`. -/
theorem hamonDaily_strictMono_D {e T : ℝ} (he : 0 < e) (hT : -273.2 < T) :
    StrictMono (fun D => hamonDaily D e T) := by
  intro a b hab
  simp only [hamonDaily_real, ite_eq_left he]
  have : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  apply div_lt_div_of_pos_right _ this
  nlinarith

/-- M: strictly increasing in `e_s` on `e_s ≥ 0` when `D > 0` (across the guard at 0). -/
theorem hamonDaily_strictMonoOn_es {D T : ℝ} (hD : 0 < D) (hT : -273.2 < T) :
    StrictMonoOn (fun e => hamonDaily D e T) (Set.Ici 0) := by
  intro a ha b _ hab
  simp only [Set.mem_Ici] at ha
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hden : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  simp only [hamonDaily_real, ite_eq_left hb]
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0; simp only [lt_irrefl, ite_false]; positivity
  · rw [ite_eq_left hpos]
    apply div_lt_div_of_pos_right _ hden
    nlinarith

/-- M: strictly decreasing in `T` on `T > -273.2` for fixed `e_s > 0` and `D > 0`. -/
theorem hamonDaily_strictAntiOn_T {D e : ℝ} (hD : 0 < D) (he : 0 < e) :
    StrictAntiOn (fun T => hamonDaily D e T) (Set.Ioi (-273.2)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [hamonDaily_real, ite_eq_left he]
  rw [c2732] at ha hb
  apply div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- The Tetens function over `T + 273.2` is strictly increasing on `[0, 60]` °C (shared by the
two Hamon monotonicity-in-temperature statements). -/
@[eemt_helper] theorem svp_div_strictMonoOn :
    StrictMonoOn (fun T : ℝ => Pet.svp T / (T + 273.2)) (Set.Icc 0 60) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  simp only [Pet.svp_real, c2732]
  set ga := 1727 / 100 * a / (a + 2373 / 10) with hga
  set gb := 1727 / 100 * b / (b + 2373 / 10) with hgb
  have hP : 0 < (a + 2373 / 10) * (b + 2373 / 10) := by
    have : 0 < a + 2373 / 10 := by linarith
    have : 0 < b + 2373 / 10 := by linarith
    positivity
  have hA : a + 2373 / 10 ≠ 0 := by linarith
  have hB : b + 2373 / 10 ≠ 0 := by linarith
  have hdiff : gb - ga = 4098171 / 1000 * (b - a) / ((a + 2373 / 10) * (b + 2373 / 10)) := by
    rw [hga, hgb, div_sub_div _ _ hB hA, div_eq_div_iff (mul_ne_zero hB hA) (mul_ne_zero hA hB)]
    ring
  have hexp : Real.exp gb = Real.exp ga * Real.exp (gb - ga) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : 1 + (gb - ga) ≤ Real.exp (gb - ga) := by
    have := Real.add_one_le_exp (gb - ga); linarith
  have hQ : (a + 2373 / 10) * (b + 2373 / 10) < 4098171 / 1000 * (a + 2732 / 10) := by
    nlinarith
  have key : b + 2732 / 10 < (1 + (gb - ga)) * (a + 2732 / 10) := by
    have e1 : (1 + (gb - ga)) * (a + 2732 / 10) - (b + 2732 / 10) =
        (b - a) * (4098171 / 1000 * (a + 2732 / 10) - (a + 2373 / 10) * (b + 2373 / 10)) /
          ((a + 2373 / 10) * (b + 2373 / 10)) := by
      rw [hdiff, eq_div_iff hP.ne']
      have h := div_mul_cancel₀ (4098171 / 1000 * (b - a)) hP.ne'
      linear_combination (a + 2732 / 10) * h
    have : 0 < (b - a) * (4098171 / 1000 * (a + 2732 / 10) - (a + 2373 / 10) * (b + 2373 / 10)) /
        ((a + 2373 / 10) * (b + 2373 / 10)) := by
      apply div_pos _ hP
      exact mul_pos (by linarith) (by linarith)
    linarith
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hea : 0 < Real.exp ga := Real.exp_pos ga
  have ha2 : 0 < a + 2732 / 10 := by linarith
  calc 6108 / 10000 * Real.exp ga * (b + 2732 / 10)
      < 6108 / 10000 * Real.exp ga * ((1 + (gb - ga)) * (a + 2732 / 10)) := by gcongr
    _ ≤ 6108 / 10000 * Real.exp ga * (Real.exp (gb - ga) * (a + 2732 / 10)) := by gcongr
    _ = 6108 / 10000 * Real.exp gb * (a + 2732 / 10) := by rw [hexp]; ring

/-- M: composed with the Tetens function (`e_s = e°(T)`), the legacy kernel is strictly
increasing in `T` on `[0, 60]` °C for `D > 0`. -/
theorem hamonDaily_svp_strictMonoOn {D : ℝ} (hD : 0 < D) :
    StrictMonoOn (fun T => hamonDaily D (Pet.svp T) T) (Set.Icc 0 60) := by
  intro a ha b hb hab
  have hs : ∀ T : ℝ, 0 < Pet.svp T := fun T => by rw [Pet.svp_real]; positivity
  have h := svp_div_strictMonoOn ha hb hab
  simp only at h ⊢
  simp only [hamonDaily_real, ite_eq_left (hs a), ite_eq_left (hs b)]
  simp only [Set.mem_Icc] at ha hb
  have e : ∀ T : ℝ, 298 / 10 * D * Pet.svp T / (T + 2732 / 10) =
      298 / 10 * D * (Pet.svp T / (T + 273.2)) := fun T => by rw [c2732]; ring
  rw [e, e]
  have : 0 < 298 / 10 * D := by positivity
  exact mul_lt_mul_of_pos_left h this

/-- L: no daylight gives no PET. -/
theorem hamonDaily_zero_D (e T : ℝ) : hamonDaily 0 e T = 0 := by
  rw [hamonDaily_real]; split_ifs <;> simp

/-- L: no vapour pressure gives no PET (the guard). -/
theorem hamonDaily_zero_es (D T : ℝ) : hamonDaily D 0 T = 0 := by
  rw [hamonDaily_real]; simp

/-- E: the legacy linear kernel is Hamon (1963) (Lu et al. 2005 form, `K = 1`) with `e_mb = 10 e`
times a factor that depends on `T` only (the coefficients 29.8 and 0.1651 · 216.7 · 10 / 12 and
the offsets 273.2 and 273.3 differ). -/
theorem hamonDaily_eq_hamon1963 {D e T : ℝ} (he : 0 ≤ e) (hT : 0 ≤ T) :
    hamonDaily D e T = (29.8 * 12 / (0.1651 * 216.7 * 10)) * ((T + 273.3) / (T + 273.2)) *
      hamon1963 D (satVapourDensity (10 * e) T) 1 := by
  rw [hamonDaily_real, hamon1963_real, satVapourDensity_real, c2732, c2733]
  have h1 : T + 2732 / 10 ≠ 0 := by linarith
  have h2 : T + 2733 / 10 ≠ 0 := by linarith
  rcases he.eq_or_lt with h0 | hpos
  · subst h0; simp
  · rw [ite_eq_left hpos]; field_simp; norm_num; ring

/-- The factor of `hamonDaily_eq_hamon1963`: for `T ≥ 0`, `0.99952 < c(T) ≤ 0.999886` (arithmetic,
no kernel, so a helper). -/
@[eemt_helper] theorem hamon_factor_bounds {T : ℝ} (hT : 0 ≤ T) :
    0.99952 < (29.8 * 12 / (0.1651 * 216.7 * 10)) * ((T + 273.3) / (T + 273.2)) ∧
      (29.8 * 12 / (0.1651 * 216.7 * 10)) * ((T + 273.3) / (T + 273.2)) ≤ 0.999886 := by
  rw [c2732, c2733]
  have h1 : 0 < T + 2732 / 10 := by linarith
  constructor
  · have : (1 : ℝ) ≤ (T + 2733 / 10) / (T + 2732 / 10) := by
      rw [le_div_iff₀ h1]; linarith
    have hc : (0.99952 : ℝ) < 29.8 * 12 / (0.1651 * 216.7 * 10) := by norm_num
    nlinarith
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- E (the factor on the kernels): for `D ≥ 0`, `e ≥ 0`, `T ≥ 0` the legacy linear kernel lies
between 0.99952 and 0.999886 times Hamon (1963) with `K = 1` and `e_mb = 10 e`: the two forms
agree to 0.05 %. -/
theorem hamonDaily_hamon1963_factor_bounds {D e T : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) (hT : 0 ≤ T) :
    0.99952 * hamon1963 D (satVapourDensity (10 * e) T) 1 ≤ hamonDaily D e T ∧
      hamonDaily D e T ≤ 0.999886 * hamon1963 D (satVapourDensity (10 * e) T) 1 := by
  rw [hamonDaily_eq_hamon1963 he hT]
  have hb := hamon_factor_bounds hT
  have hr : 0 ≤ satVapourDensity (10 * e) T := by
    rw [satVapourDensity_real]
    have : (0 : ℝ) < T + 2733 / 10 := by linarith
    positivity
  have h0 : 0 ≤ hamon1963 D (satVapourDensity (10 * e) T) 1 :=
    hamon1963_nonneg hD hr (by norm_num)
  constructor <;> nlinarith [hb.1, hb.2]

/-! ## `pet.hamon_1961_haith_shoemaker` (SDR-007 B) -/

/-- W: for `T > -273.2` the division is a true division. -/
theorem hamonHaithShoemaker_mul_denom {H e T : ℝ} (hT : -273.2 < T) :
    hamonHaithShoemaker H e T * (T + 273.2) = 2.1 * H ^ 2 * e := by
  rw [hamonHaithShoemaker_real, c2732]
  rw [c2732] at hT
  have h : T + 2732 / 10 ≠ 0 := by linarith
  rw [div_mul_cancel₀ _ h]; norm_num

/-- B: non-negative for `e_s ≥ 0` and `T > -273.2` (any real `H`). -/
theorem hamonHaithShoemaker_nonneg {H e T : ℝ} (he : 0 ≤ e) (hT : -273.2 < T) :
    0 ≤ hamonHaithShoemaker H e T := by
  rw [hamonHaithShoemaker_real]
  have : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  positivity

/-- M: strictly increasing in `H ≥ 0` when `e_s > 0` and `T > -273.2`. -/
theorem hamonHaithShoemaker_strictMonoOn_H {e T : ℝ} (he : 0 < e) (hT : -273.2 < T) :
    StrictMonoOn (fun H => hamonHaithShoemaker H e T) (Set.Ici 0) := by
  intro a ha b _ hab
  simp only [Set.mem_Ici] at ha
  simp only [hamonHaithShoemaker_real]
  have : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  apply div_lt_div_of_pos_right _ this
  have : a ^ 2 < b ^ 2 := by nlinarith
  nlinarith

/-- M: monotone in `e_s` (the humidity input) for `T > -273.2`. -/
theorem hamonHaithShoemaker_mono_es {H e e' T : ℝ} (hee : e ≤ e') (hT : -273.2 < T) :
    hamonHaithShoemaker H e T ≤ hamonHaithShoemaker H e' T := by
  simp only [hamonHaithShoemaker_real]
  have : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  apply div_le_div_of_nonneg_right _ this.le
  have : 0 ≤ 21 / 10 * H ^ 2 := by positivity
  nlinarith

/-- M: composed with the Tetens function, strictly increasing in `T` on `[0, 60]` °C, `H > 0`. -/
theorem hamonHaithShoemaker_svp_strictMonoOn {H : ℝ} (hH : 0 < H) :
    StrictMonoOn (fun T => hamonHaithShoemaker H (Pet.svp T) T) (Set.Icc 0 60) := by
  intro a ha b hb hab
  have h := svp_div_strictMonoOn ha hb hab
  simp only at h ⊢
  have e : ∀ T : ℝ, hamonHaithShoemaker H (Pet.svp T) T =
      21 / 10 * H ^ 2 * (Pet.svp T / (T + 273.2)) := fun T => by
    rw [hamonHaithShoemaker_real, c2732]; ring
  rw [e, e]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- X (SDR-007): against the legacy linear kernel at `D = H`, the ratio is exactly `2.1 H / 29.8`;
the published quadratic form is the smaller one iff `H ≤ 29.8 / 2.1` (14.19 h). -/
@[eemt_divergence] theorem hamonHaithShoemaker_vs_hamonDaily {H e T : ℝ} (hH : 0 < H)
    (he : 0 < e) (hT : -273.2 < T) :
    hamonHaithShoemaker H e T / hamonDaily H e T = 2.1 * H / 29.8 ∧
      (hamonHaithShoemaker H e T ≤ hamonDaily H e T ↔ H ≤ 29.8 / 2.1) := by
  rw [hamonHaithShoemaker_real, hamonDaily_real, ite_eq_left he]
  have hden : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  constructor
  · rw [div_div_div_cancel_right₀ hden.ne', div_eq_div_iff (by positivity) (by norm_num),
      show (2.1 : ℝ) = 21 / 10 by norm_num]
    ring
  · rw [div_le_div_iff_of_pos_right hden]
    constructor
    · intro h
      have : H * (21 / 10 * H * e) ≤ H * (298 / 10 * e) := by nlinarith
      have := le_of_mul_le_mul_left this hH
      have : 21 / 10 * H ≤ 298 / 10 := le_of_mul_le_mul_right (by nlinarith) he
      norm_num; linarith
    · intro h
      norm_num at h
      have : 21 / 10 * H ≤ 298 / 10 := by linarith
      have : 21 / 10 * H * (H * e) ≤ 298 / 10 * (H * e) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      nlinarith

/-! ## SDR-068 A: the freezing rule on Hamon -/

/-- SDR-068 A: Hamon PET is 0 when the mean temperature is at or below 0 °C. -/
theorem petHamon_of_nonpos {H e T : ℝ} (hT : T ≤ 0) : petHamon H e T = 0 := by
  rw [petHamon_real, ite_eq_left hT]

/-- SDR-068 A: above 0 °C it is the published formula (SDR-007 B). -/
theorem petHamon_of_pos {H e T : ℝ} (hT : 0 < T) :
    petHamon H e T = hamonHaithShoemaker H e T := by
  rw [petHamon_real, ite_eq_right (not_le.mpr hT), hamonHaithShoemaker_real]

/-- B (SDR-068 A): with the freezing rule, Hamon PET is non-negative for every temperature. -/
theorem petHamon_nonneg {H e T : ℝ} (he : 0 ≤ e) : 0 ≤ petHamon H e T := by
  rcases le_or_gt T 0 with h | h
  · rw [petHamon_of_nonpos h]
  · rw [petHamon_of_pos h]; exact hamonHaithShoemaker_nonneg he (by linarith)

/-- M (SDR-068 A): with the freezing rule, Hamon PET is monotone in `e_s` at every temperature. -/
theorem petHamon_mono_es {H e e' T : ℝ} (hee : e ≤ e') : petHamon H e T ≤ petHamon H e' T := by
  rcases le_or_gt T 0 with h | h
  · rw [petHamon_of_nonpos h, petHamon_of_nonpos h]
  · rw [petHamon_of_pos h, petHamon_of_pos h]
    exact hamonHaithShoemaker_mono_es hee (by linarith)

/-! ## `pet.hamon_period` -/

/-- L: one day is the daily value. -/
theorem hamonPeriod_one (x : ℝ) : hamonPeriod 1 x = x := by
  rw [hamonPeriod_real]; ring

/-- The legacy linear kernel is additive in `D` (for fixed `e_s`, `T`). -/
@[eemt_helper] theorem hamonDaily_sum {ι : Type} (s : Finset ι) (D : ι → ℝ) (e T : ℝ) :
    hamonDaily (∑ i ∈ s, D i) e T = ∑ i ∈ s, hamonDaily (D i) e T := by
  simp only [hamonDaily_real]
  split_ifs
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  · simp

/-- E: for the linear kernel the period sum of daily values equals `n` times the value at the
mean daylight hours (fixed `e_s`, `T`): `Σ hamonDaily D_i = hamonPeriod n (hamonDaily D̄)`. -/
theorem hamonDaily_period_eq_sum {n : ℕ} (hn : 0 < n) (D : Fin n → ℝ) (e T : ℝ) :
    hamonPeriod (n : ℝ) (hamonDaily ((∑ i, D i) / n) e T) = ∑ i, hamonDaily (D i) e T := by
  rw [← hamonDaily_sum, hamonPeriod_real]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [hamonDaily_real]
  split_ifs
  · field_simp
  · simp

/-- B (Cauchy-Schwarz, SDR-007 B): for the quadratic kernel, `n` times the value at the mean
daylight hours never exceeds the sum of the daily values (`e_s ≥ 0`, `T > -273.2`). -/
theorem hamonHaithShoemaker_period_le_sum {n : ℕ} (hn : 0 < n) (H : Fin n → ℝ) {e T : ℝ}
    (he : 0 ≤ e) (hT : -273.2 < T) :
    hamonPeriod (n : ℝ) (hamonHaithShoemaker ((∑ i, H i) / n) e T) ≤
      ∑ i, hamonHaithShoemaker (H i) e T := by
  have hcs : (∑ i, H i) ^ 2 ≤ n * ∑ i, H i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := H)
    simpa using this
  have hden : 0 < T + 2732 / 10 := by rw [c2732] at hT; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [hamonPeriod_real, hamonHaithShoemaker_real]
  have hr : ∑ i, 21 / 10 * H i ^ 2 * e / (T + 2732 / 10) =
      21 / 10 * e / (T + 2732 / 10) * ∑ i, H i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hl : (n : ℝ) * (21 / 10 * ((∑ i, H i) / n) ^ 2 * e / (T + 2732 / 10)) =
      21 / 10 * e / (T + 2732 / 10) * ((∑ i, H i) ^ 2 / n) := by
    field_simp
  rw [hr, hl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hnpos]; linarith

end EEMT
