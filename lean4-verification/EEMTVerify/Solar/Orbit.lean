-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Lemmas
import EEMTVerify.Units.SI
/-!
# Day angle, declination, distance factor, extraterrestrial irradiance

Rows `solar.day_angle`, `solar.declination`, `solar.eccentricity_factor`,
`solar.extraterrestrial_normal_irradiance` (SDR-019 A, SDR-020 A).

What is proved is a property of the formulas over ℝ. It does not show that the r.sun/ESRA
declination or distance factor describe the Earth's orbit, nor that a Float evaluation stays
within any bound of the real value.

Sign convention: `declination` is astronomical (positive in June). The GRASS-internal value is
`comDeclin = -declination` (main.c:2126). The legacy v4.16.0 statement
`declination_january_negative : declination 0 < 0` (a `sorry`) is restated here against the
named convention: `declination_zero_neg`, `declination_day1_neg` (astronomical, negative in
January) and `comDeclin_day1_pos` (GRASS-internal, positive in January).
-/
namespace EEMT.Solar
open Real

/-! ## `solar.day_angle` -/

/-- W: the only division is by the literal 365.25. -/
theorem dayAngle_mul_denom (j : ℝ) : dayAngle j * 365.25 = 2 * π * j := by
  rw [dayAngle_real, div_mul_cancel₀ _ (by norm_num : (365.25 : ℝ) ≠ 0)]

/-- M: strictly increasing. -/
theorem dayAngle_strictMono : StrictMono (dayAngle : ℝ → ℝ) := by
  intro a b hab
  rw [dayAngle_real, dayAngle_real]
  have := pi_pos
  gcongr

/-- B: on calendar days 1..365 the day angle lies in `(0, 2π)`. -/
theorem dayAngle_mem_Ioo {j : ℝ} (h1 : 1 ≤ j) (h2 : j ≤ 365) :
    0 < dayAngle j ∧ dayAngle j < 2 * π := by
  have hp := pi_pos
  rw [dayAngle_real]
  constructor
  · apply div_pos _ (by norm_num)
    positivity
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- L: `dayAngle 0 = 0`. -/
theorem dayAngle_zero : dayAngle (0 : ℝ) = 0 := by
  rw [dayAngle_real]; simp

/-- L: `dayAngle 365.25 = 2π`. -/
theorem dayAngle_year : dayAngle (365.25 : ℝ) = 2 * π := by
  rw [dayAngle_real, mul_div_assoc, div_self (by norm_num), mul_one]

/-! ## `solar.declination` -/

/-- W: the `asin` argument lies in `[-1, 1]` for every real day angle. -/
theorem declination_asin_arg_mem (x : ℝ) :
    -1 ≤ 0.3978 * Real.sin (declinationArg x) ∧ 0.3978 * Real.sin (declinationArg x) ≤ 1 := by
  have h1 := neg_one_le_sin (declinationArg x)
  have h2 := sin_le_one (declinationArg x)
  constructor <;> linarith

/-- E: `sin δ = 0.3978 sin(declinationArg j')` (the `asin` is undone exactly). -/
theorem sin_declination (x : ℝ) :
    Real.sin (declination x) = 0.3978 * Real.sin (declinationArg x) := by
  rw [declination_real']
  exact sin_arcsin (declination_asin_arg_mem x).1 (declination_asin_arg_mem x).2

/-- Former `sorry` `EEMTVerify.Trig.arcsin_mul_sin_bounded` (v4.16.0
`Foundation/Trigonometry.lean:40`): `|arcsin (a sin x)| ≤ arcsin |a|`. The original statement
carried the hypothesis `|a| ≤ 1`; it is not needed (Mathlib's `arcsin` is monotone on all of ℝ),
so the lemma is stated without it, which implies the original. It mentions no kernel, so it is a
helper; `declination_abs_le` is its case `a = 0.3978`. -/
@[eemt_helper] theorem arcsin_mul_sin_bounded (a x : ℝ) :
    |arcsin (a * Real.sin x)| ≤ arcsin |a| := by
  have hs : |a * Real.sin x| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one x)
  rw [abs_le] at hs ⊢
  constructor
  · rw [← arcsin_neg]; exact arcsin_le_arcsin hs.1
  · exact arcsin_le_arcsin hs.2

/-- B: `|δ| ≤ arcsin 0.3978` for every real day angle (the legacy `declination_bounded`,
re-proved on the kernel through `arcsin_mul_sin_bounded`). -/
theorem declination_abs_le (x : ℝ) : |declination x| ≤ arcsin 0.3978 := by
  have h := arcsin_mul_sin_bounded 0.3978 (declinationArg x)
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 0.3978), ← declination_real'] at h

/-- Numeric enclosure `0.4091 < arcsin 0.3978 < 0.40927` (a fact about the constant, not about
the kernel; used by `declination_abs_lt`). -/
@[eemt_helper] theorem arcsin_03978_bounds : 0.4091 < arcsin (0.3978 : ℝ) ∧ arcsin (0.3978 : ℝ) < 0.40927 := by
  have hp := pi_gt_three
  constructor
  · have hs : Real.sin 0.4091 < 0.3978 := by
      have := sin_le_quintic (x := (0.4091 : ℝ)) (by norm_num)
      norm_num at this
      linarith
    calc (0.4091 : ℝ) = arcsin (Real.sin 0.4091) := (arcsin_sin (by linarith) (by linarith)).symm
      _ < arcsin 0.3978 := arcsin_lt_arcsin (by linarith [neg_one_le_sin (0.4091 : ℝ)]) hs
          (by norm_num)
  · have hs : 0.3978 < Real.sin 0.40927 := by
      have := Real.sin_ge_sub_cube (x := (0.40927 : ℝ)) (by norm_num)
      norm_num at this
      linarith
    calc arcsin (0.3978 : ℝ) < arcsin (Real.sin 0.40927) :=
          arcsin_lt_arcsin (by norm_num) hs (sin_le_one _)
      _ = 0.40927 := arcsin_sin (by linarith) (by linarith)

/-- `arcsin 0.3978 < 23.45°` (a fact about the constant; used by `declination_abs_lt`). -/
@[eemt_helper] theorem arcsin_03978_lt_23_45_deg : arcsin (0.3978 : ℝ) < 23.45 * π / 180 := by
  have := arcsin_03978_bounds.2
  have := pi_gt_d6
  linarith

/-- B: the declination never reaches `0.40927` rad nor `23.45°` (the obliquity often quoted for
the Cooper form); with `declination_abs_le` and `0.4091 < arcsin 0.3978` this encloses the
kernel's amplitude. -/
theorem declination_abs_lt (x : ℝ) :
    |declination x| < 0.40927 ∧ |declination x| < 23.45 * π / 180 :=
  ⟨(declination_abs_le x).trans_lt arcsin_03978_bounds.2,
    (declination_abs_le x).trans_lt arcsin_03978_lt_23_45_deg⟩

/-- L (former `sorry` `declination_january_negative`, which stated `declination 0 < 0` for the
legacy day-indexed function): at day angle 0 the astronomical declination is negative. -/
theorem declination_zero_neg : declination (0 : ℝ) < 0 := by
  rw [declination_real', arcsin_lt_zero]
  have e : declinationArg (0 : ℝ) = 0 - 1.4 + 0.0355 * Real.sin (0 - 0.0489) :=
    declinationArg_real 0
  have h1 := neg_one_le_sin (0 - 0.0489 : ℝ)
  have h2 := sin_le_one (0 - 0.0489 : ℝ)
  have hp := pi_gt_three
  have hs := sin_neg_of_neg_of_neg_pi_lt (x := declinationArg (0 : ℝ)) (by rw [e]; linarith)
    (by rw [e]; linarith)
  linarith

/-- L: on day 1 the astronomical declination is negative (inner argument in `(-π, 0)`). -/
theorem declination_day1_neg : declination (dayAngle (1 : ℝ)) < 0 := by
  rw [declination_real', arcsin_lt_zero]
  have e := declinationArg_real (dayAngle (1 : ℝ))
  have hj : dayAngle (1 : ℝ) = 8 / 1461 * π := by rw [dayAngle_real]; ring
  have h1 := neg_one_le_sin (dayAngle (1 : ℝ) - 0.0489)
  have h2 := sin_le_one (dayAngle (1 : ℝ) - 0.0489)
  have hp := pi_gt_three
  have hp' := pi_lt_d2
  have hs := sin_neg_of_neg_of_neg_pi_lt (x := declinationArg (dayAngle (1 : ℝ)))
    (by rw [e]; linarith) (by rw [e]; linarith)
  linarith

/-- L: on day 172 the astronomical declination is positive (inner argument in `(0, π)`). -/
theorem declination_day172_pos : 0 < declination (dayAngle (172 : ℝ)) := by
  rw [declination_real', arcsin_pos]
  have e := declinationArg_real (dayAngle (172 : ℝ))
  have hj : dayAngle (172 : ℝ) = 1376 / 1461 * π := by rw [dayAngle_real]; ring
  have h1 := neg_one_le_sin (dayAngle (172 : ℝ) - 0.0489)
  have h2 := sin_le_one (dayAngle (172 : ℝ) - 0.0489)
  have hp := pi_gt_d2
  have hp' := pi_lt_d2
  have hs := sin_pos_of_pos_of_lt_pi (x := declinationArg (dayAngle (172 : ℝ)))
    (by rw [e]; linarith) (by rw [e]; linarith)
  linarith

/-- X: GRASS `com_declin` is the negative of the astronomical declination (main.c:2126); its
sine changes sign and its cosine does not. -/
theorem comDeclin_eq_neg (x : ℝ) :
    comDeclin x = -declination x ∧ Real.sin (comDeclin x) = -Real.sin (declination x) ∧
      Real.cos (comDeclin x) = Real.cos (declination x) := by
  have h : comDeclin x = -declination x := by rw [comDeclin_real', declination_real']
  refine ⟨h, ?_, ?_⟩ <;> rw [h]
  · exact Real.sin_neg _
  · exact Real.cos_neg _

/-- X: the GRASS-internal declination is the declination of the `GrassAngles` image. -/
theorem comDeclin_toGrass (φ x : ℝ) :
    (AstroAngles.toGrass ⟨φ, declination x⟩ : GrassAngles ℝ).decl = comDeclin x := by
  rw [AstroAngles.toGrass_real, (comDeclin_eq_neg x).1]

/-- L: in the GRASS-internal convention the January declination is positive. -/
theorem comDeclin_day1_pos : 0 < comDeclin (dayAngle (1 : ℝ)) := by
  rw [(comDeclin_eq_neg _).1]
  linarith [declination_day1_neg]

/-! ## `solar.eccentricity_factor` -/

/-- B: `0.96656 ≤ ε ≤ 1.03344` for every real day angle. -/
theorem eccentricityFactor_bounds (x : ℝ) :
    0.96656 ≤ eccentricityFactor x ∧ eccentricityFactor x ≤ 1.03344 := by
  rw [eccentricityFactor_real]
  have := neg_one_le_cos (x - 0.048869)
  have := cos_le_one (x - 0.048869)
  constructor <;> linarith

@[eemt_helper] theorem eccentricityFactor_pos (x : ℝ) : 0 < eccentricityFactor x := by
  linarith [(eccentricityFactor_bounds x).1]

/-- L: the upper bound is attained at `j' = 0.048869` (perigee) ... -/
theorem eccentricityFactor_max : eccentricityFactor (0.048869 : ℝ) = 1.03344 := by
  rw [eccentricityFactor_real, sub_self, cos_zero]; norm_num

/-- L: ... and the lower bound half an orbit later. -/
theorem eccentricityFactor_min : eccentricityFactor (0.048869 + π) = 0.96656 := by
  rw [eccentricityFactor_real, show (0.048869 : ℝ) + π - 0.048869 = π by ring, cos_pi]
  norm_num

/-- E: the kernel, whose phase is the literal `0.048869`, differs from the form with the exact
perigee day angle `2π · 2.8408 / 365.25` (rsunlib.c:116-118) by at most `0.03344 · 1e-6` for
every day angle. -/
theorem eccentricity_perigee_constant (x : ℝ) :
    |eccentricityFactor x - (1 + 0.03344 * Real.cos (x - 2 * π * 2.8408 / 365.25))| ≤
      0.03344 * 1e-6 := by
  rw [eccentricityFactor_real]
  have hc := Real.abs_cos_sub_cos_le (x - 0.048869) (x - 2 * π * 2.8408 / 365.25)
  have hd : |(x - 0.048869) - (x - 2 * π * 2.8408 / 365.25)| ≤ 1e-6 := by
    have := pi_gt_d6
    have := pi_lt_d6
    rw [show (x - 0.048869) - (x - 2 * π * 2.8408 / 365.25) =
      2 * π * 2.8408 / 365.25 - 0.048869 by ring, abs_le]
    constructor <;> norm_num <;> linarith
  have e : 1 + 0.03344 * Real.cos (x - 0.048869) -
      (1 + 0.03344 * Real.cos (x - 2 * π * 2.8408 / 365.25)) =
      0.03344 * (Real.cos (x - 0.048869) - Real.cos (x - 2 * π * 2.8408 / 365.25)) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.03344)]
  exact mul_le_mul_of_nonneg_left (hc.trans hd) (by norm_num)

/-! ## `solar.extraterrestrial_normal_irradiance` -/

/-- B: `0.96656 I₀ ≤ G₀ ≤ 1.03344 I₀` for `I₀ > 0`. -/
theorem extraterrestrialNormal_bounds {I0 : ℝ} (h : 0 < I0) (x : ℝ) :
    0.96656 * I0 ≤ extraterrestrialNormal I0 x ∧ extraterrestrialNormal I0 x ≤ 1.03344 * I0 := by
  rw [extraterrestrialNormal_real']
  have := eccentricityFactor_bounds x
  constructor <;> nlinarith [this.1, this.2]

/-- B: at the r.sun default `I₀ = 1367` the interval is exactly `[1321.28752, 1412.71248]`. -/
theorem extraterrestrialNormal_1367_bounds (x : ℝ) :
    1321.28752 ≤ extraterrestrialNormal 1367 x ∧ extraterrestrialNormal 1367 x ≤ 1412.71248 := by
  have := extraterrestrialNormal_bounds (I0 := 1367) (by norm_num) x
  constructor <;> linarith [this.1, this.2]

/-- M: strictly increasing in `I₀` ... -/
theorem extraterrestrialNormal_strictMono (x : ℝ) :
    StrictMono (fun I0 : ℝ => extraterrestrialNormal I0 x) := by
  intro a b hab
  simp only [extraterrestrialNormal_real']
  exact mul_lt_mul_of_pos_right hab (eccentricityFactor_pos x)

/-- M: ... and linear in it. -/
theorem extraterrestrialNormal_smul (c I0 x : ℝ) :
    extraterrestrialNormal (c * I0) x = c * extraterrestrialNormal I0 x := by
  simp only [extraterrestrialNormal_real']; ring

/-- X: the SDR-019 alternative (1361 W m⁻²) is one constant factor `1361/1367` of the canonical
value. -/
theorem extraterrestrialNormal_1361 (x : ℝ) :
    extraterrestrialNormal 1361 x = (1361 / 1367) * extraterrestrialNormal 1367 x := by
  rw [← extraterrestrialNormal_smul]; norm_num

/-- `G₀` as a quantity: an irradiance times the dimensionless factor `ε`. -/
noncomputable def extraterrestrialNormalQ (I0 : Units.Qty Units.Dim.energyFlux) (x : ℝ) :
    Units.Qty Units.Dim.energyFlux :=
  eccentricityFactor x • I0

/-- U: `I₀` in W m⁻² times `ε` is `G₀` in W m⁻². -/
@[eemt_unit_bridge] theorem extraterrestrialNormal_units (I0 x : ℝ) :
    (extraterrestrialNormalQ (Units.Qty.of I0 Units.wPerM2) x).valIn Units.wPerM2 =
      extraterrestrialNormal I0 x := by
  simp only [extraterrestrialNormalQ, Units.Qty.valIn, Units.Qty.smul_si, Units.Qty.of_si,
    extraterrestrialNormal_real', Units.wPerM2, Units.Unit.div_factor, Units.Unit.mul_factor,
    Units.watt, Units.meter]
  ring

end EEMT.Solar
