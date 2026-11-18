-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Lemmas
import EEMTVerify.Solar.Units
/-!
# Hour angle, direction coefficients, altitude, sun vector, sign convention

Rows `solar.hour_angle`, `solar.lum_constants`, `solar.sin_altitude`, `solar.altitude`,
`solar.sun_vector_horizontal`, `solar.sign_convention_grass` (SDR-021 A).

The legacy v4.16.0 statement `noon_altitude_max` (a `sorry`, false as stated) is restated with
the hypotheses `|φ| ≤ π/2`, `|δ| ≤ π/2` (`noon_altitude_max`); the unrestricted statement is
refuted at `(φ, δ, T) = (π, 0, π)` (`noon_altitude_max_unrestricted_false`).
-/
namespace EEMT.Solar
open Real

/-! ## `solar.hour_angle` -/

/-- M: strictly increasing in solar time. -/
theorem hourAngle_strictMono : StrictMono (hourAngle : ℝ → ℝ) := by
  intro a b hab
  rw [hourAngle_real, hourAngle_real]
  have := pi_pos
  gcongr

/-- B: on `0 ≤ t ≤ 24` the hour angle lies in `[-π, π]`. -/
theorem hourAngle_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h24 : t ≤ 24) :
    -π ≤ hourAngle t ∧ hourAngle t ≤ π := by
  rw [hourAngle_real]
  have := pi_pos
  constructor <;> nlinarith

/-- L: noon, 06:00 and 18:00. -/
theorem hourAngle_values :
    hourAngle (12 : ℝ) = 0 ∧ hourAngle (6 : ℝ) = -(π / 2) ∧ hourAngle (18 : ℝ) = π / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hourAngle_real] <;> ring

/-- L: negative before noon, positive after. -/
theorem hourAngle_sign {t : ℝ} : (t < 12 → hourAngle t < 0) ∧ (12 < t → 0 < hourAngle t) := by
  have := pi_pos
  constructor <;> intro h <;> rw [hourAngle_real] <;> nlinarith

/-- E: the paper's printed form `T = 0.261799 (t - 12)` (Hofierka & Šúri 2002 p. 5) differs from
the kernel by at most `1e-6 |t - 12|` rad (at most `1.2e-5` rad on `[0, 24]`). -/
theorem hourAngle_paper_literal (t : ℝ) :
    |hourAngle t - 0.261799 * (t - 12)| ≤ 1e-6 * |t - 12| := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  rw [hourAngle_real, ← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

/-- X: the GRASS mode-1 time angle (main.c:785-794: degrees, `+360` when negative, then
radians) has the same cosine and sine as the canonical hour angle, so every r.sun quantity that
uses only `cos T` and `sin T` is unchanged. -/
theorem grass_timeAngleMode1_cos_sin (t : ℝ) :
    cos (Legacy.Grass.timeAngleMode1 t) = cos (hourAngle t) ∧
      sin (Legacy.Grass.timeAngleMode1 t) = sin (hourAngle t) := by
  rw [Legacy.Grass.timeAngleMode1_real, Legacy.Grass.timeAngleDeg_real, hourAngle_real]
  split_ifs
  · rw [show π * ((t - 12) * 15 + 360) / 180 = π / 12 * (t - 12) + 2 * π by ring,
      cos_add_two_pi, sin_add_two_pi]
    exact ⟨rfl, rfl⟩
  · rw [show π * ((t - 12) * 15) / 180 = π / 12 * (t - 12) by ring]
    exact ⟨rfl, rfl⟩

/-- The hour angle as a quantity: 15° per hour times the solar time since noon. -/
noncomputable def hourAngleQ (t : Units.Qty Units.Dim.time) : Units.Qty Units.Dim.one :=
  Units.Solar.hoursToAngle (t - Units.Qty.of 12 Units.hour)

/-- U: 15 degrees per hour; the kernel's `π/12` is `15 · π/180` rad per hour. -/
@[eemt_unit_bridge] theorem hourAngle_units (t : ℝ) :
    (hourAngleQ (Units.Qty.of t Units.hour)).valIn Units.Solar.radian = hourAngle t ∧
      hourAngle t = π / 180 * (15 * (t - 12)) := by
  constructor
  · simp only [hourAngleQ, Units.Solar.hoursToAngle, Units.Qty.cast, Units.Qty.valIn,
      Units.Qty.mul_si, Units.Qty.sub_si, Units.Qty.of_si, Units.Solar.earthRotation_si,
      Units.Solar.radian, Units.hour, hourAngle_real]
    ring
  · rw [hourAngle_real]; ring

/-! ## `solar.lum_constants` -/

/-- B: each coefficient has absolute value at most 1. -/
theorem lumC_abs_le (φ δ : ℝ) :
    |lumC11 φ δ| ≤ 1 ∧ |lumC13 φ δ| ≤ 1 ∧ |lumC22 δ| ≤ 1 ∧ |lumC31 φ δ| ≤ 1 ∧
      |lumC33 φ δ| ≤ 1 := by
  rw [lumC11_real, lumC13_real, lumC22_real, lumC31_real, lumC33_real, abs_neg, abs_mul,
    abs_mul, abs_mul, abs_mul]
  refine ⟨?_, ?_, abs_cos_le_one _, ?_, ?_⟩ <;>
    exact (mul_le_mul (by first | exact abs_sin_le_one _ | exact abs_cos_le_one _)
      (by first | exact abs_sin_le_one _ | exact abs_cos_le_one _) (abs_nonneg _)
      zero_le_one).trans (le_of_eq (one_mul 1))

/-- B: `C₃₁ ≥ 0` for latitudes and declinations in `[-π/2, π/2]`. -/
theorem lumC31_nonneg {φ δ : ℝ} (hφ : |φ| ≤ π / 2) (hδ : |δ| ≤ π / 2) : 0 ≤ lumC31 φ δ := by
  rw [lumC31_real]
  rw [abs_le] at hφ hδ
  exact mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le hφ.1 hφ.2)
    (cos_nonneg_of_neg_pi_div_two_le_of_le hδ.1 hδ.2)

/-- L: sum and difference identities. -/
theorem lumC_sum_identities (φ δ : ℝ) :
    lumC31 φ δ + lumC33 φ δ = cos (φ - δ) ∧ lumC31 φ δ - lumC33 φ δ = cos (φ + δ) ∧
      lumC11 φ δ + lumC13 φ δ = sin (φ - δ) := by
  rw [lumC31_real, lumC33_real, lumC11_real, lumC13_real, cos_sub, cos_add, sin_sub]
  refine ⟨rfl, rfl, by ring⟩

/-- E: the orthogonality relations behind the unit-vector theorem. -/
theorem lumC_orthogonality (φ δ : ℝ) :
    lumC11 φ δ ^ 2 + lumC31 φ δ ^ 2 = lumC22 δ ^ 2 ∧
      lumC13 φ δ ^ 2 + lumC33 φ δ ^ 2 = sin δ ^ 2 ∧
      lumC11 φ δ * lumC13 φ δ + lumC31 φ δ * lumC33 φ δ = 0 := by
  rw [lumC11_real, lumC13_real, lumC22_real, lumC31_real, lumC33_real]
  refine ⟨?_, ?_, by ring⟩
  · linear_combination cos δ ^ 2 * sin_sq_add_cos_sq φ
  · linear_combination sin δ ^ 2 * cos_sq_add_sin_sq φ

/-- X: evaluating at `(-φ, -δ)` (GRASS-internal signs) negates `C₁₁`, `C₁₃` only. -/
theorem lumConstants_neg (φ δ : ℝ) :
    lumConstants (-φ) (-δ) = ⟨-lumC11 φ δ, -lumC13 φ δ, lumC22 δ, lumC31 φ δ, lumC33 φ δ⟩ := by
  rw [lumConstants_real', lumC11_real, lumC13_real, lumC22_real, lumC31_real, lumC33_real,
    lumC11_real, lumC13_real, lumC22_real, lumC31_real, lumC33_real]
  simp only [sin_neg, cos_neg]
  congr 1 <;> ring

/-! ## `solar.sin_altitude` -/

/-- B: `|sin h₀| ≤ 1` for all real arguments (through `abs_dot_le_one`). -/
theorem sinSolarAltitude_abs_le (φ δ T : ℝ) : |sinSolarAltitude φ δ T| ≤ 1 := by
  rw [sinSolarAltitude_real]
  have e : cos φ * cos δ * cos T + sin φ * sin δ = cos φ * (cos δ * cos T) + sin φ * sin δ := by
    ring
  rw [e]
  apply abs_dot_le_one (cos_sq_add_sin_sq φ)
  have h1 := cos_sq_le_one T
  have h2 := sin_sq_add_cos_sq δ
  nlinarith [sq_nonneg (cos δ), mul_le_mul_of_nonneg_left h1 (sq_nonneg (cos δ))]

/-- L: at noon `sin h₀ = cos(φ - δ)`; at midnight `sin h₀ = -cos(φ + δ)`. -/
theorem sinSolarAltitude_noon_midnight (φ δ : ℝ) :
    sinSolarAltitude φ δ 0 = cos (φ - δ) ∧ sinSolarAltitude φ δ π = -cos (φ + δ) := by
  rw [sinSolarAltitude_real, sinSolarAltitude_real, cos_zero, cos_pi, cos_sub, cos_add]
  constructor <;> ring

/-- L: even in the hour angle. -/
theorem sinSolarAltitude_neg_hour (φ δ T : ℝ) :
    sinSolarAltitude φ δ (-T) = sinSolarAltitude φ δ T := by
  rw [sinSolarAltitude_real, sinSolarAltitude_real, cos_neg]

/-- M (former `sorry` `noon_altitude_max`, restated with the hypotheses it needs): for
latitude and declination in `[-π/2, π/2]` the noon value is the daily maximum. -/
theorem noon_altitude_max {φ δ : ℝ} (hφ : |φ| ≤ π / 2) (hδ : |δ| ≤ π / 2) (T : ℝ) :
    sinSolarAltitude φ δ T ≤ sinSolarAltitude φ δ 0 := by
  have h := lumC31_nonneg hφ hδ
  rw [sinSolarAltitude_real', sinSolarAltitude_real', cos_zero]
  nlinarith [cos_le_one T]

/-- The unrestricted legacy statement is false: at `(φ, δ, T) = (π, 0, π)` it says `1 ≤ -1`. -/
@[eemt_divergence] theorem noon_altitude_max_unrestricted_false :
    ¬ ∀ φ δ T : ℝ, sinSolarAltitude φ δ T ≤ sinSolarAltitude φ δ 0 := by
  intro h
  have := h π 0 π
  rw [sinSolarAltitude_real, sinSolarAltitude_real] at this
  simp only [cos_pi, cos_zero, sin_zero, mul_zero, add_zero] at this
  norm_num at this

/-- M: with `C₃₁ ≥ 0`, `sin h₀` decreases on `[0, π]` and increases on `[-π, 0]`. -/
theorem sinSolarAltitude_mono_hour {φ δ : ℝ} (h : 0 ≤ lumC31 φ δ) :
    AntitoneOn (sinSolarAltitude φ δ) (Set.Icc 0 π) ∧
      MonotoneOn (sinSolarAltitude φ δ) (Set.Icc (-π) 0) := by
  constructor
  · intro a ha b hb hab
    rw [sinSolarAltitude_real', sinSolarAltitude_real']
    nlinarith [antitoneOn_cos ha hb hab]
  · intro a ha b hb hab
    rw [sinSolarAltitude_real', sinSolarAltitude_real']
    have hc : cos (-a) ≤ cos (-b) :=
      antitoneOn_cos ⟨by linarith [hb.2], by linarith [ha.1]⟩
        ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    rw [cos_neg, cos_neg] at hc
    nlinarith

/-- X: the GRASS-internal and astronomical conventions give the same `sin h₀`. -/
theorem sinSolarAltitude_neg_neg (φ δ T : ℝ) :
    sinSolarAltitude (-φ) (-δ) T = sinSolarAltitude φ δ T := by
  rw [sinSolarAltitude_real, sinSolarAltitude_real, sin_neg, sin_neg, cos_neg, cos_neg]
  ring

/-! ## `solar.altitude` -/

/-- W: `sin h₀` of the kernel is the `sin_altitude` kernel (the `asin` argument is in
`[-1, 1]`, so no clamping occurs over ℝ). -/
theorem sin_solarAltitude (φ δ T : ℝ) : sin (solarAltitude φ δ T) = sinSolarAltitude φ δ T := by
  rw [solarAltitude_real']
  have h := abs_le.mp (sinSolarAltitude_abs_le φ δ T)
  exact sin_arcsin h.1 h.2

/-- B: `-π/2 ≤ h₀ ≤ π/2`. -/
theorem solarAltitude_mem_Icc (φ δ T : ℝ) :
    -(π / 2) ≤ solarAltitude φ δ T ∧ solarAltitude φ δ T ≤ π / 2 := by
  rw [solarAltitude_real']
  exact ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩

/-- L: noon closed form `h₀ = π/2 - |φ - δ|` when `|φ - δ| ≤ π`. -/
theorem solarAltitude_noon {φ δ : ℝ} (h : |φ - δ| ≤ π) :
    solarAltitude φ δ 0 = π / 2 - |φ - δ| := by
  rw [solarAltitude_real', (sinSolarAltitude_noon_midnight φ δ).1, ← cos_abs,
    ← sin_pi_div_two_sub]
  exact arcsin_sin (by linarith) (by linarith [abs_nonneg (φ - δ)])

/-- The altitude is monotone in `sin h₀` (`arcsin` is monotone); used to transfer the noon
maximum to the angle. -/
@[eemt_helper] theorem solarAltitude_mono {φ δ T φ' δ' T' : ℝ}
    (h : sinSolarAltitude φ δ T ≤ sinSolarAltitude φ' δ' T') :
    solarAltitude φ δ T ≤ solarAltitude φ' δ' T' := by
  rw [solarAltitude_real', solarAltitude_real']
  exact arcsin_le_arcsin h

/-- M: noon maximum of the altitude angle. -/
theorem solarAltitude_noon_max {φ δ : ℝ} (hφ : |φ| ≤ π / 2) (hδ : |δ| ≤ π / 2) (T : ℝ) :
    solarAltitude φ δ T ≤ solarAltitude φ δ 0 :=
  solarAltitude_mono (noon_altitude_max hφ hδ T)

/-! ## `solar.sun_vector_horizontal` -/

/-- E: `(L_x, L_y, sin h₀)` is a unit vector. -/
theorem sun_direction_unit_vector (φ δ T : ℝ) :
    sunDirX δ T ^ 2 + sunDirY φ δ T ^ 2 + sinSolarAltitude φ δ T ^ 2 = 1 := by
  rw [sunDirX_real, sunDirY_real, sinSolarAltitude_real]
  linear_combination (cos δ ^ 2 * cos T ^ 2 + sin δ ^ 2) * sin_sq_add_cos_sq φ +
    cos δ ^ 2 * sin_sq_add_cos_sq T + sin_sq_add_cos_sq δ

/-- E: `√(L_x² + L_y²) = cos h₀` (the `pom` of the azimuth code). -/
theorem sqrt_sunDir_eq_cos_altitude (φ δ T : ℝ) :
    √(sunDirX δ T ^ 2 + sunDirY φ δ T ^ 2) = cos (solarAltitude φ δ T) := by
  rw [solarAltitude_real', cos_arcsin]
  congr 1
  linarith [sun_direction_unit_vector φ δ T]

/-- E: rotation form: `(L_x, L_y, sin h₀)` is the equatorial unit vector
`e = (cos δ cos T, cos δ sin T, sin δ)` expressed in (east, south, up) for astronomical signs. -/
theorem sunDir_rotation (φ δ T : ℝ) :
    let e₁ := cos δ * cos T
    let e₂ := cos δ * sin T
    let e₃ := sin δ
    sunDirX δ T = -e₂ ∧ sunDirY φ δ T = sin φ * e₁ - cos φ * e₃ ∧
      sinSolarAltitude φ δ T = cos φ * e₁ + sin φ * e₃ := by
  simp only
  rw [sunDirX_real, sunDirY_real, sinSolarAltitude_real]
  refine ⟨rfl, by ring, by ring⟩

/-- L: `L_x = 0` at noon, and `L_x > 0` (sun east of the meridian) before noon. -/
theorem sunDirX_noon_morning (δ : ℝ) :
    sunDirX δ 0 = 0 ∧ ∀ T, 0 < cos δ → -π < T → T < 0 → 0 < sunDirX δ T := by
  refine ⟨by rw [sunDirX_real, sin_zero, mul_zero, neg_zero], ?_⟩
  intro T hc h1 h2
  rw [sunDirX_real]
  have := sin_neg_of_neg_of_neg_pi_lt h2 h1
  nlinarith

/-- X: under `(φ, δ) ↦ (-φ, -δ)` `L_x` is unchanged and `L_y` changes sign. -/
theorem sunDir_neg_neg (φ δ T : ℝ) :
    sunDirX (-δ) T = sunDirX δ T ∧ sunDirY (-φ) (-δ) T = -sunDirY φ δ T := by
  rw [sunDirX_real, sunDirX_real, sunDirY_real, sunDirY_real, sin_neg, sin_neg, cos_neg,
    cos_neg]
  constructor <;> ring

/-! ## `solar.sign_convention_grass` (kernel `EEMT.AstroAngles.toGrass`)

The coefficient, sun-vector and `sin h₀` relations under `(φ, δ) ↦ (-φ, -δ)` are
`lumConstants_neg`, `sunDir_neg_neg` and `sinSolarAltitude_neg_neg` above; `toGrass` is that map
by its bridge, so they are not restated here. -/

/-- X: the sunrise argument is invariant under the GRASS sign convention, hence so are the
sunrise hour angle, sunrise, sunset and day length. -/
theorem grassSigns_invariants (a : AstroAngles ℝ) :
    sunriseArg a.toGrass.lat a.toGrass.decl = sunriseArg a.lat a.decl ∧
      sunriseHourAngle a.toGrass.lat a.toGrass.decl = sunriseHourAngle a.lat a.decl ∧
      sunriseSunset a.toGrass.lat a.toGrass.decl = sunriseSunset a.lat a.decl ∧
      dayLength a.toGrass.lat a.toGrass.decl = dayLength a.lat a.decl := by
  rw [AstroAngles.toGrass_real']
  have harg : sunriseArg (-a.lat) (-a.decl) = sunriseArg a.lat a.decl := by
    rw [sunriseArg_real, sunriseArg_real, sin_neg, sin_neg, cos_neg, cos_neg, neg_mul_neg]
  have hw : sunriseHourAngle (-a.lat) (-a.decl) = sunriseHourAngle a.lat a.decl := by
    rw [sunriseHourAngle_real', sunriseHourAngle_real', harg]
  refine ⟨harg, hw, ?_, ?_⟩
  · rw [sunriseSunset_real, sunriseSunset_real, hw]
  · rw [dayLength_real, dayLength_real, hw]

end EEMT.Solar
