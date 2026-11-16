-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Position
/-!
# Sunrise, sunset and day length (SDR-027 A, SDR-028 A)

Rows `solar.sunrise_hour_angle`, `solar.sunrise_sunset_times`, `solar.day_length`. The canonical
form is the clamp form `ω_s = arccos(clamp(-C₃₃/C₃₁, -1, 1))` on the domain `|C₃₁| ≥ 1e-4`.

Over ℝ, `Real.arccos` is already constant outside `[-1, 1]`, so the clamp changes nothing
(`arccos_clampUnit`), and Mathlib's `tan x = sin x / cos x` (with `x / 0 = 0`) makes
`-C₃₃/C₃₁ = -tan φ tan δ` for every real input (`sunriseArg_eq_tan`). In Float the clamp matters
(rounding can push the argument just outside `[-1, 1]`), and the two forms differ where
`cos φ cos δ = 0`.

The legacy v4.16.0 statement `dayLength_le_24` (a `sorry`) was true as stated; it is proved here
verbatim for the legacy tan-form definition (`Legacy.LeanV416.dayLength_le_24`, in
`EEMTVerify.Solar.Legacy`) and for the canonical kernel (`dayLength_mem_Icc`).
-/
namespace EEMT.Solar
open Real

/-! ## `solar.sunrise_hour_angle` -/

/-- E: the code form `-C₃₃/C₃₁` equals the documented / FAO-56 form `-tan φ tan δ` (over ℝ for
every input; the registry states it under `cos φ ≠ 0`, `cos δ ≠ 0`). -/
theorem sunriseArg_eq_tan (φ δ : ℝ) : sunriseArg φ δ = -(tan φ * tan δ) := by
  rw [sunriseArg_real, tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_mul_div_comm]

/-- W: on the domain `C₃₁ ≠ 0`, `|C₃₃| ≤ |C₃₁|` the argument lies in `[-1, 1]`. -/
theorem sunriseArg_mem {φ δ : ℝ} (h0 : lumC31 φ δ ≠ 0) (h1 : |lumC33 φ δ| ≤ |lumC31 φ δ|) :
    -1 ≤ sunriseArg φ δ ∧ sunriseArg φ δ ≤ 1 := by
  have : |sunriseArg φ δ| ≤ 1 := by
    rw [show sunriseArg φ δ = -(lumC33 φ δ / lumC31 φ δ) from rfl, abs_neg, abs_div]
    exact (div_le_one (abs_pos.mpr h0)).mpr h1
  exact abs_le.mp this

/-- W: over ℝ the clamp is the identity on `arccos`, so `ω_s = arccos(-C₃₃/C₃₁)`. -/
theorem sunriseHourAngle_eq_arccos (φ δ : ℝ) :
    sunriseHourAngle φ δ = arccos (sunriseArg φ δ) := by
  rw [sunriseHourAngle_real', arccos_clampUnit]

/-- B: `0 ≤ ω_s ≤ π`. -/
theorem sunriseHourAngle_mem_Icc (φ δ : ℝ) :
    0 ≤ sunriseHourAngle φ δ ∧ sunriseHourAngle φ δ ≤ π := by
  rw [sunriseHourAngle_real']
  exact ⟨arccos_nonneg _, arccos_le_pi _⟩

/-- L: `ω_s = π/2` at the equinox (`δ = 0`) and on the equator (`φ = 0`). -/
theorem sunriseHourAngle_equinox_equator (φ δ : ℝ) :
    sunriseHourAngle φ 0 = π / 2 ∧ sunriseHourAngle 0 δ = π / 2 := by
  constructor <;> rw [sunriseHourAngle_eq_arccos, sunriseArg_real] <;> simp

/-- E: defining property: on the domain the sun is on the horizon at `±ω_s`. -/
theorem sinSolarAltitude_sunrise {φ δ : ℝ} (h0 : lumC31 φ δ ≠ 0)
    (h1 : |lumC33 φ δ| ≤ |lumC31 φ δ|) :
    sinSolarAltitude φ δ (sunriseHourAngle φ δ) = 0 ∧
      sinSolarAltitude φ δ (-sunriseHourAngle φ δ) = 0 := by
  have hm := sunriseArg_mem h0 h1
  have hc : cos (sunriseHourAngle φ δ) = -(lumC33 φ δ / lumC31 φ δ) := by
    rw [sunriseHourAngle_eq_arccos, cos_arccos hm.1 hm.2]; rfl
  have e : lumC33 φ δ / lumC31 φ δ * lumC31 φ δ = lumC33 φ δ := div_mul_cancel₀ _ h0
  have key : sinSolarAltitude φ δ (sunriseHourAngle φ δ) = 0 := by
    rw [sinSolarAltitude_real', hc]
    linear_combination -e
  exact ⟨key, by rw [sinSolarAltitude_neg_hour]; exact key⟩

/-- M: for `0 < φ < π/2`, `ω_s` is strictly increasing in `δ` on
`{δ | -π/2 < δ < π/2, |tan φ tan δ| ≤ 1}` (longer days in summer). -/
theorem sunriseHourAngle_strictMonoOn_north {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) :
    StrictMonoOn (fun δ => sunriseHourAngle φ δ)
      {δ | -(π / 2) < δ ∧ δ < π / 2 ∧ |tan φ * tan δ| ≤ 1} := by
  intro a ha b hb hab
  replace ha : -(π / 2) < a ∧ a < π / 2 ∧ |tan φ * tan a| ≤ 1 := ha
  replace hb : -(π / 2) < b ∧ b < π / 2 ∧ |tan φ * tan b| ≤ 1 := hb
  simp only [sunriseHourAngle_eq_arccos, sunriseArg_eq_tan]
  have ht : tan a < tan b := strictMonoOn_tan ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ hab
  have hp : 0 < tan φ := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hA := abs_le.mp ha.2.2
  have hB := abs_le.mp hb.2.2
  exact strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by nlinarith)

/-- M: for `-π/2 < φ < 0`, `ω_s` is strictly decreasing in `δ` on the same set. -/
theorem sunriseHourAngle_strictAntiOn_south {φ : ℝ} (h0 : φ < 0) (h1 : -(π / 2) < φ) :
    StrictAntiOn (fun δ => sunriseHourAngle φ δ)
      {δ | -(π / 2) < δ ∧ δ < π / 2 ∧ |tan φ * tan δ| ≤ 1} := by
  intro a ha b hb hab
  replace ha : -(π / 2) < a ∧ a < π / 2 ∧ |tan φ * tan a| ≤ 1 := ha
  replace hb : -(π / 2) < b ∧ b < π / 2 ∧ |tan φ * tan b| ≤ 1 := hb
  simp only [sunriseHourAngle_eq_arccos, sunriseArg_eq_tan]
  have ht : tan a < tan b := strictMonoOn_tan ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ hab
  have hp : tan φ < 0 := by
    have := tan_pos_of_pos_of_lt_pi_div_two (x := -φ) (by linarith) (by linarith)
    rw [tan_neg] at this; linarith
  have hA := abs_le.mp ha.2.2
  have hB := abs_le.mp hb.2.2
  exact strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by nlinarith)

/-- L: hemisphere symmetry `ω_s(-φ, δ) = π - ω_s(φ, δ)`. -/
theorem sunriseHourAngle_neg_lat (φ δ : ℝ) :
    sunriseHourAngle (-φ) δ = π - sunriseHourAngle φ δ := by
  rw [sunriseHourAngle_eq_arccos, sunriseHourAngle_eq_arccos, ← arccos_neg]
  congr 1
  rw [sunriseArg_real, sunriseArg_real, sin_neg, cos_neg]
  ring

/-! ## `solar.sunrise_sunset_times` -/

/-- W: on the domain `C₃₁ ≠ 0`, `|C₃₃| ≤ |C₃₁|` the clamp is the identity, so the clamp form
evaluates `arccos(-C₃₃/C₃₁)` itself; outside it the clamp gives the polar values. -/
theorem sunriseSunset_clamp_mem {φ δ : ℝ} (h0 : lumC31 φ δ ≠ 0)
    (h1 : |lumC33 φ δ| ≤ |lumC31 φ δ|) : clampUnit (sunriseArg φ δ) = sunriseArg φ δ := by
  have h := sunriseArg_mem h0 h1
  exact clampUnit_of_mem h.1 h.2

/-- E: the rsun / GRASS degree form of the normal branch equals the canonical form:
`(90 - (180/π) w)/15 + 6 = 12 - (12/π) w` and `((180/π) w - 90)/15 + 18 = 12 + (12/π) w`. -/
theorem rsun_sunriseSunsetDeg_eq (pom : ℝ) :
    Legacy.Rsun.sunriseSunsetDeg pom = (12 - 12 / π * arccos pom, 12 + 12 / π * arccos pom) := by
  rw [Legacy.Rsun.sunriseSunsetDeg_real]
  have := pi_pos.ne'
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

/-- E: the rsun three-way branch on `pom` (normal, `pom < -1`, `pom > 1`) equals the clamp
form. -/
theorem rsun_sunriseSunsetPom_eq (pom : ℝ) :
    Legacy.Rsun.sunriseSunsetPom pom =
      (12 - 12 / π * arccos (clampUnit pom), 12 + 12 / π * arccos (clampUnit pom)) := by
  have := pi_pos.ne'
  rw [arccos_clampUnit, Legacy.Rsun.sunriseSunsetPom_real]
  split_ifs with h1 h2
  · exact rsun_sunriseSunsetDeg_eq pom
  · have hp : pom ≤ -1 := by
      by_contra hc
      exact h1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [arccos_of_le_neg_one hp]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> norm_num
  · have hp : 1 ≤ pom := by
      by_contra hc
      exact h1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [arccos_of_one_le hp]
    refine Prod.ext ?_ ?_ <;> simp only <;> norm_num

/-- E/X (SDR-027): on the canonical domain `|C₃₁| ≥ 1e-4` rsun `sunrise_sunset` equals the
canonical kernel. -/
theorem rsun_sunriseSunset_eq {φ δ : ℝ} (h : 0.0001 ≤ |lumC31 φ δ|) :
    Legacy.Rsun.sunriseSunset φ δ = sunriseSunset φ δ := by
  rw [Legacy.Rsun.sunriseSunset_real]
  split_ifs with hc
  · exfalso; linarith
  · exfalso; linarith
  · rw [rsun_sunriseSunsetPom_eq, sunriseSunset_real, sunriseHourAngle_real']

/-- X (SDR-027 divergence, outside the canonical domain): at the pole rsun applies its own rule
(`C₃₃ > 0 ⇒ (0, 24)`) while the kernel over ℝ gives `(6, 18)`. -/
@[eemt_divergence] theorem rsun_sunriseSunset_pole :
    Legacy.Rsun.sunriseSunset (π / 2) 0.4 = (0, 24) ∧ sunriseSunset (π / 2) 0.4 = (6, 18) := by
  have hc : lumC31 (π / 2) 0.4 = 0 := by rw [lumC31_real, cos_pi_div_two, zero_mul]
  have hs : 0 < lumC33 (π / 2) 0.4 := by
    rw [lumC33_real, sin_pi_div_two, one_mul]
    exact sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  constructor
  · rw [Legacy.Rsun.sunriseSunset_real]
    split_ifs with h1
    · rfl
    · exfalso; rw [hc, abs_zero] at h1; norm_num at h1
  · rw [sunriseSunset_real, sunriseHourAngle_eq_arccos,
      show sunriseArg (π / 2) 0.4 = -(lumC33 (π / 2) 0.4 / lumC31 (π / 2) 0.4) from rfl, hc,
      div_zero, neg_zero, arccos_zero]
    have := pi_pos.ne'
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> norm_num

/-- B: `0 ≤ t_r ≤ 12 ≤ t_s ≤ 24` and `t_r + t_s = 24`. -/
theorem sunriseSunset_bounds (φ δ : ℝ) :
    0 ≤ sunriseHour φ δ ∧ sunriseHour φ δ ≤ 12 ∧ 12 ≤ sunsetHour φ δ ∧ sunsetHour φ δ ≤ 24 ∧
      sunriseHour φ δ + sunsetHour φ δ = 24 := by
  have hw := sunriseHourAngle_mem_Icc φ δ
  have hp := pi_pos
  have h12 : 12 / π * sunriseHourAngle φ δ ≤ 12 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith
  have h0 : 0 ≤ 12 / π * sunriseHourAngle φ δ := mul_nonneg (div_nonneg (by norm_num) hp.le) hw.1
  rw [sunriseHour_real, sunsetHour_real]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- L: equinox `(6, 18)`; polar day `(0, 24)`; polar night `(12, 12)`. -/
theorem sunriseSunset_special (φ δ : ℝ) :
    sunriseSunset φ 0 = (6, 18) ∧ (sunriseArg φ δ ≤ -1 → sunriseSunset φ δ = (0, 24)) ∧
      (1 ≤ sunriseArg φ δ → sunriseSunset φ δ = (12, 12)) := by
  have := pi_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [sunriseSunset_real, (sunriseHourAngle_equinox_equator φ δ).1]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> norm_num
  · intro h
    rw [sunriseSunset_real, sunriseHourAngle_eq_arccos, arccos_of_le_neg_one h]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> norm_num
  · intro h
    rw [sunriseSunset_real, sunriseHourAngle_eq_arccos, arccos_of_one_le h]
    refine Prod.ext ?_ ?_ <;> simp only <;> norm_num

/-- Sunrise and sunset as quantities: noon minus / plus the hour angle turned into time at 15°
per hour. -/
noncomputable def sunriseQ (φ δ : ℝ) : Units.Qty Units.Dim.time :=
  Units.Qty.of 12 Units.hour -
    Units.Solar.angleToHours (Units.Qty.of (sunriseHourAngle φ δ) Units.Solar.radian)

noncomputable def sunsetQ (φ δ : ℝ) : Units.Qty Units.Dim.time :=
  Units.Qty.of 12 Units.hour +
    Units.Solar.angleToHours (Units.Qty.of (sunriseHourAngle φ δ) Units.Solar.radian)

/-- U: angle / (π/12 rad per hour) is hours: the kernels read in hours. -/
@[eemt_unit_bridge] theorem sunriseSunset_units (φ δ : ℝ) :
    (sunriseQ φ δ).valIn Units.hour = sunriseHour φ δ ∧
      (sunsetQ φ δ).valIn Units.hour = sunsetHour φ δ := by
  have := pi_pos.ne'
  constructor <;>
  · simp only [sunriseQ, sunsetQ, Units.Solar.angleToHours, Units.Qty.cast, Units.Qty.valIn,
      Units.Qty.sub_si, Units.Qty.add_si, Units.Qty.div_si, Units.Qty.of_si,
      Units.Solar.earthRotation_si, Units.Solar.radian, Units.hour, sunriseHour_real,
      sunsetHour_real]
    field_simp

/-! ## `solar.day_length` -/

/-- E: `N = t_s - t_r` (FAO-56 Eq. 34 equals sunset minus sunrise). -/
theorem dayLength_eq_sunset_sub_sunrise (φ δ : ℝ) :
    dayLength φ δ = sunsetHour φ δ - sunriseHour φ δ := by
  rw [dayLength_real, sunsetHour_real, sunriseHour_real]; ring

/-- B: `0 ≤ N ≤ 24` (the canonical counterpart of the former `sorry` `dayLength_le_24`). -/
theorem dayLength_mem_Icc (φ δ : ℝ) : 0 ≤ dayLength φ δ ∧ dayLength φ δ ≤ 24 := by
  have h := sunriseSunset_bounds φ δ
  rw [dayLength_eq_sunset_sub_sunrise]
  constructor <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]

/-- L: 12 h at the equinox and on the equator. -/
theorem dayLength_equinox_equator (φ δ : ℝ) : dayLength φ 0 = 12 ∧ dayLength 0 δ = 12 := by
  have := pi_pos.ne'
  rw [dayLength_real, dayLength_real, (sunriseHourAngle_equinox_equator φ δ).1,
    (sunriseHourAngle_equinox_equator φ δ).2]
  constructor <;> (field_simp; try norm_num)

/-- M: for `0 < φ < π/2`, `N` is strictly increasing in `δ` on the normal branch with
`-π/2 < δ < π/2`, and monotone on `(-π/2, π/2)` for the clamp form. -/
theorem dayLength_mono_north {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) :
    StrictMonoOn (fun δ => dayLength φ δ)
        {δ | -(π / 2) < δ ∧ δ < π / 2 ∧ |tan φ * tan δ| ≤ 1} ∧
      MonotoneOn (fun δ => dayLength φ δ) (Set.Ioo (-(π / 2)) (π / 2)) := by
  have hp := pi_pos
  have hk : 0 < 24 / π := by positivity
  constructor
  · intro a ha b hb hab
    simp only [dayLength_real]
    exact mul_lt_mul_of_pos_left (sunriseHourAngle_strictMonoOn_north h0 h1 ha hb hab) hk
  · intro a ha b hb hab
    simp only [dayLength_real, sunriseHourAngle_real', sunriseArg_eq_tan]
    have ht : tan a ≤ tan b := strictMonoOn_tan.monotoneOn ha hb hab
    have htp : 0 < tan φ := tan_pos_of_pos_of_lt_pi_div_two h0 h1
    have hc : clampUnit (-(tan φ * tan b)) ≤ clampUnit (-(tan φ * tan a)) :=
      clampUnit_mono (by nlinarith)
    exact mul_le_mul_of_nonneg_left (antitone_arccos hc) hk.le

/-- M: the antitone versions for `-π/2 < φ < 0`. -/
theorem dayLength_anti_south {φ : ℝ} (h0 : φ < 0) (h1 : -(π / 2) < φ) :
    StrictAntiOn (fun δ => dayLength φ δ)
        {δ | -(π / 2) < δ ∧ δ < π / 2 ∧ |tan φ * tan δ| ≤ 1} ∧
      AntitoneOn (fun δ => dayLength φ δ) (Set.Ioo (-(π / 2)) (π / 2)) := by
  have hp := pi_pos
  have hk : 0 < 24 / π := by positivity
  constructor
  · intro a ha b hb hab
    simp only [dayLength_real]
    exact mul_lt_mul_of_pos_left (sunriseHourAngle_strictAntiOn_south h0 h1 ha hb hab) hk
  · intro a ha b hb hab
    simp only [dayLength_real, sunriseHourAngle_real', sunriseArg_eq_tan]
    have ht : tan a ≤ tan b := strictMonoOn_tan.monotoneOn ha hb hab
    have htp : tan φ < 0 := by
      have := tan_pos_of_pos_of_lt_pi_div_two (x := -φ) (by linarith) (by linarith)
      rw [tan_neg] at this; linarith
    have hc : clampUnit (-(tan φ * tan a)) ≤ clampUnit (-(tan φ * tan b)) :=
      clampUnit_mono (by nlinarith)
    exact mul_le_mul_of_nonneg_left (antitone_arccos hc) hk.le

/-- L: hemisphere complement `N(-φ, δ) + N(φ, δ) = 24` (for every input in the clamp form). -/
theorem dayLength_neg_lat (φ δ : ℝ) : dayLength (-φ) δ + dayLength φ δ = 24 := by
  have := pi_pos.ne'
  rw [dayLength_real, dayLength_real, sunriseHourAngle_neg_lat]
  field_simp
  ring

/-- U: the day length in hours is `2 ω_s` turned into time at 15° per hour, and
`3600 N` seconds (the unit of DAYMET `dayl`). -/
@[eemt_unit_bridge] theorem dayLength_units (φ δ : ℝ) :
    (Units.Solar.angleToHours
        (Units.Qty.of (2 * sunriseHourAngle φ δ) Units.Solar.radian)).valIn Units.hour =
      dayLength φ δ ∧
    (Units.Qty.of (dayLength φ δ) Units.hour).valIn Units.second = 3600 * dayLength φ δ := by
  have := pi_pos.ne'
  constructor
  · simp only [Units.Solar.angleToHours, Units.Qty.cast, Units.Qty.valIn, Units.Qty.div_si,
      Units.Qty.of_si, Units.Solar.earthRotation_si, Units.Solar.radian, Units.hour,
      dayLength_real]
    field_simp
    ring
  · simp only [Units.Qty.valIn, Units.Qty.of_si, Units.hour, Units.second]
    ring

end EEMT.Solar
