-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Orbit
import EEMTVerify.Solar.Sunrise
/-!
# Legacy solar forms and their relation to the canonical kernels

* `Legacy.Rsun.declination` (rsun `declination`, clamped `asin`): equal to the canonical kernel
  over ℝ (the clamp is the identity), `rsun_declination_eq`.
* `Legacy.LeanV416.*`: the removed v4.16.0 Lean definitions
  (`lean4-verification/EEMTVerify/Solar/{Declination,SunriseSunset}.lean` at commit `5f83196`),
  transcribed over ℝ. Its day angle took a natural-number day; its sunrise used the tan form
  without a clamp. Both agree with the canonical kernels over ℝ, and the former `sorry`
  `dayLength_le_24` is proved here with its original statement and no extra hypothesis.

Other divergence theorems sit next to their kernels: `rsun_solarAzimuth_divergence`,
`grass_sunAzimuthAngle_divergence` (`EEMTVerify.Solar.Azimuth`), `rsun_sunriseSunset_pole`
(`EEMTVerify.Solar.Sunrise`), `docs_declinationCooper_divergence`,
`dayLengthNbSampled_lt_dayLength` (`EEMTVerify.Solar.Tier2`),
`noon_altitude_max_unrestricted_false` (`EEMTVerify.Solar.Position`).
-/
namespace EEMT.Solar.Legacy
open Real

/-- X: rsun's clamped declination equals the canonical kernel over ℝ (solar.rs:16-19, 107-109). -/
theorem rsun_declination_eq (d : ℝ) : Rsun.declination d = declination (dayAngle d) := by
  have h := declination_asin_arg_mem (dayAngle d)
  rw [Rsun.declination_real', declination_real', clampUnit_of_mem h.1 h.2]

namespace LeanV416

/-- `EEMTVerify.Solar.dayAngle` of the v4.16.0 project (Declination.lean:40-41): day as `ℕ`. -/
noncomputable def dayAngle (day : ℕ) : ℝ := 2 * Real.pi * (day : ℝ) / 365.25

/-- `EEMTVerify.Solar.sunriseArg` of the v4.16.0 project (SunriseSunset.lean:81-82). -/
noncomputable def sunriseArg (lat decl : ℝ) : ℝ := -(Real.tan lat * Real.tan decl)

/-- `EEMTVerify.Solar.sunriseHour` of the v4.16.0 project (SunriseSunset.lean:86-89). -/
noncomputable def sunriseHour (lat decl : ℝ) : ℝ :=
  (90 - Real.arccos (sunriseArg lat decl) * (180 / Real.pi)) / 15 + 6

/-- `EEMTVerify.Solar.sunsetHour` of the v4.16.0 project (SunriseSunset.lean:93-96). -/
noncomputable def sunsetHour (lat decl : ℝ) : ℝ :=
  (Real.arccos (sunriseArg lat decl) * (180 / Real.pi) - 90) / 15 + 18

/-- `EEMTVerify.Solar.dayLength` of the v4.16.0 project (SunriseSunset.lean:99-100). -/
noncomputable def dayLength (lat decl : ℝ) : ℝ := sunsetHour lat decl - sunriseHour lat decl

/-- The Nat-indexed legacy day angle is the kernel at the cast day: the two expressions are the
same text, so this is a bridge, not a property. -/
@[eemt_bridge] theorem dayAngle_eq (d : ℕ) : dayAngle d = EEMT.Solar.dayAngle (d : ℝ) := by
  rw [EEMT.Solar.dayAngle_real]; rfl

/-- The legacy tan-form day length equals the canonical clamp-form kernel for every real input
(Mathlib's `arccos` is constant outside `[-1, 1]` and `tan = sin / cos`). -/
theorem dayLength_eq (lat decl : ℝ) : dayLength lat decl = EEMT.Solar.dayLength lat decl := by
  have := pi_pos.ne'
  rw [EEMT.Solar.dayLength_real, sunriseHourAngle_eq_arccos, sunriseArg_eq_tan]
  show sunsetHour lat decl - sunriseHour lat decl = _
  simp only [sunsetHour, sunriseHour, sunriseArg]
  field_simp
  ring

/-- The former `sorry` of the v4.16.0 project, with its original statement. -/
theorem dayLength_le_24 (lat decl : ℝ) : dayLength lat decl ≤ 24 := by
  rw [dayLength_eq]; exact (dayLength_mem_Icc lat decl).2

end LeanV416
end EEMT.Solar.Legacy
