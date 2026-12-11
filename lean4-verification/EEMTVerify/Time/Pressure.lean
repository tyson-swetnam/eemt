-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Time.Conversions
import EEMTVerify.Climate.Humidity
/-!
# `time` family: pressure conversions

Rows `time.pa_to_kpa` (kernel `EEMT.Climate.paToKPa`, shared with
`climate.vapour_pressure_actual_daymet`; its bridges are in `EEMTVerify.Climate.Bridges`) and
`time.pa_to_hpa` (kernel `EEMT.Time.paToHPa`). Source of both: SI Brochure, 9th ed. v4.01,
Table 7 p.138 (hecto = 10², kilo = 10³).

Daymet delivers `vp` in Pa; the Tetens/Magnus reference pressure is 610.8 Pa, written 0.6108 kPa
(FAO-56 Eq. 11) or 6.108 hPa. The legacy constants 611 Pa and 6.11 hPa are a different (rounded)
pressure, and 101.3 kPa is not 101325 Pa (SDR-008). Statements are exact over ℝ; the vectors
check the Float kernels (one correctly rounded division each).
-/
namespace EEMT.Time
open EEMT.Units

/-! ## `time.pa_to_kpa` -/

/-- Equivalence: `(p / 1000) · 1000 = p`. -/
theorem paToKPa_inverse (p : ℝ) : EEMT.Climate.paToKPa p * 1000 = p := by
  rw [EEMT.Climate.paToKPa_real]; ring

/-- Limiting case: 610.8 Pa = 0.6108 kPa (the Tetens/Magnus reference, FAO-56 Eq. 11) and
101325 Pa = 101.325 kPa (standard atmosphere). -/
theorem magnusRef_units :
    EEMT.Climate.paToKPa (610.8 : ℝ) = 0.6108 ∧ EEMT.Climate.paToKPa (101325 : ℝ) = 101.325 := by
  simp only [EEMT.Climate.paToKPa_real]; norm_num

/-- Legacy defect (documented Pa constants): 611 Pa is not 0.6108 kPa, and 101.3 kPa is not
101325 Pa (differences of about 0.03 and 0.025 percent). -/
@[eemt_divergence] theorem docs_611_ne_6108 :
    EEMT.Climate.paToKPa (611 : ℝ) ≠ 0.6108 ∧ (101.3 : ℝ) ≠ EEMT.Climate.paToKPa 101325 := by
  simp only [EEMT.Climate.paToKPa_real]; norm_num

/-- U: kilo = 10³; the dimension (pressure) is unchanged. -/
@[eemt_unit_bridge] theorem paToKPa_units (p : ℝ) :
    (Qty.of p pascal).valIn kilopascal = EEMT.Climate.paToKPa p := by
  simp only [Qty.valIn, Qty.of_si, pascal, kilopascal, EEMT.Climate.paToKPa_real]; ring

/-! ## `time.pa_to_hpa` -/

@[eemt_bridge] theorem paToHPa_real' (p : ℝ) : paToHPa p = p / 100.0 := rfl
@[eemt_bridge] theorem paToHPa_real (p : ℝ) : paToHPa p = p / 100 := by
  rw [paToHPa_real']; norm_num

/-- Equivalence: Pa → hPa → kPa equals Pa → kPa, `(p / 100) / 10 = p / 1000`. -/
theorem hPa_kPa (p : ℝ) : paToHPa p / 10 = EEMT.Climate.paToKPa p := by
  rw [paToHPa_real, EEMT.Climate.paToKPa_real]; ring

/-- Limiting case: 610.8 Pa is 6.108 hPa, and 6.108 hPa / 10 = 0.6108 kPa (the hPa and kPa Tetens
constants are the same pressure), while 611 Pa = 6.11 hPa gives 0.611 kPa, not 0.6108. -/
theorem tetens_const_units :
    paToHPa (610.8 : ℝ) = 6.108 ∧ paToHPa (610.8 : ℝ) / 10 = 0.6108 ∧
      paToHPa (611 : ℝ) = 6.11 ∧ paToHPa (611 : ℝ) / 10 ≠ 0.6108 := by
  simp only [paToHPa_real]; norm_num

/-- U: hecto = 10²; the dimension (pressure) is unchanged. -/
@[eemt_unit_bridge] theorem paToHPa_units (p : ℝ) :
    (Qty.of p pascal).valIn hectopascal = paToHPa p := by
  simp only [Qty.valIn, Qty.of_si, pascal, hectopascal, paToHPa_real]; ring

end EEMT.Time
