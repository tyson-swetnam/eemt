-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Units.Qty
/-!
# Units as terms

SI base units have factor 1. A year is the 365-day year (`year365`), as in the pipelines.
-/
namespace EEMT.Units
open Dim

noncomputable def meter : Unit length := ⟨1, one_pos⟩
noncomputable def millimeter : Unit length := ⟨1 / 1000, by norm_num⟩
noncomputable def kilogram : Unit mass := ⟨1, one_pos⟩
noncomputable def gram : Unit mass := ⟨1 / 1000, by norm_num⟩
noncomputable def second : Unit time := ⟨1, one_pos⟩
noncomputable def hour : Unit time := ⟨3600, by norm_num⟩
noncomputable def day : Unit time := ⟨86400, by norm_num⟩
noncomputable def year365 : Unit time := ⟨365 * 86400, by norm_num⟩
noncomputable def kelvin : Unit temp := ⟨1, one_pos⟩
noncomputable def pascal : Unit pressure := ⟨1, one_pos⟩
noncomputable def hectopascal : Unit pressure := ⟨100, by norm_num⟩
noncomputable def kilopascal : Unit pressure := ⟨1000, by norm_num⟩
noncomputable def joule : Unit energy := ⟨1, one_pos⟩
noncomputable def megajoule : Unit energy := ⟨1000000, by norm_num⟩
noncomputable def watt : Unit power := ⟨1, one_pos⟩
noncomputable def wattHour : Unit energy := ⟨3600, by norm_num⟩

/-- g m⁻² yr⁻¹ (NPP) -/
noncomputable def gPerM2PerYr : Unit massFlux := gram / (meter * meter) / year365
/-- kg m⁻² (and mm of water at 1000 kg m⁻³) -/
noncomputable def kgPerM2 : Unit arealMass := kilogram / (meter * meter)
/-- kg m⁻³ -/
noncomputable def kgPerM3 : Unit density := kilogram / (meter * meter * meter)
/-- J m⁻² -/
noncomputable def jPerM2 : Unit energyPerArea := joule / (meter * meter)
/-- MJ m⁻² -/
noncomputable def mjPerM2 : Unit energyPerArea := megajoule / (meter * meter)
/-- Wh m⁻² -/
noncomputable def whPerM2 : Unit energyPerArea := wattHour / (meter * meter)
/-- W m⁻² -/
noncomputable def wPerM2 : Unit energyFlux := watt / (meter * meter)
/-- J kg⁻¹ -/
noncomputable def jPerKg : Unit specificEnergy := joule / kilogram

/-- Density of liquid water, 1000 kg m⁻³. -/
noncomputable def rhoWater : Qty density := Qty.of 1000 kgPerM3

/-- 1 mm of water is 1 kg m⁻² at ρ_w = 1000 kg m⁻³. -/
theorem mm_water_eq_kg_per_m2 (x : ℝ) :
    (rhoWater * Qty.of x millimeter : Qty arealMass).valIn kgPerM2 = x := by
  simp only [rhoWater, kgPerM3, kgPerM2, millimeter, kilogram, meter, Qty.valIn, Qty.mul_si,
    Qty.of_si, Unit.mul_factor, Unit.div_factor]
  ring

/-- 1 Wh m⁻² = 3600 J m⁻². -/
theorem whPerM2_in_jPerM2 (x : ℝ) : (Qty.of x whPerM2).valIn jPerM2 = 3600 * x := by
  simp only [whPerM2, jPerM2, wattHour, joule, meter, Qty.valIn, Qty.of_si, Unit.mul_factor,
    Unit.div_factor]
  ring

/-- 1 kPa = 10 hPa = 1000 Pa. -/
theorem kPa_in_hPa (x : ℝ) : (Qty.of x kilopascal).valIn hectopascal = 10 * x := by
  simp only [kilopascal, hectopascal, Qty.valIn, Qty.of_si]
  ring

end EEMT.Units
