-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Units
/-!
# `pet.energy_to_water_depth`

`h = E / λ` with `λ = 2.45e6` J kg⁻¹ (FAO-56 ch. 3 Eq. 20 and Box 8; SDR-022): an energy total
per area as the depth of water it evaporates, in kg m⁻², which is mm at the water density
1000 kg m⁻³ (SDR-038 A). The legacy Penman line divides by 2450000 for this conversion
(eemt/eemt/reemt.sh:181 at master 1bc6e9d).

What is proved is a statement over ℝ; the reference vectors check the Float kernel (one correctly
rounded division by an exactly representable constant).
-/
namespace EEMT
open EEMT.Units

@[eemt_bridge] theorem energyToWaterDepth_real' (E : ℝ) : energyToWaterDepth E = E / 2.45e6 := rfl
@[eemt_bridge] theorem energyToWaterDepth_real (E : ℝ) : energyToWaterDepth E = E / 2450000 := by
  rw [energyToWaterDepth_real']; norm_num

/-- E (FAO-56 Eq. 20): 1 MJ m⁻² is `1 / 2.45` mm, and the printed factor 0.408 is that value
rounded: `|1/2.45 − 0.408| < 2·10⁻⁴`. -/
theorem energyToWaterDepth_fao56_factor :
    energyToWaterDepth (1000000 : ℝ) = 1 / 2.45 ∧
      |energyToWaterDepth (1000000 : ℝ) - 0.408| < 0.0002 := by
  rw [energyToWaterDepth_real]
  refine ⟨by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- M: linear (`h(a E + F) = a h(E) + h(F)`, `h(0) = 0`) and strictly increasing in `E`. -/
theorem energyToWaterDepth_strictMono_linear :
    StrictMono (energyToWaterDepth : ℝ → ℝ) ∧ energyToWaterDepth (0 : ℝ) = 0 ∧
      ∀ a x y : ℝ, energyToWaterDepth (a * x + y) = a * energyToWaterDepth x + energyToWaterDepth y := by
  refine ⟨fun a b h => ?_, by rw [energyToWaterDepth_real]; ring, fun a x y => ?_⟩
  · simp only [energyToWaterDepth_real]; linarith
  · simp only [energyToWaterDepth_real]; ring

namespace Pet.U

/-- U: `(J m⁻²) / (J kg⁻¹)` is `kg m⁻²`, and with `ρ_w = 1000 kg m⁻³` that areal mass is a depth
whose value in mm equals the kernel. -/
@[eemt_unit_bridge] theorem energyToWaterDepth_units (E : ℝ) :
    ((Qty.of E jPerM2 / lambdaV).cast : Qty Dim.arealMass).valIn kgPerM2 = energyToWaterDepth E ∧
      ((((Qty.of E jPerM2 / lambdaV).cast : Qty Dim.arealMass) / rhoWater).cast :
          Qty Dim.length).valIn millimeter = energyToWaterDepth E := by
  simp only [Qty.cast, Qty.valIn, Qty.div_si, Qty.of_si, lambdaV, rhoWater, jPerM2, jPerKg,
    kgPerM2, kgPerM3, Unit.div_factor, Unit.mul_factor, joule, kilogram, meter, millimeter,
    energyToWaterDepth_real]
  constructor <;> ring

end Pet.U

end EEMT
