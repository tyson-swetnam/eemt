-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Units.Qty
/-!
# Absolute temperature

`AbsTemp` is a thermodynamic temperature in kelvin. It has no `Add`, `Mul` or `HMul` instance:
two absolute temperatures cannot be added or multiplied, so the legacy air-density term
`T(°C) × 273.125` (SDR-008d) cannot be written. The difference of two absolute temperatures is a
`Qty Dim.temp`, and a temperature difference can be added to an absolute temperature.
-/
namespace EEMT.Units

/-- A thermodynamic temperature, in kelvin. -/
@[ext] structure AbsTemp where
  kelvin : ℝ

namespace AbsTemp

/-- `c` degrees Celsius. -/
noncomputable def ofCelsius (c : ℝ) : AbsTemp := ⟨c + 273.15⟩

/-- The Celsius reading. -/
noncomputable def toCelsius (t : AbsTemp) : ℝ := t.kelvin - 273.15

/-- The kelvin value as a quantity of dimension Θ (for ideal-gas laws). -/
def toQty (t : AbsTemp) : Qty Dim.temp := ⟨t.kelvin⟩

noncomputable instance : HSub AbsTemp AbsTemp (Qty Dim.temp) := ⟨fun a b => ⟨a.kelvin - b.kelvin⟩⟩
noncomputable instance : HAdd AbsTemp (Qty Dim.temp) AbsTemp := ⟨fun a d => ⟨a.kelvin + d.si⟩⟩

@[simp, eemt_helper] theorem toCelsius_ofCelsius (c : ℝ) : (ofCelsius c).toCelsius = c := by
  simp [ofCelsius, toCelsius]

@[simp, eemt_helper] theorem ofCelsius_toCelsius (t : AbsTemp) : ofCelsius t.toCelsius = t := by
  ext
  simp [ofCelsius, toCelsius]

/-- A difference in kelvin equals the difference in degrees Celsius. -/
theorem ofCelsius_sub_ofCelsius (a b : ℝ) : (ofCelsius a - ofCelsius b : Qty Dim.temp).si = a - b := by
  show (a + 273.15) - (b + 273.15) = a - b
  ring

end AbsTemp
end EEMT.Units
