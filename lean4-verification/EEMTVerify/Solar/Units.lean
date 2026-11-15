-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Units.SI
/-!
# Angle and angular-rate units for the `solar` family

Angles are dimensionless (`Dim.one`), so the type checker cannot tell degrees from radians; the
unit bridges fix the factor instead (`degree = π/180 rad`). An angular rate (`rad h⁻¹`,
`deg h⁻¹`) has dimension `one - time`, so an angle divided by a rate is a time and a rate times a
time is an angle. Kept in their own namespace so that other families' unit names cannot clash.
-/
namespace EEMT.Units.Solar
open Dim

noncomputable def radian : Unit one := ⟨1, one_pos⟩
noncomputable def degree : Unit one := ⟨Real.pi / 180, by positivity⟩
/-- rad h⁻¹ -/
noncomputable def radPerHour : Unit (one - time) := radian / hour
/-- deg h⁻¹ -/
noncomputable def degPerHour : Unit (one - time) := degree / hour

/-- The Earth's rotation rate as solar time runs: 15° per hour, i.e. `π/12` rad per hour. -/
noncomputable def earthRotation : Qty (one - time) := Qty.of 15 degPerHour

/-- An angle turned into the solar time it takes at 15° per hour. -/
noncomputable def angleToHours (ω : Qty one) : Qty time := Qty.cast (ω / earthRotation)

/-- A solar-time interval turned into the angle the Earth turns through. -/
noncomputable def hoursToAngle (t : Qty time) : Qty one := Qty.cast (earthRotation * t)

@[eemt_helper] theorem earthRotation_si : earthRotation.si = Real.pi / 12 / 3600 := by
  simp only [earthRotation, Qty.of_si, degPerHour, degree, hour, Unit.div_factor]
  ring

end EEMT.Units.Solar
