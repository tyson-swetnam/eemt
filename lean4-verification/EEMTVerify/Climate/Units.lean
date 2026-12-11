-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Units.SI
import EEMTVerify.Units.Temperature
/-!
# Dimensions and units used by the climate family

Closed (literal) dimensions only, as the units layer requires. The layer has no amount-of-substance
axis: a molar mass (kg mol⁻¹) is written with dimension `M` and a molar gas constant
(J mol⁻¹ K⁻¹) with dimension `M L² T⁻² Θ⁻¹`; the mol cancels in every formula of this family
where both appear (`g M z / (R T₀)`).
-/
namespace EEMT.Units
open Dim

namespace Dim
/-- K m⁻¹ (a lapse rate) -/
abbrev lapseRate : Dim := ⟨-1, 0, 0, 1⟩
/-- Pa K⁻¹ (slope of the saturation curve, psychrometric constant) -/
abbrev pressurePerTemp : Dim := ⟨-1, 1, -2, -1⟩
/-- J kg⁻¹ K⁻¹ (specific heat, specific gas constant) -/
abbrev specificHeat : Dim := ⟨2, 0, -2, -1⟩
/-- m s⁻² -/
abbrev acceleration : Dim := ⟨1, 0, -2, 0⟩
end Dim

noncomputable def kelvinPerMeter : Unit lapseRate := kelvin / meter
noncomputable def kilometer : Unit length := ⟨1000, by norm_num⟩
noncomputable def kelvinPerKm : Unit lapseRate := kelvin / kilometer
noncomputable def kPaPerK : Unit pressurePerTemp := kilopascal / kelvin
noncomputable def paPerK : Unit pressurePerTemp := pascal / kelvin
noncomputable def jPerKgK : Unit specificHeat := joule / kilogram / kelvin
noncomputable def mjPerKgK : Unit specificHeat := megajoule / kilogram / kelvin
noncomputable def mjPerKg : Unit specificEnergy := megajoule / kilogram
noncomputable def meterPerS2 : Unit acceleration := meter / (second * second)
/-- The dimensionless unit 1. -/
noncomputable def unitOne : Unit Dim.one := ⟨1, one_pos⟩

end EEMT.Units
