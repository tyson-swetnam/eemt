-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Legacy forms for the biomass and support families

Each definition transcribes code or documentation as it stands today, at the location named in
its docstring, so that a divergence theorem (EEMTVerify.BiomassSupport) and legacy reference
vectors (`equations/refvec/biomass-support_legacy.json`) can pin the difference to the approved
canonical kernel. These are test oracles, not supported forms (owner, 2026-11-15: legacy variants
exist only as test oracles until removed).
-/
namespace EEMT.Legacy
variable {α : Type} [Elem α]

namespace Biomass

/-- notebooks/energetics.ipynb cell 13 line 24 with the defaults of line 1
(`agb_kg = alpha * (height_m * crown_diameter_m) ** beta * bias_correction`, `alpha = 0.109`,
`beta = 1.79`, `bias_correction = 1.02`): the factor that produced the published census. -/
def juckerAgb (H CD : α) : α := 0.109 * Elem.rpow (H * CD) 1.79 * 1.02

/-- docs/algorithms/eemt-calculations.md:430-434 (and the removed Lean module
EEMTVerify/EEMT/ProcessRates.lean:30-31): `P0 = 0.05; k = 0.02; P0 * np.exp(-k * eemt)`. -/
def soilProductionDocs (E : α) : α := 0.05 * Elem.exp (-(0.02 * E))

end Biomass

namespace Support

/-- docs/data-sources/index.md:473 `ndvi = (nir - red) / (nir + red)` on the unsigned 16-bit
integers that `rioxarray.open_rasterio` returns for Landsat Collection 2 Level-2 bands (both
inputs integers in [0, 65535]): `nir - red` and `nir + red` wrap modulo 2¹⁶ before NumPy's true
division. -/
def ndviUint16 (nir red : α) : α :=
  (if nir < red then 65536.0 + nir - red else nir - red) /
    (if nir + red < 65536.0 then nir + red else nir + red - 65536.0)

/-- Left-fold sum (same as `EEMT.Support.listSum`, repeated so this module has no dependency). -/
def sumDaily (xs : List α) : α := xs.foldl (· + ·) 0.0

/-- docs/data-sources/index.md:560-569 `cdo -monmean`: the monthly arithmetic mean of the daily
values, applied to every variable including precipitation. -/
def cdoMonmean (daily : List α) : α :=
  sumDaily daily / daily.foldl (fun c _ => c + 1.0) 0.0

/-- `max(0, x)` as NumPy's `np.maximum(0, x)` (finite inputs). -/
def max0 (x : α) : α := if 0.0 < x then x else 0.0

/-- docs/examples/index.md:406 `temp_celsius = temp_mean.values - 273.15` (Daymet temperatures
are already °C). -/
def examplesTempC (tempMean : α) : α := tempMean - 273.15

/-- docs/examples/index.md:407
`pet = 0.0023 * (temp_celsius + 17.8) * np.sqrt(np.maximum(0, temp_celsius)) * 58.93`. -/
def examplesPet (tempMean : α) : α :=
  0.0023 * (examplesTempC tempMean + 17.8) * Elem.sqrt (max0 (examplesTempC tempMean)) * 58.93

/-- docs/examples/index.md:413-415
`npp = np.where(temp_celsius > 0, 3000 * (1 - np.exp(1.315 - 0.119 * temp_celsius))**(-1), 0)`. -/
def examplesNpp (tempMean : α) : α :=
  if 0.0 < examplesTempC tempMean then
    3000.0 * (1.0 / (1.0 - Elem.exp (1.315 - 0.119 * examplesTempC tempMean)))
  else 0.0

/-- docs/examples/index.md:410, 418-424: effective precipitation, `e_bio`, `e_ppt` and
`eemt = (e_bio + e_ppt) * 365 * 24 * 3600 / 1e6` (MJ m⁻² yr⁻¹) as written. -/
def examplesEemt (tempMean precip : α) : α :=
  let tc := examplesTempC tempMean
  let peff := max0 (precip - examplesPet tempMean)
  let eBio := examplesNpp tempMean / 1000.0 * 22000000.0 / (365.0 * 24.0 * 3600.0)
  let ePpt := peff / 1000.0 * 4180.0 * max0 tc / (365.0 * 24.0 * 3600.0)
  (eBio + ePpt) * 365.0 * 24.0 * 3600.0 / 1000000.0

end Support
end EEMT.Legacy
