-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Biomass and support kernels (families `biomass` and `support`)

Registry rows: `equations/registry.toml`, families `biomass` and `support`, tier 2 (the two
families have no tier-1 row). Each kernel names its row and the approved decision that fixes its
form. Kernels live in `EEMT.Biomass` and `EEMT.Support` so that list helpers cannot collide with
other families.

No kernel exists for these rows (registry property status `not-applicable`):
- unsourced documentation formulas of SDR-024 (approved A: remove, or keep only as illustrative):
  `biomass.eemt_logistic_biomass`, `biomass.chem_denudation_linear`,
  `biomass.physical_erosion_piecewise`, `biomass.soil_depth_exponential`;
- `biomass.dbh_from_height` (SDR-058 A: no formula exists anywhere);
- documentation examples with no formula to formalise: `support.monte_carlo_uncertainty`,
  `support.percent_change_scenarios`, `support.urban_lookup_tables`, `support.modis_lai_scaling`,
  `support.gridmet_bbox_subset`;
- `support.examples_pseudo_hargreaves_pet` (SDR-065 A: the example must call the canonical PET and
  NPP kernels; only its legacy form exists, in `EEMTKernel.BiomassSupportLegacy`);
- `biomass.treetop_local_maxima` (an image filter; its plateau theorem is in
  `EEMTVerify.BiomassSupport.TreeTops`).

Float/ℝ differences (kept out of the reference vectors): `x / 0` is `0` over ℝ and ±∞ or NaN in
Float; `Real.log` of a non-positive number is `log |x|` (or `0`), NaN or -∞ in Float; `Real.rpow`
of a negative base is defined by `exp (log x · y) cos (y π)`, NaN in Float; `Real.sqrt` of a
negative number is `0`, NaN in Float.

Legacy forms (the code or documentation as it is today) are in `EEMTKernel.BiomassSupportLegacy`.
-/
namespace EEMT
variable {α : Type} [Elem α]

namespace Support

/-- Left-fold sum `((0 + x₁) + x₂) + …` (the order of a Python loop, not NumPy's pairwise sum). -/
def listSum (xs : List α) : α := xs.foldl (· + ·) 0.0

/-- Number of elements, counted in the carrier. -/
def listCount (xs : List α) : α := xs.foldl (fun c _ => c + 1.0) 0.0

/-- Arithmetic mean `listSum xs / listCount xs` (`0 / 0` for the empty list). -/
def listMean (xs : List α) : α := listSum xs / listCount xs

/-- `support.exergy_balance_eq7` (Rasmussen et al. 2011 Eq. 7, p. 21; SDR-061 A):
`Δχ_STORED = χ_FLOW − χ_DESTROYED`, all W m⁻². -/
def exergyStoredRate (flow destroyed : α) : α := flow - destroyed

/-- `support.cz_exergy_balance` (Rasmussen et al. 2011 p. 21; SDR-061 A):
`ΔΦ_CZ = Λ − T σ` W m⁻², Eq. 7 with `χ_FLOW = Λ` and `χ_DESTROYED = T σ`. -/
def czExergyBalance (lam T sigma : α) : α := exergyStoredRate lam (T * sigma)

/-- `support.first_law` (SDR-061 A: rate form): `dU/dt = Q̇ − Ẇ`, W. -/
def firstLawRate (qDot wDot : α) : α := qDot - wDot

/-- `support.second_law` (SDR-061 A: rate form, `σ ≥ 0`): `dS/dt = Q̇/T + σ`, W K⁻¹. -/
def entropyRate (qDot T sigma : α) : α := qDot / T + sigma

/-- `support.exergy_definition` (SDR-061 A: the standard non-flow exergy):
`X = (U − U₀) + p₀ (V − V₀) − T₀ (S − S₀)`, J. -/
def exergy (U V S U0 V0 S0 p0 T0 : α) : α := (U - U0) + p0 * (V - V0) - T0 * (S - S0)

/-- `support.npp_definition` (Rasmussen et al. 2011 Eq. 4, p. 19): `NPP = GPP − PR`,
kg m⁻² s⁻¹. -/
def nppDefinition (gpp pr : α) : α := gpp - pr

/-- `support.ndvi` (SDR-065 A: on surface reflectance, after scale and offset):
`(ρ_NIR − ρ_red) / (ρ_NIR + ρ_red)`. -/
def ndvi (nir red : α) : α := (nir - red) / (nir + red)

/-- `support.sensitivity_index` (docs/algorithms/eemt-calculations.md:547-551):
`S_p = ((E_high − E_low)/E_base) / ((p_high − p_low)/p_base)`. -/
def sensitivityIndex (eHigh eLow eBase pHigh pLow pBase : α) : α :=
  ((eHigh - eLow) / eBase) / ((pHigh - pLow) / pBase)

/-- `support.outlier_3sigma`: `1` when `|x − mean| > 3 σ`, else `0`. -/
def outlierFlag (x mean sd : α) : α := if 3.0 * sd < Elem.abs (x - mean) then 1.0 else 0.0

/-- `support.aspect_sector_masks`, north sector: `a ≥ 315 ∨ a ≤ 45` (1 = in the sector). -/
def northSector (a : α) : α := if 315.0 ≤ a then 1.0 else if a ≤ 45.0 then 1.0 else 0.0

/-- `support.aspect_sector_masks`, south sector: `135 ≤ a ≤ 225` (1 = in the sector). -/
def southSector (a : α) : α := if 135.0 ≤ a then (if a ≤ 225.0 then 1.0 else 0.0) else 0.0

/-- Differences `c_i − o_i` of paired observed `o` and calculated `c` values. -/
def errDiffs (o c : List α) : List α := List.zipWith (fun oi ci => ci - oi) o c

/-- `support.validation_metrics`: `bias = mean(c − o)`. -/
def errBias (o c : List α) : α := listMean (errDiffs o c)

/-- `support.validation_metrics`: `MAE = mean |o − c|`. -/
def errMae (o c : List α) : α := listMean ((errDiffs o c).map Elem.abs)

/-- `support.validation_metrics`: mean squared error. -/
def errMse (o c : List α) : α := listMean ((errDiffs o c).map fun d => d * d)

/-- `support.validation_metrics`: `RMSE = √(mean (o − c)²)`. -/
def errRmse (o c : List α) : α := Elem.sqrt (errMse o c)

/-- `support.validation_metrics`: `rRMSE = RMSE / mean(o)`. -/
def errRelRmse (o c : List α) : α := errRmse o c / listMean o

/-- `support.validation_metrics`: `rbias = bias / mean(o)`. -/
def errRelBias (o c : List α) : α := errBias o c / listMean o

/-- `support.daymet_monthly_cdo_monmean` (SDR-041 A, SDR-065 A, owner 2026-11-15): the monthly
precipitation total is the sum of the daily values, mm per month. -/
def monthlyTotal (daily : List α) : α := listSum daily

end Support

namespace Biomass

/-- `biomass.backtransform_correction` (Jucker et al. 2017 before Eq. 4 and Eq. 7, citing
Baskerville 1972; SDR-057 A): `CF = exp(σ²/2)`. -/
def backtransformCF (sigma : α) : α := Elem.exp (sigma * sigma / 2.0)

/-- `biomass.jucker_loglinear` (Jucker et al. 2017 Eq. 5): the fitted log-log model read back on
the original scale without the bias correction, `exp(α + β ln x)`, `x = H·CD`. -/
def logAllometry (a b x : α) : α := Elem.exp (a + b * Elem.log x)

/-- `biomass.jucker_agb` (Jucker et al. 2017 Eq. 7, gymnosperms; SDR-057 A):
`AGB = 0.109 (H·CD)^1.79 · exp(0.204²/2)` kg, `H` and `CD` in m. -/
def juckerAgb (H CD : α) : α := 0.109 * Elem.rpow (H * CD) 1.79 * backtransformCF 0.204

/-- `biomass.crown_diameter_from_height` (notebooks/energetics.ipynb cell 11 line 46; unsourced;
SDR-058 A keeps it and documents it as a model): `CD = 1.2 H^0.6` m. -/
def crownDiameterFromHeight (H : α) : α := 1.2 * Elem.rpow H 0.6

/-- `biomass.tree_energy`: `E_i = AGB_i · ΔH_R` (kg × MJ kg⁻¹ = MJ). -/
def treeEnergy (agb hhv : α) : α := agb * hhv

/-- `biomass.energy_density` (SDR-060 A): `e = E_total / A`. -/
def energyDensity (E A : α) : α := E / A

/-- `biomass.eemt_power_law` (Rasmussen et al. 2015 VZJ p. 13, Fig. 7; SDR-024 A, part
bio_powerlaw): `B = 0.032 EEMT_TOPO^3.22`, EEMT in MJ m⁻² yr⁻¹, B in Mg ha⁻¹ (99.5 % quantile,
Sabino Creek, fitted for EEMT ≈ 4-41). -/
def biomassPowerLaw (E : α) : α := 0.032 * Elem.rpow E 3.22

/-- `biomass.soil_production_eemt` (Pelletier & Rasmussen 2009 as restated in Rasmussen et al.
2011 p. 25; SDR-024 A, part bio_process): `P₀ = a exp(b · EEMT)`. -/
def soilProductionMax (a b E : α) : α := a * Elem.exp (b * E)

/-- `biomass.regolith_depth_steady_state` (Rasmussen et al. 2011 p. 25):
`H_S = H₀ ln(P₀ / U)`. -/
def regolithDepthSteady (H0 P0 U : α) : α := H0 * Elem.log (P0 / U)

/-- `biomass.pixel_centre_georef`: centre of zero-based pixel `idx` along one axis of a north-up
GDAL geotransform, `origin + (idx + ½) · size`. -/
def pixelCentre (origin size idx : α) : α := origin + (idx + 0.5) * size

/-- `biomass.density_rasterisation` (SDR-060 A): energy density of one grid cell in MJ ha⁻¹ from
the cell's summed tree energy (MJ) and its area (m²). -/
def cellEnergyDensityHa (sumE cellArea : α) : α := sumE / (cellArea / 10000.0)

end Biomass
end EEMT
