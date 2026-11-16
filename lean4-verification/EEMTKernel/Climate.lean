-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Climate kernels (family `climate`)

Canonical forms of the registry rows of family `climate` (`equations/registry.toml`), as fixed by
the approved science decisions (`equations/decisions.toml`). Every kernel is generic over `Elem`,
uses decimal literals only and is composed from small sub-kernels.

Units follow the registry rows: temperatures in °C, elevations in m, vapour pressures and air
pressure in kPa (SDR-008e A: one kernel in kPa), lapse rates in °C m⁻¹, energies in MJ kg⁻¹.

The legacy (as-implemented) forms are in `EEMTKernel.ClimateLegacy`.
-/
namespace EEMT.Climate
variable {α : Type} [Elem α]

/-! ## Temperature -/

/-- Default lapse rate 0.00649 °C m⁻¹ (SDR-010 C: supplied per run, this is the default). -/
def lapseRateDefault : α := 0.00649

/-- `climate.lapse_adjust` (SDR-010 C): `T_loc = T_ref - Γ (z - z_ref)`, `Γ` in °C m⁻¹ supplied
per run (default `lapseRateDefault`). -/
def lapseAdjust (G tRef zRef z : α) : α := tRef - G * (z - zRef)

/-- `climate.mean_temperature`: `(T_min + T_max) / 2` (FAO-56 Eq. 9 text; VZJ p. 7). -/
def meanTemp (tmin tmax : α) : α := (tmin + tmax) / 2.0

/-- `climate.solar_index` (SDR-009 A): `S_i = S_topo / S_flat` (both period sums of
beam + diffuse; terrain run with shadows, flat run with `-p`). -/
def solarIndex (sTopo sFlat : α) : α := sTopo / sFlat

/-- `S - 1/S`, the solar factor of VZJ Eq. 6. -/
def invDiff (S : α) : α := S - 1.0 / S

/-- `1 - LAI/LAI_max`, the canopy factor of VZJ Eq. 6. -/
def laiFactor (lai laiMax : α) : α := 1.0 - lai / laiMax

/-- `climate.solar_temperature_term` (SDR-009 A, `C = 1` °C in the source):
`ΔT_S = C (S - 1/S)(1 - LAI/LAI_max)`. -/
def solarTerm (C S lai laiMax : α) : α := C * invDiff S * laiFactor lai laiMax

/-- `climate.topo_temperature` (VZJ Eq. 6, composite): lapse term plus solar term. `G` is the
lapse rate per metre (`T_lapse / 1000`). -/
def topoTemp (G C tB zB z S lai laiMax : α) : α :=
  lapseAdjust G tB zB z + solarTerm C S lai laiMax

/-- Sum of a list, left fold from `0.0`. -/
def sumList (xs : List α) : α := xs.foldl (· + ·) 0.0

/-- Number of elements of a list, as `α`. -/
def countList (xs : List α) : α := xs.foldl (fun n _ => n + 1.0) 0.0

/-- Block mean `(1/|B|) Σ_{j ∈ B} z_j` of a non-empty list. For `climate.reference_elevation` this is
SDR-046 option B (block mean of the fine DEM over a Daymet cell), the fallback the owner did NOT
approve; it is kept only for analysis properties. The approved option A takes `z̄_k` as an input. -/
def blockMean (zs : List α) : α := sumList zs / countList zs

/-- `Σ_k w_k x_k` (pairs beyond the shorter list are dropped). -/
def weightedSum (ws xs : List α) : α := sumList (List.zipWith (· * ·) ws xs)

/-- `climate.reference_elevation` (SDR-046 A): `z_ref(x) = Σ_k w_k(x) z̄_k`, where `z̄_k` is the
elevation Daymet assigns to 1-km cell `k` (an input, not computed from the fine DEM) and the
weights `w_k(x)` are supplied by the driver: the same method and weights as the temperatures. -/
def refElevation (ws zBars : List α) : α := weightedSum ws zBars

/-- Day branch of the documented diurnal sinusoid (6 ≤ h ≤ 15). -/
def diurnalDay (h tmin tmax : α) : α :=
  tmin + (tmax - tmin) * Elem.sin (Elem.pi * (h - 6.0) / 18.0)

/-- `T_ss = T_min + 0.39 (T_max - T_min)`. -/
def sunsetTemp (tmin tmax : α) : α := tmin + 0.39 * (tmax - tmin)

/-- Night branch, `τ` hours after 15:00. -/
def diurnalNight (tau tmin tmax : α) : α :=
  sunsetTemp tmin tmax - (sunsetTemp tmin tmax - tmin) * Elem.sin (Elem.pi * tau / 30.0)

/-- `climate.diurnal_temperature`: the documented sinusoid (docs only, unsourced; SDR-024). -/
def diurnalTemp (h tmin tmax : α) : α :=
  if h < 6.0 then diurnalNight (h + 9.0) tmin tmax
  else if h ≤ 15.0 then diurnalDay h tmin tmax
  else diurnalNight (h - 15.0) tmin tmax

/-! ## Vapour pressure (kPa; SDR-008e A, SDR-047 A: 17.27) -/

/-- Tetens exponent `17.27 T / (T + 237.3)`. -/
def tetensExponent (T : α) : α := 17.27 * T / (T + 237.3)

/-- `climate.svp_tetens` (SDR-047 A, SDR-044 A: unguarded): FAO-56 Eq. 11,
`e°(T) = 0.6108 exp(17.27 T / (T + 237.3))` kPa. -/
def svp (T : α) : α := 0.6108 * Elem.exp (tetensExponent T)

/-- `climate.svp_mean` (SDR-044 A): `e_s = (e°(T_max) + e°(T_min)) / 2` kPa. -/
def svpMean (tmin tmax : α) : α := (svp tmax + svp tmin) / 2.0

/-- `climate.vapour_pressure_actual_tmin` (SDR-008c A): `e_a = e°(T_min)` kPa. -/
def vapourPressureFromTmin (tmin : α) : α := svp tmin

/-- `climate.vapour_pressure_actual_daymet` (SDR-008i A): `e_a = vp / 1000`, Pa to kPa. -/
def paToKPa (vp : α) : α := vp / 1000.0

/-- `climate.vpd`: `VPD = e_s - e_a`. -/
def vpd (es ea : α) : α := es - ea

/-- `climate.vapour_pressure_actual_rh`: `e_a = (RH / 100) e_s`. -/
def eaFromRh (rh es : α) : α := rh / 100.0 * es

/-- `climate.relative_humidity`: `RH = 100 e_a / e°(T)` (percent). -/
def relHum (ea T : α) : α := 100.0 * ea / svp T

/-- `climate.specific_humidity`: `q = 0.622 e_a / (p - 0.378 e_a)` (any one pressure unit). -/
def specHum (ea p : α) : α := 0.622 * ea / (p - 0.378 * ea)

/-- Inverse of `e0 · exp(17.27 T / (T + 237.3))`: `237.3 u / (17.27 - u)`, `u = ln(e_a/e0)`. -/
def dewPointWith (e0 ea : α) : α :=
  237.3 * Elem.log (ea / e0) / (17.27 - Elem.log (ea / e0))

/-- `climate.dew_point`: the exact inverse of `svp` (`e0 = 0.6108` kPa). -/
def dewPoint (ea : α) : α := dewPointWith 0.6108 ea

/-- `climate.svp_clausius_clapeyron` (Rasmussen 2012 HESS Eq. 5): `T` in K, result in Pa,
`e_o = 611.73`, `T_o = 273.16`, `L_V = 2.501e6`, `R_V = 461.50`. -/
def svpCC (T : α) : α := 611.73 * Elem.exp (2501000.0 / 461.50 * (1.0 / 273.16 - 1.0 / T))

/-- `climate.svp_slope` (FAO-56 Eq. 13; documented, not the approved pipeline form):
`Δ = 4098 e°(T) / (T + 237.3)²` kPa °C⁻¹. -/
def svpSlope (T : α) : α := 4098.0 * svp T / ((T + 237.3) * (T + 237.3))

/-- `climate.svp_slope_exp_fit` (SDR-045 S, the published form, supplement p.3):
`Δ = 0.04145 exp(0.06088 T)` kPa °C⁻¹. -/
def svpSlopeFit (T : α) : α := 0.04145 * Elem.exp (0.06088 * T)

/-! ## Atmosphere -/

/-- `climate.pressure_fao56` (SDR-008g A): `P = 101.3 ((293 - 0.0065 z)/293)^5.26` kPa. -/
def pressureFao (z : α) : α := 101.3 * Elem.rpow ((293.0 - 0.0065 * z) / 293.0) 5.26

/-- `climate.pressure_isothermal` (analysis only, SDR-043 A): `p = p0 exp(-g M z / (R T0))`. -/
def pressureIso (p0 g M R T0 z : α) : α := p0 * Elem.exp (-(g * M * z) / (R * T0))

/-- `climate.latent_heat_vaporisation`: `λ = 2.45` MJ kg⁻¹ (supplement p.3; FAO-56). -/
def latentHeat : α := 2.45

/-- The linear alternative `λ(T) = 2.501 - 0.002361 T` MJ kg⁻¹ (FAO-56 Annex 3 Eq. 3-1). -/
def latentHeatLinear (T : α) : α := 2.501 - 0.002361 * T

/-- `climate.psychrometric_constant` (SDR-008a S): `γ = c_p P / (ε λ)`, `c_p = 1.013e-3`
MJ kg⁻¹ °C⁻¹, `ε = 0.622`, `λ = 2.45` MJ kg⁻¹; `P` in kPa gives kPa °C⁻¹. -/
def psychro (P : α) : α := 0.001013 * P / (0.622 * latentHeat)

/-- Virtual temperature `T_Kv = 1.01 (T + 273)` K (FAO-56 Box 6 / Annex 3 Eq. 3-7). -/
def virtualTemp (T : α) : α := 1.01 * (T + 273.0)

/-- `climate.air_density` (SDR-008d A): `ρ_a = 3.486 P / (1.01 (T + 273))` kg m⁻³, `P` in kPa. -/
def airDensity (P T : α) : α := 3.486 * P / virtualTemp T

end EEMT.Climate
