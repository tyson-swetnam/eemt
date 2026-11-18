-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Legacy and documented PET forms (family `pet`)

Transcriptions of the code and documentation as they exist on `master`, kept only as test
oracles and as the left-hand sides of divergence theorems (`EEMTVerify.Pet.Legacy`). The owner
does not trust the legacy code (decision sheet, 2026-11-15): none of these is a canonical form.

Each definition names its source line on `master` (1bc6e9d). Literals are transcribed as written; `>` comparisons of
r.mapcalc `if(x > 0, …)` and NumPy `np.where(x > 0, …)` are kept as `0.0 < x`.
-/
namespace EEMT.Legacy
variable {α : Type} [Elem α]

namespace Reemt

/-- `eemt/eemt/reemt.sh:150-152`: saturation vapour pressure with per-term freezing guards,
`es_t = if(t > 0, 0.6108*exp((17.27*t)/(t+237.3)), 0)`, then
`e_s = if(tmean_loc > 0, (es_tmax_loc+es_tmin_loc)/2, 0)` (SDR-044 option C, rejected). -/
def esGuarded (tmin tmax : α) : α :=
  let f := fun t : α => if 0.0 < t then 0.6108 * Elem.exp ((17.27 * t) / (t + 237.3)) else 0.0
  if 0.0 < (tmax + tmin) / 2.0 then (f tmax + f tmin) / 2.0 else 0.0

/-- `eemt/eemt/reemt.sh:153`: `PET_Trad = if(e_s > 0, (29.8*hours_sun*e_s)/(tmean_loc+273.2), 0)`. -/
def petTrad (hoursSun es tmean : α) : α :=
  if 0.0 < es then (29.8 * hoursSun * es) / (tmean + 273.2) else 0.0

/-- `eemt/eemt/reemt.sh:149-153` as a chain: `tmean_loc = (tmax_loc+tmin_loc)/2`, `e_s` from
`esGuarded`, then `petTrad` with `hours_sun`. -/
def petTradChain (hoursSun tmin tmax : α) : α :=
  petTrad hoursSun (esGuarded tmin tmax) ((tmax + tmin) / 2.0)

/-- `eemt/eemt/reemt.sh:197`: the monthly PET used in `E_ppt_trad` is `PET_Trad*10` (comment:
"PET_Trad in cm/month converted to mm"). -/
def petPeriod (x : α) : α := x * 10.0

/-- `eemt/eemt/reemt.sh:169`: `ra = (4.72*(log(2/0.00137))*2)/(1+0.536*5)`, the logarithm doubled
instead of squared (SDR-008b option B, rejected), with the heights and wind as arguments. -/
def ra (zm z0 U : α) : α := (4.72 * Elem.log (zm / z0) * 2.0) / (1.0 + 0.536 * U)

/-- `eemt/eemt/reemt.sh:165`: `g_psy = 1013*(101.3*(…)^5.26)` as a function of the pressure
term `P` (kPa): the divisor `ε λ` of FAO-56 Eq. 8 is missing (SDR-008a). -/
def gPsy (P : α) : α := 1013.0 * P

/-- `eemt/eemt/reemt.sh:180`: `total_sun_joules = total_sun*3600`, used directly as `R_n`
(no albedo, no longwave, no clamp; SDR-008h option A, rejected). -/
def rnJoules (totalSunWh : α) : α := totalSunWh * 3600.0

/-- `eemt/eemt/reemt.sh:181` without its `tmean_topo > 0` guard:
`(m_vp*total_sun_joules + p_a*1013*((vp_s_topo - vp_loc)/ra)) / (2450000*(m_vp + g_psy))`.
The vapour pressures are in hPa (SDR-008e) and there is no time factor (SDR-008f). -/
def petTopoLine (mVp gPsy rJ pA vpdHpa ra : α) : α :=
  (mVp * rJ + pA * 1013.0 * (vpdHpa / ra)) / (2450000.0 * (mVp + gPsy))

/-- `eemt/eemt/reemt.sh:181`: `PET_topo = if(tmean_topo > 0, <petTopoLine>, 0)`. -/
def petTopo (tmeanTopo mVp gPsy rJ pA vpdHpa ra : α) : α :=
  if 0.0 < tmeanTopo then petTopoLine mVp gPsy rJ pA vpdHpa ra else 0.0

end Reemt

namespace Smoke

/-- `scripts/eemt_smoke_test.py:588-589` (also `:765-766`):
`PET_Trad = np.where(e_s > 0, (29.8 * hours_sun * e_s) / (tmean_loc + 273.2), 0)`. -/
def petTrad (hoursSun es tmean : α) : α :=
  if 0.0 < es then (29.8 * hoursSun * es) / (tmean + 273.2) else 0.0

/-- `scripts/eemt_smoke_test.py:641-642` with `hours_sun` the monthly SUM of daily insolation
hours (`:1131-1132`, `hours_sun_<month>_sum.tif`): `PET_Trad * 10.0`. -/
def petTradMonthly (hoursSunSum es tmean : α) : α := petTrad hoursSunSum es tmean * 10.0

/-- `scripts/eemt_smoke_test.py:601` (also `:699`):
`ra = (4.72 * (np.log(2.0 / 0.00137)) ** 2) / (1.0 + 0.536 * 5.0)`; NumPy's `x ** 2` is `x * x`. -/
def ra : α :=
  (4.72 * (Elem.log (2.0 / 0.00137) * Elem.log (2.0 / 0.00137))) / (1.0 + 0.536 * 5.0)

/-- `scripts/eemt_smoke_test.py:599` (also `:698`): `g_psy = 1013.0 * (101.3 * ((293.0 - LAPSE_RATE * dem) /
293.0) ** 5.26)`, `LAPSE_RATE = 0.00649` (`:52`), `dem` in m. -/
def gPsy (z : α) : α := 1013.0 * (101.3 * Elem.rpow ((293.0 - 0.00649 * z) / 293.0) 5.26)

/-- `scripts/eemt_smoke_test.py:600` (also `:775`): `m_vp = 0.04145 * np.exp(0.06088 * tmean_topo)`. -/
def mVp (T : α) : α := 0.04145 * Elem.exp (0.06088 * T)

/-- The radiation part of `scripts/eemt_smoke_test.py:618-620`:
`m_vp * total_sun_joules / (2450000.0 * (m_vp + g_psy))`. -/
def petTopoRad (z T rJ : α) : α := mVp T * rJ / (2450000.0 * (mVp T + gPsy z))

end Smoke

namespace Seaz

/-- `scripts/seaz_eemt_streaming.py:360-361`, same expression as reemt.sh:153. -/
def petTrad (hoursSun es tmean : α) : α :=
  if 0.0 < es then (29.8 * hoursSun * es) / (tmean + 273.2) else 0.0

/-- `scripts/seaz_eemt_streaming.py:290`, same expression as the smoke test. -/
def ra : α :=
  (4.72 * (Elem.log (2.0 / 0.00137) * Elem.log (2.0 / 0.00137))) / (1.0 + 0.536 * 5.0)

end Seaz

namespace Pinaleno

/-- `pinaleno/scripts/eemt_pinaleno_year.py:203-204`, same expression as reemt.sh:153. -/
def petTrad (hoursSun es tmean : α) : α :=
  if 0.0 < es then (29.8 * hoursSun * es) / (tmean + 273.2) else 0.0

/-- `pinaleno/scripts/eemt_pinaleno_year.py:111`, same expression as the smoke test. -/
def ra : α :=
  (4.72 * (Elem.log (2.0 / 0.00137) * Elem.log (2.0 / 0.00137))) / (1.0 + 0.536 * 5.0)

/-- `pinaleno/scripts/eemt_pinaleno_year.py:215`: the PET fed to the Budyko ratio is
`np.where(tmean_topo > 0, 1.0, 0)`, a constant 1 independent of radiation, wind and humidity
(SDR-049 option B, rejected). -/
def petTopo (tmeanTopo : α) : α := if 0.0 < tmeanTopo then 1.0 else 0.0

end Pinaleno

namespace Docs

/-- `docs/workflows/index.md:599-605`, unclipped and without the conductance floor:
`1 / (g_max (1 - exp(-0.5 LAI)))`, `g_max = 0.008` m s⁻¹. -/
def surfaceResistanceLaiUnclipped (lai : α) : α := 1.0 / (0.008 * (1.0 - Elem.exp (-0.5 * lai)))

/-- `pet.surface_resistance_lai`, `docs/workflows/index.md:599-605` as written:
`g = g_max (1 - exp(-0.5 LAI))`, `r = 1 / max(g, 1e-6)`, `clip(r, 38, 1000)` s m⁻¹. No source. -/
def surfaceResistanceLai (lai : α) : α :=
  let g := 0.008 * (1.0 - Elem.exp (-0.5 * lai))
  let r := 1.0 / (if g < 1.0e-6 then 1.0e-6 else g)
  if r < 38.0 then 38.0 else if 1000.0 < r then 1000.0 else r

/-- `pet.canopy_height_from_lai`, `docs/workflows/index.md:621` (`c = 2.0`) and
`docs/workflows/index.md:561`, `docs/algorithms/eemt-calculations.md:348` (`c = 2.5`):
`h = c LAI` m. No source. -/
def canopyHeightFromLai (c lai : α) : α := c * lai

/-- `docs/workflows/index.md:622`, without its clip and wind floor:
`208 / u * log(2.0 / (0.1 * canopy_height))` s m⁻¹. -/
def raDocs (h u : α) : α := 208.0 / u * Elem.log (2.0 / (0.1 * h))

/-- `docs/examples/index.md:406-407` "PET (simplified Hamon)": `temp_celsius = temp_mean - 273.15`
applied to Daymet temperatures already in °C, then
`0.0023 * (temp_celsius + 17.8) * np.sqrt(np.maximum(0, temp_celsius)) * 58.93`. -/
def petSimplifiedHamon (tempMean : α) : α :=
  let tc := tempMean - 273.15
  0.0023 * (tc + 17.8) * Elem.sqrt (if tc < 0.0 then 0.0 else tc) * 58.93

end Docs
end EEMT.Legacy
