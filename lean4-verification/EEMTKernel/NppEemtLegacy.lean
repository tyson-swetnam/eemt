-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.NppEemt
/-!
# Legacy and documented forms of the `npp_eemt` family

`EEMT.Legacy.*` are transcriptions of the code as it exists today, kept only as test oracles and
as the left-hand sides of divergence theorems (owner, 2026-11-15: no legacy reproduction mode is
required). `EEMT.Doc.*` are formulas as printed in the documentation, or the non-approved option
of an approved decision. Line numbers are those of `master` (as in the registry `legacy`
fields); the area branches add a four-line SPDX header, so the same lines are four further down
there. r.mapcalc's `if(a > 0 && b > 0, x, 0)` is written as two nested `if`s.
-/
namespace EEMT
variable {α : Type} [Elem α]
open NppEemt

namespace Legacy

/-- `eemt/eemt/reemt.sh:199`:
`NPP_trad = if(tmean_loc > 0, 3000.0/(1+exp(1.315-0.119*(tmax_loc+tmin_loc)/2)), 0)`. -/
def nppTradReemt (tmean tmax tmin : α) : α :=
  if 0.0 < tmean then 3000.0 / (1.0 + Elem.exp (1.315 - 0.119 * (tmax + tmin) / 2.0)) else 0.0

/-- `eemt/eemt/reemt.sh:200,211`: `NPP*(22*10^6)` (g m⁻² times J kg⁻¹, no `/1000`). -/
def eBioReemt (npp : α) : α :=
  npp * 22000000.0

/-- `eemt/eemt/reemt.sh:209`, `scripts/seaz_eemt_streaming.py:294` and the other Python copies:
`NPP_topo = 0.39*dem_10m+346*N-187` (no floor). -/
def nppTopoReemt (z n : α) : α :=
  0.39 * z + 346.0 * n - 187.0

/-- `eemt/eemt/reemt.sh:197` temperature factor: `if(tmean_loc > 0, ... * tmean_loc, 0)`. -/
def deltaTReemt (T : α) : α :=
  if 0.0 < T then T else 0.0

/-- `eemt/eemt/reemt.sh:197,215`, `scripts/eemt_smoke_test.py:55` (`C_WATER = 4185.5`):
`F * 4185.5 * dT`. -/
def ePptReemt (f dT : α) : α :=
  f * 4185.5 * dT

/-- `eemt/eemt/reemt.sh:197`: `E_ppt_trad = if(prcp > 0 && tmean_loc > 0,
(prcp - (PET_Trad*10))*4185.5*tmean_loc, 0)` (no clamp on the difference; `PET_Trad` in cm). -/
def ePptTradReemt (prcp petTrad tmean : α) : α :=
  if 0.0 < prcp then
    (if 0.0 < tmean then (prcp - petTrad * 10.0) * 4185.5 * tmean else 0.0)
  else 0.0

/-- `scripts/seaz_eemt_streaming.py:397-398`, `scripts/eemt_smoke_test.py:641-642`,
`pinaleno/scripts/eemt_pinaleno_year.py:222-223`: as `ePptTradReemt` with
`np.maximum(0, prcp - PET_Trad * 10.0)`. -/
def ePptTradPython (prcp petTrad tmean : α) : α :=
  if 0.0 < prcp then
    (if 0.0 < tmean then fmax 0.0 (prcp - petTrad * 10.0) * 4185.5 * tmean else 0.0)
  else 0.0

/-- `eemt/eemt/reemt.sh:197-202`: `EEMT_Trad = (E_ppt_trad + E_bio_trad)/1000000` with
`E_bio_trad = if(tmean_loc > 0, NPP_trad*(22*10^6), 0)` (one month; annual NPP, no share). -/
def eemtTradReemt (prcp petTrad tmean tmax tmin : α) : α :=
  (ePptTradReemt prcp petTrad tmean +
    (if 0.0 < tmean then eBioReemt (nppTradReemt tmean tmax tmin) else 0.0)) / 1000000.0

/-- `eemt/eemt/reemt.sh:209-217`: `EEMT_Topo = (E_ppt_topo + E_bio_topo)/1000000` with
`E_ppt_topo = if(prcp > 0 && tmean_topo > 0, F*4185.5*tmean_topo, 0)` and
`E_bio_topo = NPP_topo*(22*10^6)` (no floor, no `/1000`; one month). -/
def eemtTopoReemt (prcp f tmeanTopo z n : α) : α :=
  ((if 0.0 < prcp then (if 0.0 < tmeanTopo then ePptReemt f tmeanTopo else 0.0) else 0.0) +
    eBioReemt (nppTopoReemt z n)) / 1000000.0

/-- `scripts/seaz_eemt_streaming.py:399-401` (daily records, `d = 1`): no `PPT > PET` mask,
guard `T > 0`, share `d / 365`, over records `(T, PPT, PET, d)` (PPT and PET unused). -/
def nppTradNoMask (ms : List (α × α × α × α)) : α :=
  sumL (ms.map fun m => if 0.0 < m.1 then nppTemp m.1 * (m.2.2.2 / 365.0) else 0.0)

/-- `pinaleno/scripts/eemt_pinaleno_year.py:226-229`: day-wise hybrid
`Σ_d where(T_d > 0, min(NPP_T(T_d), NPP_P(P_annual)), 0) / 365` (g m⁻² for the days given). -/
def nppMiamiHybridPinaleno (days : List α) (P : α) : α :=
  sumL (days.map fun T => if 0.0 < T then fmin (nppTemp T) (nppPrecip P) / 365.0 else 0.0)

end Legacy

namespace Doc

/-- `docs/workflows/index.md:110` and the VZJ p. 8 misprint (SDR-001 B):
`3000 / (1 - exp(1.315 - 0.119 T))`. -/
def nppTempMinus (T : α) : α :=
  3000.0 / (1.0 - Elem.exp (1.315 - 0.119 * T))

/-- `docs/api/parameters.md:308` (SDR-001 C): `3000 (1 - exp(1.315 - 0.119 T))`. -/
def nppTempOneMinus (T : α) : α :=
  3000.0 * (1.0 - Elem.exp (1.315 - 0.119 * T))

/-- VZJ Eq. 12 expanded: `49.75209511 + 50.753826 h - 0.3721 h²`. -/
def nppCanopyExpanded (h : α) : α :=
  49.75209511 + 50.753826 * h - 0.3721 * (h * h)

/-- `docs/workflows/index.md:578`: the mis-transcribed cubic `196 + 36 h - 0.61 h² - 12.09 h³`. -/
def nppCanopyDocsCubic (h : α) : α :=
  196.0 + 36.0 * h - 0.61 * (h * h) - 12.09 * (h * h * h)

/-- `docs/algorithms/eemt-calculations.md:88-95`: the dry-matter NPP clipped to `[0, 5]`. -/
def nppModisClipped (dn : α) : α :=
  fmax 0.0 (fmin 5.0 (nppModisDryMatter dn))

/-- SDR-004 B: `h_BIO = 22.2e6 J kg⁻¹` (Rasmussen et al. 2005, 22.2 kJ g⁻¹), period form. -/
def eBio222 (nppG : α) : α :=
  nppG / 1000.0 * 22200000.0

/-- SDR-004 C: the wood heating value `20.25e6 J kg⁻¹` used for E_BIO as well, period form. -/
def eBioHHV (nppG : α) : α :=
  nppG / 1000.0 * 20250000.0

/-- `docs/workflows/index.md:451`: `max(0, T - 273.15)` applied to a °C value. -/
def deltaTDocsK (T : α) : α :=
  fmax 0.0 (T - 273.15)

/-- SDR-006 B (Rasmussen et al. 2011, `T_ref = 273 K`): `max(0, T + 0.15)` with `T` in °C. -/
def deltaT273 (T : α) : α :=
  fmax 0.0 (T + 0.15)

/-- SDR-005 C (Zapata-Rios et al. 2016): `c_w = 4187 J kg⁻¹ K⁻¹`. -/
def ePpt4187 (f dT : α) : α :=
  f * 4187.0 * dT

/-- `docs/algorithms/eemt-calculations.md:173`: `ρ_w · P_eff[m] · c_w · ΔT` with
`P_eff[m] = f / 1000`. -/
def ePptDensity (f dT : α) : α :=
  1000.0 * (f / 1000.0) * 4180.0 * dT

/-- `docs/workflows/index.md:159-166`, notebook cell 14, `docs/examples/index.md:422,683`
(SDR-056 B): flux computed as `f / 1000` (m) without `ρ_w`. -/
def ePptNotebook (f dT : α) : α :=
  f / 1000.0 * 4180.0 * dT

/-- SDR-006 D (VZJ + supplement as printed): for months with `PPT > PET`,
`c_w (PPT - PET)(T_K - 273.15)` with no clamp on `ΔT` (`T` in °C here). -/
def ePptTradPublished (ppt pet T : α) : α :=
  if pet < ppt then (ppt - pet) * 4180.0 * T else 0.0

/-- `docs/workflows/index.md:176-180` (`eemt_flux = np.mean(E_BIO + E_PPT)` over the months, then
`* 365 * 24 * 3600 / 1e6`): the UNWEIGHTED mean of the period fluxes `E_i / (d_i · 86400)`
W m⁻² over records `((E_PPT,i, E_BIO,i), d_i)` (J m⁻² per period, period length in days); the
count is a fold of `1.0`s, since `Elem` has no `Nat` cast. The canonical annual mean flux is the
day-weighted mean `eemtAnnual (E_i) / (Σ d_i · 86400)` (`npp_eemt.eemt_annual`). -/
def eemtAnnualUnweightedMean (ms : List ((α × α) × α)) : α :=
  sumL (ms.map fun m => (m.1.1 + m.1.2) / (m.2 * 86400.0)) / sumL (ms.map fun _ => 1.0)

end Doc
end EEMT
