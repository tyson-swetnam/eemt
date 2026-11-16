-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# NPP and EEMT kernels (family `npp_eemt`)

Registry rows: `equations/registry.toml`, family `npp_eemt`. Every kernel is generic over `Elem`,
uses decimal literals only, and is composed from the sub-kernels above it. Units follow the
pipelines: NPP in g m⁻² (per year or per period), energies in J m⁻² per period, EEMT in MJ m⁻²
per period, temperatures in °C, water amounts in kg m⁻² (= mm of water).

The `Elem` class has no `min`/`max`: `NppEemt.fmax`/`NppEemt.fmin` are written with one `if`
each (proved equal to `max`/`min` over ℝ in `EEMTVerify.NppEemt.Common`). Period records are
tuples; list kernels are left folds (`NppEemt.sumL`).

## Float and NaN (nodata): recorded, not yet decided

Over `Float` a comparison with NaN is false, so every `if a < b` branch takes its `else` side
when an operand is NaN. The kernels below therefore do NOT propagate NaN through `fmax`,
`fmin` or a branch: they substitute a finite value (the floor, `0`, or the other branch).
Observed in `eemt-work/lean:v4.35.0` (`lake env lean --run` probe, 2026-11-15):
`nppTopo(NaN, 0) = nppTopo(0, NaN) = 100`; `deltaT(NaN) = 0`;
`ePptTradMonth(NaN, 10, 15) = ePptTradMonth(50, NaN, 15) = ePptTradMonth(50, 10, NaN) = 0`;
`nppTradMonth(15, NaN, 10, 31) = nppTradMonth(15, 50, NaN, 31) = 0` (so a period with NaN PPT
or PET adds 0 to `nppTradAnnual` and `eemtTradAnnualMJ`); `regimeLow(NaN) = 0` (classified
"not low"); `nppMiami(NaN, 800) = nppPrecip 800 = 1236.302798` but `nppMiami(15, NaN) = NaN`.
Kernels without a branch (`nppTemp`, `nppPrecip`, `eBio`, `ePpt`, `eemtMJ`, `nppCanopy`,
`fBio`, …) return NaN for a NaN input. NumPy consumers using `np.maximum`/`np.minimum`
(which propagate NaN) therefore differ from these kernels on nodata cells. Over ℝ there is no
NaN, so no theorem covers this. The proposed nodata policy SDR-070 option A ("a non-finite
input gives NaN for that cell, and kernels never substitute a value") would change this
behaviour; nothing is changed before the owner decides. NaN never reaches the reference
vectors: `lake exe refvec` rejects an input outside the registry domain, and `lo ≤ NaN` is
false.
-/
namespace EEMT
variable {α : Type} [Elem α]

namespace NppEemt

/-- `max a b`: `b` when `a < b`, otherwise `a`.
Float: `fmax NaN b = NaN` but `fmax a NaN = a` (NaN propagates only from the first argument;
see the module note and SDR-070). -/
def fmax (a b : α) : α := if a < b then b else a

/-- `min a b`: `a` when `a < b`, otherwise `b`.
Float: `fmin NaN b = b` but `fmin a NaN = NaN` (NaN propagates only from the second argument;
see the module note and SDR-070). -/
def fmin (a b : α) : α := if a < b then a else b

/-- Left-fold sum of a list (house rule: sums are left folds). -/
def sumL (xs : List α) : α := xs.foldl (· + ·) 0.0

end NppEemt
open NppEemt

/-- `npp_eemt.lieth_temp` (SDR-001 A): Lieth (Miami) temperature-limited NPP,
`NPP_T = 3000 / (1 + exp(1.315 - 0.119 T))`, `T` in °C, result in g m⁻² yr⁻¹ dry matter.
Lieth 1975 as restated in doi:10.5194/hess-16-725-2012 p. 729 (secondary-read). -/
def nppTemp (T : α) : α :=
  3000.0 / (1.0 + Elem.exp (1.315 - 0.119 * T))

/-- `npp_eemt.lieth_precip`: Lieth (Miami) precipitation-limited NPP,
`NPP_P = 3000 (1 - exp(-0.000664 P))`, `P` the annual precipitation total in mm, g m⁻² yr⁻¹.
Not part of the published EEMT method (SDR-055 A: no pipeline uses it). -/
def nppPrecip (P : α) : α :=
  3000.0 * (1.0 - Elem.exp (-(0.000664 * P)))

/-- `npp_eemt.lieth_miami_min`: the Miami model `min(NPP_T(T), NPP_P(P))` on annual means
(SDR-055 A: not used by any pipeline).
Float: asymmetric on NaN (through `fmin`): `nppMiami NaN P = nppPrecip P` (finite), while
`nppMiami T NaN = NaN` (SDR-070, not yet decided). -/
def nppMiami (T P : α) : α :=
  fmin (nppTemp T) (nppPrecip P)

/-- One period of `npp_eemt.npp_trad_annual` (SDR-002 A): the Lieth NPP of the period's mean
temperature times the period's share `d / 365` of the year, counted only when `PPT > PET`
(no temperature guard). Result in g m⁻² for the period.
Float: NaN in `ppt` or `pet` makes `pet < ppt` false, so the result is `0`, not NaN; NaN in
`T` or `d` gives NaN only in a wet period (SDR-070, not yet decided). -/
def nppTradMonth (T ppt pet d : α) : α :=
  if pet < ppt then nppTemp T * (d / 365.0) else 0.0

/-- `npp_eemt.npp_trad_annual` (SDR-002 A): `Σ_i 1[PPT_i > PET_i] NPP_T(T_i) d_i / 365` over
period records `(T_i, PPT_i, PET_i, d_i)`; the driver passes months (default) or days
(SDR-015 C).
Float: a period whose PPT or PET is NaN contributes `0` to the sum (see `nppTradMonth`). -/
def nppTradAnnual (ms : List (α × α × α × α)) : α :=
  sumL (ms.map fun m => nppTradMonth m.1 m.2.1 m.2.2.1 m.2.2.2)

/-- `npp_eemt.npp_topo` (SDR-013 A): `max(100, 0.39 z + 346 n - 187)` g m⁻² yr⁻¹ (aboveground),
`z` in m, `n` northness (SDR-012 A). VZJ 2015 Eq. 11.
Float: NaN in `z` or `n` gives the floor `100`, not NaN (`fmax 100 NaN = 100`; SDR-070, not yet
decided). -/
def nppTopo (z n : α) : α :=
  fmax 100.0 (0.39 * z + 346.0 * n - 187.0)

/-- `npp_eemt.npp_canopy`: VZJ 2015 Eq. 12, `196 + 36 h - (0.61 h - 12.0933)²` g m⁻² yr⁻¹,
`h` canopy height in m (the NPP of the experimental EEMT_TOPO-VEG binding, SDR-050 A). -/
def nppCanopy (h : α) : α :=
  196.0 + 36.0 * h - (0.61 * h - 12.0933) * (0.61 * h - 12.0933)

/-- `npp_eemt.npp_modis` (SDR-053 A): MOD17A3 stored value to dry matter,
`DN · 0.0001 / 0.45` kg m⁻² yr⁻¹ (scale to kg C m⁻² yr⁻¹, then carbon fraction 0.45). -/
def nppModisDryMatter (dn : α) : α :=
  dn * 0.0001 / 0.45

/-- `npp_eemt.e_bio` (SDR-003 A), period form: NPP in g m⁻² per period to
`E_BIO = NPP / 1000 · 22e6` J m⁻² per period (`h_BIO = 22 MJ kg⁻¹`, SDR-004 A). -/
def eBio (nppG : α) : α :=
  nppG / 1000.0 * 22000000.0

/-- `npp_eemt.e_bio`, flux form (VZJ Eq. 5): NPP in kg m⁻² s⁻¹ (or kg m⁻² per period) times
`h_BIO = 22e6 J kg⁻¹`. -/
def eBioFlux (nppKg : α) : α :=
  nppKg * 22000000.0

/-- `npp_eemt.delta_t` (SDR-006 A): `ΔT = max(0, T)` with `T` in °C (`T_ref = 273.15 K`).
Float: `deltaT NaN = 0`, not NaN (`fmax 0 NaN = 0`; SDR-070, not yet decided). -/
def deltaT (T : α) : α :=
  fmax 0.0 T

/-- `npp_eemt.e_ppt` (SDR-005 A): `E_PPT = F c_w ΔT`, `F` in kg m⁻² (= mm of water) per
period, `c_w = 4180 J kg⁻¹ K⁻¹`, `ΔT` in K; J m⁻² per period. -/
def ePpt (f dT : α) : α :=
  f * 4180.0 * dT

/-- `npp_eemt.e_ppt_trad_month` (SDR-006 A): `c_w max(0, PPT - PET) max(0, T)`, PPT and PET in
mm per period, `T` in °C; J m⁻² per period.
Float: NaN in any one input gives `0`, not NaN (`P_eff` or `ΔT` becomes 0 through `fmax`;
SDR-070, not yet decided). -/
def ePptTradMonth (ppt pet T : α) : α :=
  ePpt (fmax 0.0 (ppt - pet)) (deltaT T)

/-- `npp_eemt.eemt_sum` (SDR-023 A): `EEMT = E_PPT + E_BIO`, both in J m⁻² per period,
reported in MJ m⁻² per period. -/
def eemtMJ (ePptJ eBioJ : α) : α :=
  (ePptJ + eBioJ) / 1000000.0

/-- `npp_eemt.eemt_annual` (SDR-023 A): `Σ_i (E_PPT,i + E_BIO,i)` over period records
`(E_PPT,i, E_BIO,i)` in J m⁻² (the result is J m⁻² for the year). -/
def eemtAnnual (ms : List (α × α)) : α :=
  sumL (ms.map fun m => m.1 + m.2)

/-- EEMT_TRAD for a year in MJ m⁻² (VZJ 2015 p. 9 binding): `Σ_i E_PPT,i` from
`ePptTradMonth` plus `E_BIO` of the masked, shared Lieth NPP, over records
`(T_i, PPT_i, PET_i, d_i)`. PET_i comes from the PET family (SDR-007, SDR-068).
Float: inherits the NaN substitutions of `ePptTradMonth` and `nppTradMonth`. -/
def eemtTradAnnualMJ (ms : List (α × α × α × α)) : α :=
  eemtMJ (sumL (ms.map fun m => ePptTradMonth m.2.1 m.2.2.1 m.1)) (eBio (nppTradAnnual ms))

/-- EEMT_TOPO for a year in MJ m⁻² (VZJ 2015 p. 9 binding): `Σ_i E_PPT(F_i, ΔT(T_i))` over
records `(F_i, T_i)` (`F_i` from the water family, kg m⁻² per period) plus `E_BIO` of the
floored annual `NPP_TOPO`.
Float: NaN `T_i` gives `E_PPT,i = 0`; NaN `z` or `n` gives the floor `NPP_TOPO = 100`. -/
def eemtTopoAnnualMJ (ms : List (α × α)) (z n : α) : α :=
  eemtMJ (sumL (ms.map fun m => ePpt m.1 (deltaT m.2))) (eBio (nppTopo z n))

/-- EXPERIMENTAL (SDR-050 A; owner 2026-11-15: implement as approved, labelled experimental;
revising it is follow-up work): EEMT_TOPO-VEG for a year in MJ m⁻². `F_i` comes from the
Penman-Monteith AET with the canopy aerodynamic resistance of SDR-050 A (`z_m = z_h = h + 2 m`,
`z_oh = z_om`; PET and water families); the NPP is VZJ Eq. 12 (`nppCanopy`). -/
def eemtTopoVegAnnualMJ (ms : List (α × α)) (h : α) : α :=
  eemtMJ (sumL (ms.map fun m => ePpt m.1 (deltaT m.2))) (eBio (nppCanopy h))

/-- `npp_eemt.f_bio`: `F_BIO = E_BIO / EEMT` with `EEMT = E_BIO + E_PPT` (same unit). -/
def fBio (eB eP : α) : α :=
  eB / (eB + eP)

/-- `npp_eemt.regime_threshold`: indicator of the low-EEMT (E_BIO-dominated, water-limited)
class, `1` when `EEMT < 70 MJ m⁻² yr⁻¹`, else `0`. The value 70 is an empirical break point
(Rasmussen et al. 2011 Fig. 2b), not a derived constant.
Float: `regimeLow NaN = 0`, i.e. a nodata cell is classified "not low" (SDR-070, not yet
decided). -/
def regimeLow (eemtYr : α) : α :=
  if eemtYr < 70.0 then 1.0 else 0.0

/-- `npp_eemt.energy_total` (VZJ Eq. 1), all terms W m⁻²:
`E_ET + E_PPT + E_BIO + E_ELEV + E_GEO + Σ E_i`. -/
def energyTotal (eEt' ePpt' eBio' eElev eGeo' eI : α) : α :=
  eEt' + ePpt' + eBio' + eElev + eGeo' + eI

/-- `npp_eemt.energy_subsurface` (VZJ Eq. 2), all terms W m⁻²:
`E_ePPT + E_BIO + E_ELEV + E_GEO + Σ E_i`. -/
def energySubsurface (eePpt eBio' eElev eGeo' eI : α) : α :=
  eePpt + eBio' + eElev + eGeo' + eI

/-- `npp_eemt.energy_lambda_2011` (Rasmussen et al. 2011 Eq. 6), all terms W m⁻²:
`Λ = E_ET + E_PPT + E_BIO + E_ELV + E_GEO + ξ`. -/
def energyLambda2011 (eEt' ePpt' eBio' eElv' eGeo' xi : α) : α :=
  eEt' + ePpt' + eBio' + eElv' + eGeo' + xi

/-- `npp_eemt.e_et`: `E_ET = ET h_v` (W m⁻² from kg m⁻² s⁻¹ and J kg⁻¹). -/
def eEt (et hv : α) : α :=
  et * hv

/-- `npp_eemt.e_elv`: `E_ELV = ρ H_S g U` with `g = 9.81 m s⁻²` (W m⁻²). -/
def eElv (rho hs u : α) : α :=
  rho * hs * 9.81 * u

/-- `npp_eemt.e_geo`: `E_GEO = N ΔG_R` (W m⁻² from mol m⁻² s⁻¹ and J mol⁻¹). -/
def eGeo (nFlux dG : α) : α :=
  nFlux * dG

/-- `npp_eemt.f_bio_temperature` (Rasmussen 2012 Eq. 8): `(F_BIO-ref)_T · EEMT^c_T`, `EEMT > 0`
in W m⁻². -/
def fBioTemp (fref cT e : α) : α :=
  fref * Elem.rpow e cT

end EEMT
