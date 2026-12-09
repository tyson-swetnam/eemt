-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.NppEemtLegacy
import EEMTKernel.Cases.NppEemt
/-!
Reference vectors for the legacy and documented forms of the `npp_eemt` family
(`equations/refvec/npp_eemt_legacy.json`). These are test oracles of the code as it is today,
not canonical values. Each spec keeps the canonical row id; the row's `lean.legacy_refvec`
entry with the same kernel gives inputs, outputs, domain and tolerance. Inputs are shared with the
canonical spec where the signature is the same, so a consumer can compare both at one point.
-/
namespace EEMT.RefVec

/-- `eemt/eemt/reemt.sh:199`. Cases keep `tmean = (tmax + tmin) / 2`. -/
def nppTradReemtSpec : Spec where
  id := "npp_eemt.lieth_temp"
  leanDecl := "EEMT.Legacy.nppTradReemt"
  inputs := #["tmean_degC", "tmax_degC", "tmin_degC"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[Legacy.nppTradReemt (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := #[
    { name := "below_guard", cls := "guard", inputs := #[-5.0, 0.0, -10.0] },
    { name := "at_guard_zero", cls := "guard", inputs := #[0.0, 5.0, -5.0] },
    { name := "above_guard", cls := "guard", inputs := #[0.5, 1.0, 0.0] },
    { name := "typical_15C", cls := "interior", inputs := #[15.0, 20.0, 10.0] },
    { name := "warm_25C", cls := "interior", inputs := #[25.0, 30.0, 20.0] }
  ]

/-- `docs/workflows/index.md:110` (SDR-001 B). Cases avoid the pole at `T0 ≈ 11.0504 °C`. -/
def nppTempMinusSpec : Spec where
  id := "npp_eemt.lieth_temp"
  leanDecl := "EEMT.Doc.nppTempMinus"
  inputs := #["T_degC"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[Doc.nppTempMinus (xs[0]!)]
  cases := #[
    { name := "negative_branch_0C", cls := "regression", inputs := #[0.0] },
    { name := "below_pole_11C", cls := "guard", inputs := #[11.0] },
    { name := "above_pole_11_1C", cls := "guard", inputs := #[11.1] },
    { name := "above_3000_15C", cls := "regression", inputs := #[15.0] },
    { name := "hot_40C", cls := "interior", inputs := #[40.0] }
  ]

/-- `docs/api/parameters.md:308` (SDR-001 C). -/
def nppTempOneMinusSpec : Spec where
  id := "npp_eemt.lieth_temp"
  leanDecl := "EEMT.Doc.nppTempOneMinus"
  inputs := #["T_degC"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[Doc.nppTempOneMinus (xs[0]!)]
  cases := #[
    { name := "lower_m60C", cls := "boundary", inputs := #[-60.0] },
    { name := "negative_0C", cls := "regression", inputs := #[0.0] },
    { name := "typical_15C", cls := "interior", inputs := #[15.0] },
    { name := "upper_60C", cls := "boundary", inputs := #[60.0] }
  ]

/-- `scripts/seaz_eemt_streaming.py:399-401`: no mask, guard `T > 0`. Same inputs as the
canonical `npp_eemt.npp_trad_annual` spec. -/
def nppTradNoMaskSpec : Spec where
  id := "npp_eemt.npp_trad_annual"
  leanDecl := "EEMT.Legacy.nppTradNoMask"
  inputs := names12 "T_degC" ++ names12 "PPT_mm" ++ names12 "PET_mm" ++ names12 "d_days"
  outputs := #["npp_g_m2"]
  exact := false
  eval := fun xs => #[Legacy.nppTradNoMask (records4 xs)]
  cases := nppTradSpec.cases

/-- `pinaleno/scripts/eemt_pinaleno_year.py:226-229`, three day temperatures and the annual
precipitation (the script divides each day by 365 whatever the number of days). -/
def nppMiamiHybridSpec : Spec where
  id := "npp_eemt.lieth_miami_min"
  leanDecl := "EEMT.Legacy.nppMiamiHybridPinaleno"
  inputs := #["T_day1_degC", "T_day2_degC", "T_day3_degC", "P_mm_yr"]
  outputs := #["npp_g_m2"]
  exact := false
  eval := fun xs => #[Legacy.nppMiamiHybridPinaleno [xs[0]!, xs[1]!, xs[2]!] (xs[3]!)]
  cases := #[
    { name := "all_frozen", cls := "regression", inputs := #[-1.0, -1.0, -1.0, 850.0] },
    { name := "mixed_guard", cls := "guard", inputs := #[-0.5, 0.0, 0.5, 850.0] },
    { name := "warm_P_limited", cls := "interior", inputs := #[15.0, 20.0, 25.0, 300.0] },
    { name := "warm_T_limited", cls := "interior", inputs := #[5.0, 10.0, 15.0, 3000.0] }
  ]

/-- `eemt/eemt/reemt.sh:209` and the Python copies: no floor. -/
def nppTopoReemtSpec : Spec where
  id := "npp_eemt.npp_topo"
  leanDecl := "EEMT.Legacy.nppTopoReemt"
  inputs := #["z_m", "northness"]
  outputs := #["npp_g_m2_yr"]
  exact := true
  eval := fun xs => #[Legacy.nppTopoReemt (xs[0]!) (xs[1]!)]
  cases := nppTopoSpec.cases

/-- VZJ Eq. 12 expanded (equal to the kernel over ℝ). -/
def nppCanopyExpandedSpec : Spec where
  id := "npp_eemt.npp_canopy"
  leanDecl := "EEMT.Doc.nppCanopyExpanded"
  inputs := #["h_m"]
  outputs := #["npp_g_m2_yr"]
  exact := true
  eval := fun xs => #[Doc.nppCanopyExpanded (xs[0]!)]
  cases := nppCanopySpec.cases

/-- `docs/workflows/index.md:578`: the cubic. -/
def nppCanopyDocsCubicSpec : Spec where
  id := "npp_eemt.npp_canopy"
  leanDecl := "EEMT.Doc.nppCanopyDocsCubic"
  inputs := #["h_m"]
  outputs := #["npp_g_m2_yr"]
  exact := true
  eval := fun xs => #[Doc.nppCanopyDocsCubic (xs[0]!)]
  cases := nppCanopySpec.cases

/-- `docs/algorithms/eemt-calculations.md:88-95`: clipped to `[0, 5]`. -/
def nppModisClippedSpec : Spec where
  id := "npp_eemt.npp_modis"
  leanDecl := "EEMT.Doc.nppModisClipped"
  inputs := #["DN"]
  outputs := #["npp_kg_dm_m2_yr"]
  exact := true
  eval := fun xs => #[Doc.nppModisClipped (xs[0]!)]
  cases := nppModisSpec.cases

/-- `eemt/eemt/reemt.sh:200,211`: no `/1000`. -/
def eBioReemtSpec : Spec where
  id := "npp_eemt.e_bio"
  leanDecl := "EEMT.Legacy.eBioReemt"
  inputs := #["npp_g_m2"]
  outputs := #["E_BIO_J_m2"]
  exact := true
  eval := fun xs => #[Legacy.eBioReemt (xs[0]!)]
  cases := eBioSpec.cases

/-- SDR-004 B: `h_BIO = 22.2 MJ kg⁻¹`. -/
def eBio222Spec : Spec where
  id := "npp_eemt.e_bio"
  leanDecl := "EEMT.Doc.eBio222"
  inputs := #["npp_g_m2"]
  outputs := #["E_BIO_J_m2"]
  exact := true
  eval := fun xs => #[Doc.eBio222 (xs[0]!)]
  cases := eBioSpec.cases

/-- SDR-004 C: `20.25 MJ kg⁻¹`. -/
def eBioHHVSpec : Spec where
  id := "npp_eemt.e_bio"
  leanDecl := "EEMT.Doc.eBioHHV"
  inputs := #["npp_g_m2"]
  outputs := #["E_BIO_J_m2"]
  exact := true
  eval := fun xs => #[Doc.eBioHHV (xs[0]!)]
  cases := eBioSpec.cases

/-- `eemt/eemt/reemt.sh:197`: `if(T > 0, T, 0)`. -/
def deltaTReemtSpec : Spec where
  id := "npp_eemt.delta_t"
  leanDecl := "EEMT.Legacy.deltaTReemt"
  inputs := #["T_degC"]
  outputs := #["dT_K"]
  exact := true
  eval := fun xs => #[Legacy.deltaTReemt (xs[0]!)]
  cases := deltaTSpec.cases

/-- `docs/workflows/index.md:451`: `max(0, T - 273.15)` on °C. -/
def deltaTDocsKSpec : Spec where
  id := "npp_eemt.delta_t"
  leanDecl := "EEMT.Doc.deltaTDocsK"
  inputs := #["T_degC"]
  outputs := #["dT_K"]
  exact := true
  eval := fun xs => #[Doc.deltaTDocsK (xs[0]!)]
  cases := deltaTSpec.cases

/-- SDR-006 B: `T_ref = 273 K`. -/
def deltaT273Spec : Spec where
  id := "npp_eemt.delta_t"
  leanDecl := "EEMT.Doc.deltaT273"
  inputs := #["T_degC"]
  outputs := #["dT_K"]
  exact := true
  eval := fun xs => #[Doc.deltaT273 (xs[0]!)]
  cases := deltaTSpec.cases

/-- `eemt/eemt/reemt.sh:197,215`, `C_WATER = 4185.5`. -/
def ePptReemtSpec : Spec where
  id := "npp_eemt.e_ppt"
  leanDecl := "EEMT.Legacy.ePptReemt"
  inputs := #["F_kg_m2", "dT_K"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Legacy.ePptReemt (xs[0]!) (xs[1]!)]
  cases := ePptSpec.cases

/-- SDR-005 C: `c_w = 4187`. -/
def ePpt4187Spec : Spec where
  id := "npp_eemt.e_ppt"
  leanDecl := "EEMT.Doc.ePpt4187"
  inputs := #["F_kg_m2", "dT_K"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Doc.ePpt4187 (xs[0]!) (xs[1]!)]
  cases := ePptSpec.cases

/-- `docs/algorithms/eemt-calculations.md:173`: density form. -/
def ePptDensitySpec : Spec where
  id := "npp_eemt.e_ppt"
  leanDecl := "EEMT.Doc.ePptDensity"
  inputs := #["F_kg_m2", "dT_K"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Doc.ePptDensity (xs[0]!) (xs[1]!)]
  cases := ePptSpec.cases

/-- SDR-056 B: the docs/notebook flux without `ρ_w`. -/
def ePptNotebookSpec : Spec where
  id := "npp_eemt.e_ppt"
  leanDecl := "EEMT.Doc.ePptNotebook"
  inputs := #["F_kg_m2", "dT_K"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Doc.ePptNotebook (xs[0]!) (xs[1]!)]
  cases := ePptSpec.cases

/-- Cases for the reemt.sh and Python E_PPT,TRAD copies (`PET_Trad` in cm). -/
def ePptTradLegacyCases : Array Case := #[
  { name := "wet_15C", cls := "interior", inputs := #[100.0, 5.0, 15.0] },
  { name := "dry_15C_negative", cls := "regression", inputs := #[20.0, 3.0, 20.0] },
  { name := "ppt_eq_pet", cls := "guard", inputs := #[100.0, 10.0, 15.0] },
  { name := "no_rain", cls := "guard", inputs := #[0.0, 5.0, 15.0] },
  { name := "T_zero", cls := "guard", inputs := #[100.0, 5.0, 0.0] },
  { name := "T_just_above_zero", cls := "guard", inputs := #[100.0, 5.0, 0.001] },
  { name := "upper_corner", cls := "boundary", inputs := #[3000.0, 0.0, 60.0] }
]

/-- `eemt/eemt/reemt.sh:197` (unclamped). -/
def ePptTradReemtSpec : Spec where
  id := "npp_eemt.e_ppt_trad_month"
  leanDecl := "EEMT.Legacy.ePptTradReemt"
  inputs := #["PPT_mm", "PET_Trad_cm", "T_degC"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Legacy.ePptTradReemt (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := ePptTradLegacyCases

/-- `scripts/seaz_eemt_streaming.py:397-398` and copies (clamped, 4185.5). -/
def ePptTradPythonSpec : Spec where
  id := "npp_eemt.e_ppt_trad_month"
  leanDecl := "EEMT.Legacy.ePptTradPython"
  inputs := #["PPT_mm", "PET_Trad_cm", "T_degC"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Legacy.ePptTradPython (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := ePptTradLegacyCases

/-- SDR-006 D: published form without the `ΔT` clamp. Same inputs as the canonical spec. -/
def ePptTradPublishedSpec : Spec where
  id := "npp_eemt.e_ppt_trad_month"
  leanDecl := "EEMT.Doc.ePptTradPublished"
  inputs := #["PPT_mm", "PET_mm", "T_degC"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[Doc.ePptTradPublished (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := ePptTradSpec.cases

/-- `eemt/eemt/reemt.sh:197-202`: one month of EEMT_Trad (annual NPP, no `/1000`). -/
def eemtTradReemtSpec : Spec where
  id := "npp_eemt.eemt_sum"
  leanDecl := "EEMT.Legacy.eemtTradReemt"
  inputs := #["PPT_mm", "PET_Trad_cm", "tmean_degC", "tmax_degC", "tmin_degC"]
  outputs := #["EEMT_MJ_m2"]
  exact := false
  eval := fun xs => #[Legacy.eemtTradReemt (xs[0]!) (xs[1]!) (xs[2]!) (xs[3]!) (xs[4]!)]
  cases := #[
    { name := "frozen", cls := "guard", inputs := #[50.0, 0.0, -2.0, 3.0, -7.0] },
    { name := "at_zero", cls := "guard", inputs := #[50.0, 0.0, 0.0, 5.0, -5.0] },
    { name := "just_above_zero", cls := "guard", inputs := #[50.0, 0.0, 0.5, 5.5, -4.5] },
    { name := "typical_month", cls := "regression", inputs := #[80.0, 5.0, 15.0, 22.0, 8.0] },
    { name := "dry_month_negative_eppt", cls := "regression",
      inputs := #[20.0, 3.0, 20.0, 28.0, 12.0] }
  ]

/-- `eemt/eemt/reemt.sh:209-217`: one month of EEMT_Topo (no floor, no `/1000`, 4185.5). -/
def eemtTopoReemtSpec : Spec where
  id := "npp_eemt.eemt_sum"
  leanDecl := "EEMT.Legacy.eemtTopoReemt"
  inputs := #["PPT_mm", "F_kg_m2", "tmean_topo_degC", "z_m", "northness"]
  outputs := #["EEMT_MJ_m2"]
  exact := true
  eval := fun xs => #[Legacy.eemtTopoReemt (xs[0]!) (xs[1]!) (xs[2]!) (xs[3]!) (xs[4]!)]
  cases := #[
    { name := "negative_npp", cls := "regression", inputs := #[50.0, 20.0, 15.0, 400.0, -0.5] },
    { name := "negative_F", cls := "regression", inputs := #[50.0, -11.14, 15.0, 1500.0, 0.0] },
    { name := "no_rain", cls := "guard", inputs := #[0.0, 0.0, 15.0, 1500.0, 0.0] },
    { name := "frozen", cls := "guard", inputs := #[50.0, 20.0, 0.0, 1500.0, 0.0] },
    { name := "typical", cls := "interior", inputs := #[80.0, 30.0, 12.0, 2000.0, 0.3] }
  ]

/-- Twelve `((E_PPT, E_BIO), d)` records from the flat input array. -/
def records3 (xs : Array Float) : List ((Float × Float) × Float) :=
  (List.range 12).map fun i => ((xs[i]!, xs[12 + i]!), xs[24 + i]!)

/-- `docs/workflows/index.md:176-180`: unweighted mean of the twelve period fluxes (W m⁻²). The
`npp_eemt.eemt_annual` energy cases with the month lengths of a 365-day year, plus a constant
1 W m⁻² flux (both means are 1) and equal 30-day periods (both means agree, theorem
`EEMT.eemtAnnualUnweightedMean_eq_of_const`). -/
def eemtAnnualUnweightedMeanSpec : Spec where
  id := "npp_eemt.eemt_annual"
  leanDecl := "EEMT.Doc.eemtAnnualUnweightedMean"
  inputs := names12 "E_PPT_J_m2" ++ names12 "E_BIO_J_m2" ++ names12 "d_days"
  outputs := #["EEMT_flux_W_m2"]
  exact := true
  eval := fun xs => #[Doc.eemtAnnualUnweightedMean (records3 xs)]
  cases := (eemtAnnualSpec.cases.map fun c => { c with inputs := c.inputs ++ monthDays }) ++ #[
    { name := "constant_1W", cls := "anchor",
      inputs := monthDays.map (· * 86400.0) ++ rep12 0.0 ++ monthDays },
    { name := "seasonal_equal_30d", cls := "anchor",
      inputs := ((eemtAnnualSpec.cases[2]?).map (·.inputs)).getD #[] ++ rep12 30.0 }
  ]

def nppEemtLegacyFamily : Family := { name := "npp_eemt_legacy", specs := #[
  nppTradReemtSpec, nppTempMinusSpec, nppTempOneMinusSpec, nppTradNoMaskSpec, nppMiamiHybridSpec,
  nppTopoReemtSpec, nppCanopyExpandedSpec, nppCanopyDocsCubicSpec, nppModisClippedSpec,
  eBioReemtSpec, eBio222Spec, eBioHHVSpec, deltaTReemtSpec, deltaTDocsKSpec, deltaT273Spec,
  ePptReemtSpec, ePpt4187Spec, ePptDensitySpec, ePptNotebookSpec, ePptTradReemtSpec,
  ePptTradPythonSpec, ePptTradPublishedSpec, eemtTradReemtSpec, eemtTopoReemtSpec,
  eemtAnnualUnweightedMeanSpec] }

end EEMT.RefVec
