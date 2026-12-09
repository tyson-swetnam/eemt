-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.NppEemt
import EEMTKernel.RefVec
/-!
Reference-vector cases for the `npp_eemt` family (canonical kernels).

Each spec evaluates the registry row's kernel at Float. Inputs, outputs, domain and tolerance
come from the registry row (`lean.refvec`); `lake exe refvec` rejects a case outside the domain
or a non-finite output. Guard cases sit on both sides of every branch point. Kernels without a
libm call are marked `exact` (their bits do not depend on the C library).

NaN is kept out on purpose: the canonical kernels substitute finite values for NaN inputs
(module note in `EEMTKernel.NppEemt`), and that behaviour waits on the nodata policy SDR-070.
No case has a non-finite input, and `lake exe refvec` would reject one (`lo ≤ NaN` is false).
Add NaN guard cases only after SDR-070 is decided.

List kernels (`nppTradAnnual`, `eemtAnnual`) take twelve period records; the inputs are the
twelve values of each field in period order (`T_01 … T_12`, then `PPT_01 …`).
-/
namespace EEMT.RefVec

/-- `p_01 … p_12`. -/
def names12 (p : String) : Array String :=
  (Array.range 12).map fun i => p ++ (if i + 1 < 10 then "_0" else "_") ++ toString (i + 1)

/-- Month lengths of a 365-day year. -/
def monthDays : Array Float := #[31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

/-- Twelve `(T, PPT, PET, d)` records from the flat input array. -/
def records4 (xs : Array Float) : List (Float × Float × Float × Float) :=
  (List.range 12).map fun i => (xs[i]!, xs[12 + i]!, xs[24 + i]!, xs[36 + i]!)

/-- Twelve `(E_PPT, E_BIO)` records from the flat input array. -/
def records2 (xs : Array Float) : List (Float × Float) :=
  (List.range 12).map fun i => (xs[i]!, xs[12 + i]!)

def rep12 (x : Float) : Array Float := Array.replicate 12 x

/-- A Float array literal (fixes the element type inside `++` chains). -/
def fa (xs : Array Float) : Array Float := xs

/-- `npp_eemt.lieth_temp`. Registry domain: T in [-60, 60] °C. -/
def liethTempSpec : Spec where
  id := "npp_eemt.lieth_temp"
  leanDecl := "EEMT.nppTemp"
  inputs := #["T_degC"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[nppTemp (xs[0]!)]
  cases := #[
    { name := "lower_bound_m60C", cls := "boundary", inputs := #[-60.0] },
    { name := "cold_m40C", cls := "interior", inputs := #[-40.0] },
    { name := "frozen_m10C", cls := "interior", inputs := #[-10.0] },
    { name := "zero_C", cls := "interior", inputs := #[0.0] },
    { name := "sdr001_5C", cls := "regression", inputs := #[5.0] },
    { name := "near_midpoint_11_05C", cls := "interior", inputs := #[11.05] },
    { name := "typical_15C", cls := "interior", inputs := #[15.0] },
    { name := "warm_25C", cls := "interior", inputs := #[25.0] },
    { name := "hot_40C", cls := "interior", inputs := #[40.0] },
    { name := "upper_bound_60C", cls := "boundary", inputs := #[60.0] }
  ]

/-- `npp_eemt.lieth_precip`. Domain P in [0, 10000] mm yr⁻¹. -/
def liethPrecipSpec : Spec where
  id := "npp_eemt.lieth_precip"
  leanDecl := "EEMT.nppPrecip"
  inputs := #["P_mm_yr"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[nppPrecip (xs[0]!)]
  cases := #[
    { name := "zero_P", cls := "anchor", inputs := #[0.0] },
    { name := "tiny_P_0_1mm", cls := "boundary", inputs := #[0.1] },
    { name := "arid_100mm", cls := "interior", inputs := #[100.0] },
    { name := "semiarid_500mm", cls := "interior", inputs := #[500.0] },
    { name := "pinaleno_850mm", cls := "regression", inputs := #[850.0] },
    { name := "humid_1500mm", cls := "interior", inputs := #[1500.0] },
    { name := "wet_3000mm", cls := "interior", inputs := #[3000.0] },
    { name := "upper_bound_10000mm", cls := "boundary", inputs := #[10000.0] }
  ]

/-- `npp_eemt.lieth_miami_min`. Domain T in [-60, 60] °C, P in [0, 10000] mm yr⁻¹. The branch
point at `T = 15 °C` is `P* ≈ 1439.02 mm`. -/
def liethMiamiSpec : Spec where
  id := "npp_eemt.lieth_miami_min"
  leanDecl := "EEMT.nppMiami"
  inputs := #["T_degC", "P_mm_yr"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[nppMiami (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "lower_corner", cls := "boundary", inputs := #[-60.0, 0.0] },
    { name := "zero_P_15C", cls := "anchor", inputs := #[15.0, 0.0] },
    { name := "P_limited_15C_300mm", cls := "interior", inputs := #[15.0, 300.0] },
    { name := "below_branch_15C_1430mm", cls := "guard", inputs := #[15.0, 1430.0] },
    { name := "above_branch_15C_1450mm", cls := "guard", inputs := #[15.0, 1450.0] },
    { name := "T_limited_5C_2000mm", cls := "interior", inputs := #[5.0, 2000.0] },
    { name := "frozen_m1C_850mm", cls := "regression", inputs := #[-1.0, 850.0] },
    { name := "upper_corner", cls := "boundary", inputs := #[60.0, 10000.0] }
  ]

/-- `npp_eemt.npp_trad_annual`. Twelve records `(T, PPT, PET, d)`. -/
def nppTradSpec : Spec where
  id := "npp_eemt.npp_trad_annual"
  leanDecl := "EEMT.nppTradAnnual"
  inputs := names12 "T_degC" ++ names12 "PPT_mm" ++ names12 "PET_mm" ++ names12 "d_days"
  outputs := #["npp_g_m2"]
  exact := false
  eval := fun xs => #[nppTradAnnual (records4 xs)]
  cases := #[
    { name := "all_wet_const_15C", cls := "anchor",
      inputs := rep12 15.0 ++ rep12 100.0 ++ rep12 50.0 ++ monthDays },
    { name := "all_dry", cls := "anchor",
      inputs := rep12 15.0 ++ rep12 0.0 ++ rep12 50.0 ++ monthDays },
    { name := "catalina_2000m", cls := "interior",
      inputs := fa #[2, 3, 5, 9, 13, 18, 19, 18, 16, 11, 6, 2] ++
        fa #[50, 45, 40, 10, 8, 10, 90, 100, 45, 30, 30, 50] ++
        fa #[10, 15, 30, 55, 85, 115, 110, 95, 75, 45, 20, 10] ++ monthDays },
    { name := "sdr002_frozen_wet_months", cls := "regression",
      inputs := fa #[-5, -3, 0, 4, 9, 14, 16, 15, 12, 7, 1, -4] ++ rep12 60.0 ++
        fa #[0, 0, 0, 30, 70, 110, 105, 90, 70, 40, 10, 0] ++ monthDays },
    { name := "mask_guard_ppt_eq_pet", cls := "guard",
      inputs := rep12 15.0 ++ fa #[50.0, 50.001, 50, 50.001, 50, 50.001, 50, 50.001, 50, 50.001, 50,
        50.001] ++ rep12 50.0 ++ monthDays },
    { name := "daily_records_d1", cls := "interior",
      inputs := rep12 10.0 ++ rep12 5.0 ++ rep12 2.0 ++ rep12 1.0 },
    { name := "extreme_bounds", cls := "boundary",
      inputs := fa #[-60, 60, -60, 60, -60, 60, -60, 60, -60, 60, -60, 60] ++ rep12 3000.0 ++
        rep12 0.0 ++ monthDays }
  ]

/-- `npp_eemt.npp_topo`. Domain z in [0, 4500] m, n in [-1, 1]. Floor edge at `n = 0`:
`z* = 287 / 0.39 ≈ 735.897 m`. -/
def nppTopoSpec : Spec where
  id := "npp_eemt.npp_topo"
  leanDecl := "EEMT.nppTopo"
  inputs := #["z_m", "northness"]
  outputs := #["npp_g_m2_yr"]
  exact := true
  eval := fun xs => #[nppTopo (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "floor_origin", cls := "boundary", inputs := #[0.0, 0.0] },
    { name := "floor_low_south", cls := "boundary", inputs := #[0.0, -1.0] },
    { name := "sdr013_negative_legacy", cls := "regression", inputs := #[400.0, -0.5] },
    { name := "below_floor_edge_735m", cls := "guard", inputs := #[735.0, 0.0] },
    { name := "above_floor_edge_737m", cls := "guard", inputs := #[737.0, 0.0] },
    { name := "mid_1500m_n05", cls := "interior", inputs := #[1500.0, 0.5] },
    { name := "high_2800m_n1", cls := "interior", inputs := #[2800.0, 1.0] },
    { name := "upper_4500m_south", cls := "boundary", inputs := #[4500.0, -1.0] },
    { name := "upper_4500m_north", cls := "boundary", inputs := #[4500.0, 1.0] }
  ]

/-- `npp_eemt.npp_canopy`. Domain h in [0, 26] m. -/
def nppCanopySpec : Spec where
  id := "npp_eemt.npp_canopy"
  leanDecl := "EEMT.nppCanopy"
  inputs := #["h_m"]
  outputs := #["npp_g_m2_yr"]
  exact := true
  eval := fun xs => #[nppCanopy (xs[0]!)]
  cases := #[
    { name := "bare_0m", cls := "boundary", inputs := #[0.0] },
    { name := "reaches_100_0_997m", cls := "interior", inputs := #[0.997] },
    { name := "docs_cubic_negative_3m", cls := "regression", inputs := #[3.0] },
    { name := "mid_10m", cls := "interior", inputs := #[10.0] },
    { name := "square_zero_19_825m", cls := "interior", inputs := #[19.825] },
    { name := "tall_26m", cls := "boundary", inputs := #[26.0] }
  ]

/-- `npp_eemt.npp_modis`. Domain DN in [-30000, 32700]. -/
def nppModisSpec : Spec where
  id := "npp_eemt.npp_modis"
  leanDecl := "EEMT.nppModisDryMatter"
  inputs := #["DN"]
  outputs := #["npp_kg_dm_m2_yr"]
  exact := true
  eval := fun xs => #[nppModisDryMatter (xs[0]!)]
  cases := #[
    { name := "min_valid", cls := "boundary", inputs := #[-30000.0] },
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "one_kg_dm", cls := "anchor", inputs := #[4500.0] },
    { name := "typical", cls := "interior", inputs := #[10000.0] },
    { name := "docs_clip_edge_5kg", cls := "guard", inputs := #[22500.0] },
    { name := "max_valid", cls := "boundary", inputs := #[32700.0] }
  ]

/-- `npp_eemt.e_bio` (period form). Domain NPP in [0, 5000] g m⁻². -/
def eBioSpec : Spec where
  id := "npp_eemt.e_bio"
  leanDecl := "EEMT.eBio"
  inputs := #["npp_g_m2"]
  outputs := #["E_BIO_J_m2"]
  exact := true
  eval := fun xs => #[eBio (xs[0]!)]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "topo_floor_100g", cls := "regression", inputs := #[100.0] },
    { name := "lieth_at_0C", cls := "interior", inputs := #[634.954] },
    { name := "mid_1500g", cls := "interior", inputs := #[1500.0] },
    { name := "lieth_asymptote_3000g", cls := "interior", inputs := #[3000.0] },
    { name := "upper_5000g", cls := "boundary", inputs := #[5000.0] }
  ]

/-- `npp_eemt.delta_t`. Domain T in [-60, 60] °C. -/
def deltaTSpec : Spec where
  id := "npp_eemt.delta_t"
  leanDecl := "EEMT.deltaT"
  inputs := #["T_degC"]
  outputs := #["dT_K"]
  exact := true
  eval := fun xs => #[deltaT (xs[0]!)]
  cases := #[
    { name := "lower_m60C", cls := "boundary", inputs := #[-60.0] },
    { name := "below_zero", cls := "guard", inputs := #[-0.5] },
    { name := "at_zero", cls := "guard", inputs := #[0.0] },
    { name := "above_zero", cls := "guard", inputs := #[0.5] },
    { name := "typical_15C", cls := "interior", inputs := #[15.0] },
    { name := "upper_60C", cls := "boundary", inputs := #[60.0] }
  ]

/-- `npp_eemt.e_ppt`. Domain F in [0, 3000] kg m⁻², dT in [0, 60] K. -/
def ePptSpec : Spec where
  id := "npp_eemt.e_ppt"
  leanDecl := "EEMT.ePpt"
  inputs := #["F_kg_m2", "dT_K"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[ePpt (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "no_water", cls := "anchor", inputs := #[0.0, 10.0] },
    { name := "frozen", cls := "anchor", inputs := #[100.0, 0.0] },
    { name := "typical", cls := "interior", inputs := #[100.0, 15.0] },
    { name := "wet_month", cls := "interior", inputs := #[500.0, 20.0] },
    { name := "sdr005_constant", cls := "regression", inputs := #[11.14, 15.0] },
    { name := "upper_corner", cls := "boundary", inputs := #[3000.0, 60.0] }
  ]

/-- `npp_eemt.e_ppt_trad_month`. Domain PPT, PET in [0, 3000] mm, T in [-60, 60] °C. -/
def ePptTradSpec : Spec where
  id := "npp_eemt.e_ppt_trad_month"
  leanDecl := "EEMT.ePptTradMonth"
  inputs := #["PPT_mm", "PET_mm", "T_degC"]
  outputs := #["E_PPT_J_m2"]
  exact := true
  eval := fun xs => #[ePptTradMonth (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := #[
    { name := "wet_15C", cls := "interior", inputs := #[100.0, 50.0, 15.0] },
    { name := "dry_15C", cls := "interior", inputs := #[50.0, 100.0, 15.0] },
    { name := "ppt_eq_pet", cls := "guard", inputs := #[100.0, 100.0, 15.0] },
    { name := "ppt_just_above_pet", cls := "guard", inputs := #[100.0, 99.999, 15.0] },
    { name := "T_zero", cls := "guard", inputs := #[100.0, 50.0, 0.0] },
    { name := "T_just_above_zero", cls := "guard", inputs := #[100.0, 50.0, 0.001] },
    { name := "frozen_m5C", cls := "interior", inputs := #[100.0, 50.0, -5.0] },
    { name := "sdr006_legacy_negative", cls := "regression", inputs := #[20.0, 30.0, 20.0] },
    { name := "upper_corner", cls := "boundary", inputs := #[3000.0, 0.0, 60.0] }
  ]

/-- `npp_eemt.eemt_sum`. Domain both components in [0, 1e9] J m⁻². -/
def eemtSumSpec : Spec where
  id := "npp_eemt.eemt_sum"
  leanDecl := "EEMT.eemtMJ"
  inputs := #["E_PPT_J_m2", "E_BIO_J_m2"]
  outputs := #["EEMT_MJ_m2"]
  exact := true
  eval := fun xs => #[eemtMJ (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[0.0, 0.0] },
    { name := "topo_floor_only", cls := "regression", inputs := #[0.0, 2200000.0] },
    { name := "typical_month", cls := "interior", inputs := #[1000000.0, 2200000.0] },
    { name := "wet_year", cls := "interior", inputs := #[500000000.0, 66000000.0] },
    { name := "upper_corner", cls := "boundary", inputs := #[1000000000.0, 1000000000.0] }
  ]

/-- `npp_eemt.eemt_annual`. Twelve `(E_PPT, E_BIO)` records, J m⁻². -/
def eemtAnnualSpec : Spec where
  id := "npp_eemt.eemt_annual"
  leanDecl := "EEMT.eemtAnnual"
  inputs := names12 "E_PPT_J_m2" ++ names12 "E_BIO_J_m2"
  outputs := #["EEMT_J_m2"]
  exact := true
  eval := fun xs => #[eemtAnnual (records2 xs)]
  cases := #[
    { name := "zero", cls := "anchor", inputs := rep12 0.0 ++ rep12 0.0 },
    { name := "constant", cls := "anchor", inputs := rep12 1000000.0 ++ rep12 2000000.0 },
    { name := "seasonal", cls := "interior",
      inputs := fa #[0, 0, 2000000, 5000000, 9000000, 0, 30000000, 40000000, 8000000, 1000000,
          0, 0] ++
        fa #[0, 100000, 1500000, 3000000, 4500000, 5000000, 5200000, 5000000, 4000000, 2500000,
          800000, 0] },
    { name := "upper", cls := "boundary", inputs := rep12 1000000000.0 ++ rep12 1000000000.0 }
  ]

/-- `npp_eemt.f_bio`. Domain both in [0, 1e9]; `(0, 0)` (EEMT = 0) is not emitted. -/
def fBioSpec : Spec where
  id := "npp_eemt.f_bio"
  leanDecl := "EEMT.fBio"
  inputs := #["E_BIO", "E_PPT"]
  outputs := #["F_BIO"]
  exact := true
  eval := fun xs => #[fBio (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "equal_half", cls := "guard", inputs := #[1.0, 1.0] },
    { name := "regime_witness_6_7", cls := "regression", inputs := #[60.0, 10.0] },
    { name := "no_bio", cls := "boundary", inputs := #[0.0, 5.0] },
    { name := "no_ppt", cls := "boundary", inputs := #[5.0, 0.0] },
    { name := "typical", cls := "interior", inputs := #[2200000.0, 500000000.0] },
    { name := "upper", cls := "boundary", inputs := #[1000000000.0, 1000000000.0] }
  ]

/-- `npp_eemt.regime_threshold`. Domain EEMT in [0, 1e4] MJ m⁻² yr⁻¹. -/
def regimeSpec : Spec where
  id := "npp_eemt.regime_threshold"
  leanDecl := "EEMT.regimeLow"
  inputs := #["EEMT_MJ_m2_yr"]
  outputs := #["is_low"]
  exact := true
  eval := fun xs => #[regimeLow (xs[0]!)]
  cases := #[
    { name := "zero", cls := "boundary", inputs := #[0.0] },
    { name := "below_70", cls := "guard", inputs := #[69.999] },
    { name := "at_70", cls := "guard", inputs := #[70.0] },
    { name := "above_70", cls := "guard", inputs := #[70.001] },
    { name := "upper", cls := "boundary", inputs := #[10000.0] }
  ]

/-- `npp_eemt.energy_total` (W m⁻²). -/
def energyTotalSpec : Spec where
  id := "npp_eemt.energy_total"
  leanDecl := "EEMT.energyTotal"
  inputs := #["E_ET", "E_PPT", "E_BIO", "E_ELEV", "E_GEO", "E_I"]
  outputs := #["E_Total"]
  exact := true
  eval := fun xs => #[energyTotal (xs[0]!) (xs[1]!) (xs[2]!) (xs[3]!) (xs[4]!) (xs[5]!)]
  cases := #[
    { name := "witness_13", cls := "regression", inputs := #[0.0, 10.0, 3.0, 0.0, 0.0, 0.0] },
    { name := "typical", cls := "interior", inputs := #[40.0, 2.0, 1.5, 0.03, 0.02, 0.1] },
    { name := "signed_terms", cls := "boundary",
      inputs := #[0.0, 0.0, 0.0, 0.0, -10000.0, 10000.0] }
  ]

/-- `npp_eemt.energy_subsurface` (W m⁻²). -/
def energySubsurfaceSpec : Spec where
  id := "npp_eemt.energy_subsurface"
  leanDecl := "EEMT.energySubsurface"
  inputs := #["E_ePPT", "E_BIO", "E_ELEV", "E_GEO", "E_I"]
  outputs := #["E_Subsurface"]
  exact := true
  eval := fun xs => #[energySubsurface (xs[0]!) (xs[1]!) (xs[2]!) (xs[3]!) (xs[4]!)]
  cases := #[
    { name := "witness_7", cls := "regression", inputs := #[4.0, 3.0, 0.0, 0.0, 0.0] },
    { name := "typical", cls := "interior", inputs := #[1.0, 1.5, 0.03, 0.02, 0.1] },
    { name := "upper", cls := "boundary", inputs := #[10000.0, 10000.0, 10000.0, 10000.0, 10000.0] }
  ]

/-- `npp_eemt.energy_lambda_2011` (W m⁻²). -/
def energyLambdaSpec : Spec where
  id := "npp_eemt.energy_lambda_2011"
  leanDecl := "EEMT.energyLambda2011"
  inputs := #["E_ET", "E_PPT", "E_BIO", "E_ELV", "E_GEO", "xi"]
  outputs := #["Lambda"]
  exact := true
  eval := fun xs => #[energyLambda2011 (xs[0]!) (xs[1]!) (xs[2]!) (xs[3]!) (xs[4]!) (xs[5]!)]
  cases := #[
    { name := "typical", cls := "interior", inputs := #[40.0, 1.0, 1.5, 0.03, 0.02, 0.1] },
    { name := "zero", cls := "anchor", inputs := #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0] },
    { name := "signed_terms", cls := "boundary",
      inputs := #[0.0, 0.0, 0.0, 0.0, -10000.0, -10000.0] }
  ]

/-- `npp_eemt.e_et`. -/
def eEtSpec : Spec where
  id := "npp_eemt.e_et"
  leanDecl := "EEMT.eEt"
  inputs := #["ET_kg_m2_s", "h_v_J_kg"]
  outputs := #["E_ET_W_m2"]
  exact := true
  eval := fun xs => #[eEt (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "zero_et", cls := "anchor", inputs := #[0.0, 2450000.0] },
    { name := "1_5_m_per_yr", cls := "interior", inputs := #[0.0000475646879756, 2450000.0] },
    { name := "upper", cls := "boundary", inputs := #[0.0001, 2600000.0] },
    { name := "low_hv", cls := "boundary", inputs := #[0.00001, 2200000.0] }
  ]

/-- `npp_eemt.e_elv`. -/
def eElvSpec : Spec where
  id := "npp_eemt.e_elv"
  leanDecl := "EEMT.eElv"
  inputs := #["rho_kg_m3", "H_S_m", "U_m_s"]
  outputs := #["E_ELV_W_m2"]
  exact := true
  eval := fun xs => #[eElv (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[2650.0, 1.0, 0.0] },
    { name := "typical_1mm_yr", cls := "interior", inputs := #[2650.0, 1.0, 0.0000000000317] },
    { name := "upper", cls := "boundary", inputs := #[3500.0, 100.0, 0.000000001] }
  ]

/-- `npp_eemt.e_geo`. -/
def eGeoSpec : Spec where
  id := "npp_eemt.e_geo"
  leanDecl := "EEMT.eGeo"
  inputs := #["N_mol_m2_s", "dG_J_mol"]
  outputs := #["E_GEO_W_m2"]
  exact := true
  eval := fun xs => #[eGeo (xs[0]!) (xs[1]!)]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[0.0, 262000.0] },
    { name := "albite", cls := "interior", inputs := #[0.0000000001, 262000.0] },
    { name := "negative_dG", cls := "boundary", inputs := #[0.000001, -1000000.0] }
  ]

/-- `npp_eemt.f_bio_temperature`. Illustrative parameters (the source gives the fits only as a
figure). -/
def fBioTempSpec : Spec where
  id := "npp_eemt.f_bio_temperature"
  leanDecl := "EEMT.fBioTemp"
  inputs := #["F_BIO_ref", "c_T", "EEMT_W_m2"]
  outputs := #["F_BIO_T"]
  exact := false
  eval := fun xs => #[fBioTemp (xs[0]!) (xs[1]!) (xs[2]!)]
  cases := #[
    { name := "c_minus1_unit", cls := "anchor", inputs := #[1.0, -1.0, 1.0] },
    { name := "c_minus1_typical", cls := "interior", inputs := #[0.5, -1.0, 2.0] },
    { name := "c_minus07_cold", cls := "interior", inputs := #[0.8, -0.7, 0.5] },
    { name := "lower", cls := "boundary", inputs := #[0.01, -1.5, 0.01] },
    { name := "upper", cls := "boundary", inputs := #[100.0, -0.5, 100.0] }
  ]

def nppEemtFamily : Family := { name := "npp_eemt", specs := #[
  liethTempSpec, liethPrecipSpec, liethMiamiSpec, nppTradSpec, nppTopoSpec, nppCanopySpec,
  nppModisSpec, eBioSpec, deltaTSpec, ePptSpec, ePptTradSpec, eemtSumSpec, eemtAnnualSpec,
  fBioSpec, regimeSpec, energyTotalSpec, energySubsurfaceSpec, energyLambdaSpec, eEtSpec,
  eElvSpec, eGeoSpec, fBioTempSpec] }

end EEMT.RefVec
