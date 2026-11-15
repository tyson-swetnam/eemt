-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Water
import EEMTKernel.WaterLegacy
import EEMTKernel.RefVec
/-!
# Reference-vector cases for the `water` family

Tolerance, input names and domain come from the registry rows (`lean.refvec` for `waterFamily`,
`lean.legacy_refvec` for `waterLegacyFamily`); `lake exe refvec` checks every case against them.
Classes: `interior`, `boundary` (domain endpoints), `guard` (both sides of and at every branch
point), `anchor` (a value proved or exact), `regression` (a discriminating input of an SDR).
List kernels are evaluated on five cells (MCWI) or three lower neighbours (MFD).
-/
namespace EEMT.RefVec

private def c (name cls : String) (xs : Array Float) : Case := { name, cls, inputs := xs }

def balanceSpec : Spec where
  id := "water.balance_identity"
  leanDecl := "EEMT.subsurfaceFlux"
  inputs := #["PPT_mm", "AET_mm", "SR_mm"]
  outputs := #["F_mm"]
  exact := true
  eval := fun x => #[subsurfaceFlux x[0]! x[1]! x[2]!]
  cases := #[
    c "zero" "boundary" #[0.0, 0.0, 0.0],
    c "typical" "interior" #[100.0, 60.0, 10.0],
    c "runon_negative_sr" "interior" #[100.0, 60.0, -25.0],
    c "aet_equals_ppt" "anchor" #[80.0, 80.0, 0.0],
    c "upper" "boundary" #[1000.0, 1000.0, 1000.0],
    c "lower_sr" "boundary" #[1000.0, 0.0, -500.0]]

def aridityIndexSpec : Spec where
  id := "water.aridity_index"
  leanDecl := "EEMT.aridity"
  inputs := #["PET_mm", "PPT_mm"]
  outputs := #["phi"]
  exact := true
  eval := fun x => #[aridity x[0]! x[1]!]
  cases := #[
    c "pet_zero" "boundary" #[0.0, 100.0],
    c "energy_limited_0_7" "interior" #[350.0, 500.0],
    c "water_limited_2" "interior" #[100.0, 50.0],
    c "equal" "anchor" #[120.0, 120.0],
    c "small_ppt" "boundary" #[1.0, 0.001],
    c "upper" "boundary" #[2000.0, 2000.0]]

def budykoRatioSpec : Spec where
  id := "water.budyko_fu_ratio"
  leanDecl := "EEMT.budykoRatio"
  inputs := #["phi", "omega"]
  outputs := #["F_omega"]
  exact := false
  eval := fun x => #[budykoRatio x[0]! x[1]!]
  cases := #[
    c "phi_zero" "anchor" #[0.0, 2.63],
    c "phi_tiny" "guard" #[0.000001, 2.63],
    c "phi_0_1" "interior" #[0.1, 2.63],
    c "phi_0_7" "interior" #[0.7, 2.63],
    c "phi_one" "anchor" #[1.0, 2.63],
    c "phi_one_docs_2_6" "regression" #[1.0, 2.6],
    c "phi_2" "interior" #[2.0, 2.63],
    c "phi_5" "interior" #[5.0, 2.63],
    c "phi_upper" "boundary" #[50.0, 2.63],
    c "omega_one" "anchor" #[0.7, 1.0],
    c "omega_upper" "boundary" #[0.7, 4.0]]

def aetBudykoSpec : Spec where
  id := "water.aet_budyko"
  leanDecl := "EEMT.aetBudyko"
  inputs := #["PPT_mm", "PET_mm"]
  outputs := #["AET_mm"]
  exact := false
  eval := fun x => #[aetBudyko x[0]! x[1]!]
  cases := #[
    c "both_zero" "boundary" #[0.0, 0.0],
    c "ppt_zero_guard" "guard" #[0.0, 100.0],
    c "ppt_tiny_positive" "guard" #[0.000001, 100.0],
    c "pet_zero" "anchor" #[100.0, 0.0],
    c "scenario_500_350" "regression" #[500.0, 350.0],
    c "equal_100" "anchor" #[100.0, 100.0],
    c "dry_50_150" "interior" #[50.0, 150.0],
    c "wet_150_50" "interior" #[150.0, 50.0],
    c "small_aridity" "interior" #[30.0, 1.0],
    c "upper" "boundary" #[2000.0, 2000.0]]

def aetGatedSpec : Spec where
  id := "water.aet_frozen_guard"
  leanDecl := "EEMT.aetGated"
  inputs := #["T_topo_degC", "AET_mm"]
  outputs := #["AET_zb_mm"]
  exact := true
  eval := fun x => #[aetGated x[0]! x[1]!]
  cases := #[
    c "lower" "boundary" #[-60.0, 50.0],
    c "below_zero" "guard" #[-0.001, 50.0],
    c "at_zero" "guard" #[0.0, 50.0],
    c "above_zero" "guard" #[0.001, 50.0],
    c "warm" "interior" #[15.0, 50.0],
    c "upper" "boundary" #[60.0, 2000.0]]

def peffBudykoSpec : Spec where
  id := "water.peff_budyko"
  leanDecl := "EEMT.peffBudyko"
  inputs := #["PPT_mm", "PET_mm"]
  outputs := #["P_eff_mm"]
  exact := false
  eval := fun x => #[peffBudyko x[0]! x[1]!]
  cases := #[
    c "both_zero" "boundary" #[0.0, 0.0],
    c "ppt_zero_guard" "guard" #[0.0, 100.0],
    c "ppt_tiny_positive" "guard" #[0.000001, 100.0],
    c "pet_zero" "anchor" #[500.0, 0.0],
    c "scenario_500_350" "regression" #[500.0, 350.0],
    c "equal_100" "interior" #[100.0, 100.0],
    c "dry_50_150" "interior" #[50.0, 150.0],
    c "upper" "boundary" #[2000.0, 2000.0]]

def peffTradSpec : Spec where
  id := "water.peff_trad"
  leanDecl := "EEMT.peffTrad"
  inputs := #["PPT_mm", "PET_mm"]
  outputs := #["P_eff_mm"]
  exact := true
  eval := fun x => #[peffTrad x[0]! x[1]!]
  cases := #[
    c "both_zero" "boundary" #[0.0, 0.0],
    c "sdr006_20_80" "regression" #[20.0, 80.0],
    c "wet_80_20" "interior" #[80.0, 20.0],
    c "below_branch" "guard" #[50.0, 50.001],
    c "at_branch" "guard" #[50.0, 50.0],
    c "above_branch" "guard" #[50.0, 49.999],
    c "upper" "boundary" #[2000.0, 2000.0]]

def scaSpec : Spec where
  id := "water.specific_catchment_area"
  leanDecl := "EEMT.specificCatchmentArea"
  inputs := #["n_cells", "cx_m", "cy_m", "w_m"]
  outputs := #["a_m"]
  exact := true
  eval := fun x => #[specificCatchmentArea x[0]! x[1]! x[2]! x[3]!]
  cases := #[
    c "single_cell_10m" "anchor" #[1.0, 10.0, 10.0, 10.0],
    c "hundred_cells_10m" "interior" #[100.0, 10.0, 10.0, 10.0],
    c "grass_sfd_contour" "regression" #[1.0, 10.0, 10.0, 4.142135623730951],
    c "large_catchment" "interior" #[12453.0, 10.0, 10.0, 10.0],
    c "lidar_0_5m" "interior" #[5.0, 0.5, 0.5, 0.5],
    c "upper" "boundary" #[10000000.0, 1000.0, 1000.0, 2000.0]]

def twiSpec : Spec where
  id := "water.twi"
  leanDecl := "EEMT.twi"
  inputs := #["a_m", "beta_rad"]
  outputs := #["lambda"]
  exact := false
  eval := fun x => #[twi x[0]! x[1]!]
  cases := #[
    c "a10_beta0_1" "interior" #[10.0, 0.1],
    c "a10_quarter_pi" "anchor" #[10.0, 0.7853981633974483],
    c "a1000_beta0_05" "interior" #[1000.0, 0.05],
    c "steep_small_negative" "interior" #[0.5, 1.5],
    c "lower_slope" "boundary" #[10.0, 0.001],
    c "upper_area" "boundary" #[10000000.0, 0.3],
    c "lower_area" "boundary" #[0.5, 0.3]]

def twiFlooredSpec : Spec where
  id := "water.twi_slope_floor"
  leanDecl := "EEMT.twiFloored"
  inputs := #["a_m", "beta_rad", "t_min"]
  outputs := #["lambda_f"]
  exact := false
  eval := fun x => #[twiFloored x[0]! x[1]! x[2]!]
  cases := #[
    c "flat_floor" "boundary" #[10.0, 0.0, 0.001],
    c "below_floor" "guard" #[10.0, 0.0009999, 0.001],
    c "above_floor" "guard" #[10.0, 0.001, 0.001],
    c "interior" "interior" #[10.0, 0.3, 0.001],
    c "steep" "boundary" #[100.0, 1.5, 0.001],
    c "tmin_small" "boundary" #[10.0, 0.00005, 0.0001],
    c "tmin_large" "boundary" #[10.0, 0.05, 0.1]]

def sagaSpec : Spec where
  id := "water.saga_wetness_index"
  leanDecl := "EEMT.sagaSuction"
  inputs := #["t_suction", "beta_rad"]
  outputs := #["s"]
  exact := false
  eval := fun x => #[sagaSuction x[0]! x[1]!]
  cases := #[
    c "flat" "anchor" #[10.0, 0.0],
    c "beta_0_01" "interior" #[10.0, 0.01],
    c "beta_0_1" "interior" #[10.0, 0.1],
    c "beta_upper" "boundary" #[10.0, 0.5],
    c "t_lower" "boundary" #[1.5, 0.5],
    c "t_upper" "boundary" #[20.0, 0.5]]

def mcwi5 (x : Array Float) : Array Float :=
  (mcwiAlpha [x[0]!, x[1]!, x[2]!, x[3]!, x[4]!]).toArray

def mcwiAlphaSpec : Spec where
  id := "water.mcwi_alpha"
  leanDecl := "EEMT.mcwiAlpha"
  inputs := #["lambda_1", "lambda_2", "lambda_3", "lambda_4", "lambda_5"]
  outputs := #["alpha_1", "alpha_2", "alpha_3", "alpha_4", "alpha_5"]
  exact := false
  eval := mcwi5
  cases := #[
    c "increasing" "interior" #[5.0, 6.0, 7.0, 8.0, 9.0],
    c "constant" "anchor" #[6.0, 6.0, 6.0, 6.0, 6.0],
    c "witness_1_1_4" "regression" #[1.0, 1.0, 4.0, 2.0, 2.0],
    c "mcn_producers" "interior" #[4.4, 5.0, 11.38, 7.3, 6.7],
    c "negative_clamped" "guard" #[-0.5, 3.0, 5.0, 7.0, 10.0],
    c "zero_cell" "guard" #[0.0, 3.0, 5.0, 7.0, 10.0],
    c "tiny_positive" "guard" #[0.000000001, 3.0, 5.0, 7.0, 10.0],
    c "bounds" "boundary" #[-5.0, 25.0, 25.0, 0.1, 12.0]]

def redistSpec : Spec where
  id := "water.redistributed_flux"
  leanDecl := "EEMT.redistributedFlux"
  inputs := #["alpha", "P_eff_mm"]
  outputs := #["F_mm"]
  exact := true
  eval := fun x => #[redistributedFlux x[0]! x[1]!]
  cases := #[
    c "alpha_one" "anchor" #[1.0, 100.0],
    c "witness_half_5" "regression" #[0.5, 5.0],
    c "witness_two_15" "regression" #[2.0, 15.0],
    c "alpha_zero" "boundary" #[0.0, 100.0],
    c "peff_zero" "boundary" #[0.4, 0.0],
    c "upper" "boundary" #[10.0, 2000.0]]

def mcwiDocsSpec : Spec where
  id := "water.mcwi_docs_scaled"
  leanDecl := "EEMT.mcwiDocs"
  inputs := #["lambda", "P_bar_mm", "lambda_bar"]
  outputs := #["MCWI_mm"]
  exact := true
  eval := fun x => #[mcwiDocs x[0]! x[1]! x[2]!]
  cases := #[
    c "at_mean" "anchor" #[6.0, 80.0, 6.0],
    c "wet_cell" "interior" #[9.0, 80.0, 6.0],
    c "dry_cell" "interior" #[3.0, 80.0, 6.0],
    c "negative_index" "boundary" #[-5.0, 80.0, 6.0],
    c "upper" "boundary" #[25.0, 2000.0, 25.0]]

def minmaxSpec : Spec where
  id := "water.redistribution_minmax"
  leanDecl := "EEMT.minmaxWeight"
  inputs := #["m", "m_min", "m_max", "c"]
  outputs := #["w"]
  exact := true
  eval := fun x => #[minmaxWeight x[0]! x[1]! x[2]! x[3]!]
  cases := #[
    c "min_cell_c1" "anchor" #[2.0, 2.0, 10.0, 1.0],
    c "max_cell_c1" "anchor" #[10.0, 2.0, 10.0, 1.0],
    c "mid_c1" "interior" #[6.0, 2.0, 10.0, 1.0],
    c "mid_c_half" "interior" #[6.0, 2.0, 10.0, 0.5],
    c "c_zero" "boundary" #[6.0, 2.0, 10.0, 0.0]]

def zhangSpec : Spec where
  id := "water.aet_zhang2001"
  leanDecl := "EEMT.zhang2001"
  inputs := #["phi", "w"]
  outputs := #["F_Z"]
  exact := true
  eval := fun x => #[zhang2001 x[0]! x[1]!]
  cases := #[
    c "phi_one_w_2_63" "regression" #[1.0, 2.63],
    c "phi_0_3_w_2_63" "regression" #[0.3, 2.63],
    c "near_energy_limit" "guard" #[0.6198, 2.63],
    c "forest_w2" "interior" #[1.0, 2.0],
    c "grass_w0_5" "interior" #[1.0, 0.5],
    c "lower_phi" "boundary" #[0.01, 2.63],
    c "upper_phi" "boundary" #[50.0, 2.63],
    c "w_zero" "boundary" #[1.0, 0.0]]

def rainFractionSpec : Spec where
  id := "water.rain_fraction"
  leanDecl := "EEMT.rainFraction"
  inputs := #["T_degC"]
  outputs := #["f_rain"]
  exact := true
  eval := fun x => #[rainFraction x[0]!]
  cases := #[
    c "lower" "boundary" #[-60.0],
    c "below_snow_threshold" "guard" #[-1.001],
    c "at_snow_threshold" "guard" #[-1.0],
    c "above_snow_threshold" "guard" #[-0.999],
    c "midpoint" "anchor" #[1.0],
    c "below_rain_threshold" "guard" #[2.999],
    c "at_rain_threshold" "guard" #[3.0],
    c "above_rain_threshold" "guard" #[3.001],
    c "upper" "boundary" #[60.0]]

def rainSnowSpec : Spec where
  id := "water.rain_snow_amounts"
  leanDecl := "EEMT.rainSnowAmounts"
  inputs := #["T_degC", "P_mm"]
  outputs := #["P_rain_mm", "P_snow_mm"]
  exact := true
  eval := fun x => let r := rainSnowAmounts x[0]! x[1]!; #[r.1, r.2]
  cases := #[
    c "cold" "guard" #[-1.0, 100.0],
    c "midpoint" "anchor" #[1.0, 100.0],
    c "ramp" "interior" #[0.3, 37.0],
    c "warm" "guard" #[3.0, 100.0],
    c "zero_p" "boundary" #[1.0, 0.0],
    c "upper" "boundary" #[60.0, 2000.0]]

def peffTopoVegSpec : Spec where
  id := "water.peff_topoveg"
  leanDecl := "EEMT.peffTopoVeg"
  inputs := #["PPT_mm", "AET_pm_mm"]
  outputs := #["P_eff_mm"]
  exact := true
  eval := fun x => #[peffTopoVeg x[0]! x[1]!]
  cases := #[
    c "both_zero" "boundary" #[0.0, 0.0],
    c "sdr052_20_50" "regression" #[20.0, 50.0],
    c "wet_50_20" "interior" #[50.0, 20.0],
    c "below_branch" "guard" #[50.0, 50.001],
    c "at_branch" "guard" #[50.0, 50.0],
    c "above_branch" "guard" #[50.0, 49.999],
    c "upper" "boundary" #[2000.0, 2000.0]]

def d8DropSpec : Spec where
  id := "water.flow_accumulation_d8_numpy"
  leanDecl := "EEMT.d8Drop"
  inputs := #["dz_m", "d", "c_m"]
  outputs := #["s"]
  exact := true
  eval := fun x => #[d8Drop x[0]! x[1]! x[2]!]
  cases := #[
    c "cardinal" "interior" #[1.0, 1.0, 10.0],
    c "diagonal_legacy_1_414" "regression" #[1.0, 1.414, 10.0],
    c "diagonal_sqrt2" "regression" #[1.0, 1.4142135623730951, 10.0],
    c "flat" "boundary" #[0.0, 1.0, 10.0],
    c "upper" "boundary" #[100.0, 1.5, 1000.0]]

def mfd3 (x : Array Float) : Array Float :=
  let all := [x[0]!, x[1]!, x[2]!]
  #[mfdFraction x[0]! all x[3]!, mfdFraction x[1]! all x[3]!, mfdFraction x[2]! all x[3]!]

def mfdSpec : Spec where
  id := "water.flow_routing_docs"
  leanDecl := "EEMT.mfdFraction"
  inputs := #["s_1", "s_2", "s_3", "p"]
  outputs := #["f_1", "f_2", "f_3"]
  exact := false
  eval := mfd3
  cases := #[
    c "docs_exponent" "interior" #[0.1, 0.2, 0.3, 1.1],
    c "equal_drops" "anchor" #[0.5, 0.5, 0.5, 1.1],
    c "one_dominant" "interior" #[0.1, 0.000001, 0.000001, 1.1],
    c "linear_p1" "anchor" #[1.0, 2.0, 3.0, 1.0],
    c "p_lower" "boundary" #[0.05, 0.07, 0.01, 0.5],
    c "p_upper" "boundary" #[0.05, 0.07, 10.0, 3.0]]

def bilinearSpec : Spec where
  id := "water.twi_taudem_opentopo"
  leanDecl := "EEMT.bilinear"
  inputs := #["fx", "fy", "l00", "l10", "l01", "l11"]
  outputs := #["lambda_warp"]
  exact := true
  eval := fun x => #[bilinear x[0]! x[1]! x[2]! x[3]! x[4]! x[5]!]
  cases := #[
    c "corner_00" "anchor" #[0.0, 0.0, 4.0, 6.0, 8.0, 10.0],
    c "corner_11" "anchor" #[1.0, 1.0, 4.0, 6.0, 8.0, 10.0],
    c "centre" "interior" #[0.5, 0.5, 4.0, 6.0, 8.0, 10.0],
    c "offset" "interior" #[0.25, 0.75, 4.0, 6.0, 8.0, 10.0],
    c "negative_values" "boundary" #[0.3, 0.6, -5.0, 25.0, 0.0, 12.0]]

def peffFixedSpec : Spec where
  id := "water.peff_fixed_fraction"
  leanDecl := "EEMT.peffFixedFraction"
  inputs := #["P_mm"]
  outputs := #["P_eff_mm"]
  exact := true
  eval := fun x => #[peffFixedFraction x[0]!]
  cases := #[
    c "zero" "boundary" #[0.0],
    c "notebook_lower" "interior" #[200.0],
    c "scenario_500" "regression" #[500.0],
    c "notebook_upper" "interior" #[2500.0],
    c "upper" "boundary" #[5000.0]]

def waterFamily : Family := { name := "water", specs := #[
  balanceSpec, aridityIndexSpec, budykoRatioSpec, aetBudykoSpec, aetGatedSpec, peffBudykoSpec,
  peffTradSpec, scaSpec, twiSpec, twiFlooredSpec, sagaSpec, mcwiAlphaSpec, redistSpec,
  mcwiDocsSpec, minmaxSpec, zhangSpec, rainFractionSpec, rainSnowSpec, peffTopoVegSpec,
  d8DropSpec, mfdSpec, bilinearSpec, peffFixedSpec] }

/-! ## Legacy test oracles (`water_legacy.json`) -/

def legacyPeffTradSpec : Spec where
  id := "water.peff_trad"
  leanDecl := "EEMT.Legacy.Reemt.peffTrad"
  inputs := #["PPT_mm", "PET_mm"]
  outputs := #["P_eff_mm"]
  exact := true
  eval := fun x => #[Legacy.Reemt.peffTrad x[0]! x[1]!]
  cases := #[
    c "sdr006_20_80" "regression" #[20.0, 80.0],
    c "wet_80_20" "interior" #[80.0, 20.0],
    c "at_branch" "guard" #[50.0, 50.0]]

def legacyPeffTopoVegSpec : Spec where
  id := "water.peff_topoveg"
  leanDecl := "EEMT.Legacy.Docs.peffTopoVeg"
  inputs := #["PPT_mm", "AET_pm_mm"]
  outputs := #["P_eff_mm"]
  exact := true
  eval := fun x => #[Legacy.Docs.peffTopoVeg x[0]! x[1]!]
  cases := #[
    c "sdr052_20_50" "regression" #[20.0, 50.0],
    c "wet_50_20" "interior" #[50.0, 20.0]]

def legacyPetRatioSpec : Spec where
  id := "water.aridity_index"
  leanDecl := "EEMT.Legacy.Python.petRatio"
  inputs := #["PPT_mm", "PET_mm"]
  outputs := #["pet_ratio"]
  exact := true
  eval := fun x => #[Legacy.Python.petRatio x[0]! x[1]!]
  cases := #[
    c "ppt_zero" "guard" #[0.0, 5.0],
    c "ppt_below_eps" "regression" #[0.00000000001, 1.0],
    c "ppt_at_eps" "guard" #[0.0000000001, 1.0],
    c "scenario_500_350" "interior" #[500.0, 350.0]]

def legacyAetPythonSpec : Spec where
  id := "water.aet_budyko"
  leanDecl := "EEMT.Legacy.Python.aetBudyko"
  inputs := #["PPT_mm", "PET_mm"]
  outputs := #["AET_mm"]
  exact := false
  eval := fun x => #[Legacy.Python.aetBudyko x[0]! x[1]!]
  cases := #[
    c "ppt_zero" "guard" #[0.0, 100.0],
    c "ppt_below_eps" "regression" #[0.00000000001, 1.0],
    c "scenario_500_350" "interior" #[500.0, 350.0],
    c "pet_zero" "anchor" #[100.0, 0.0]]

def legacyAetZbSpec : Spec where
  id := "water.aet_frozen_guard"
  leanDecl := "EEMT.Legacy.Reemt.aetZb"
  inputs := #["T_topo_degC", "PPT_mm", "PET_mm"]
  outputs := #["AET_zb_mm"]
  exact := false
  eval := fun x => #[Legacy.Reemt.aetZb x[0]! x[1]! x[2]!]
  cases := #[
    c "frozen" "guard" #[0.0, 500.0, 350.0],
    c "thawed" "guard" #[0.001, 500.0, 350.0],
    c "warm" "interior" #[15.0, 100.0, 100.0]]

def legacyMcwiReemtSpec : Spec where
  id := "water.mcwi_alpha"
  leanDecl := "EEMT.Legacy.Reemt.mcwiAlpha"
  inputs := #["lambda"]
  outputs := #["alpha"]
  exact := true
  eval := fun x => #[Legacy.Reemt.mcwiAlpha x[0]!]
  cases := #[
    c "small" "regression" #[0.5],
    c "typical" "regression" #[5.0],
    c "precompute_mean" "regression" #[11.38]]

def legacyMcwiMedianSpec : Spec where
  id := "water.mcwi_alpha"
  leanDecl := "EEMT.Legacy.Python.mcwiAlphaMedian"
  inputs := #["lambda", "median"]
  outputs := #["alpha"]
  exact := true
  eval := fun x => #[Legacy.Python.mcwiAlphaMedian x[0]! x[1]!]
  cases := #[
    c "witness_4_over_1" "regression" #[4.0, 1.0],
    c "at_median" "anchor" #[1.0, 1.0],
    c "median_zero_replaced" "guard" #[5.0, 0.0],
    c "negative_median" "guard" #[5.0, -2.0],
    c "typical" "interior" #[7.3, 6.7]]

def legacySmokeTwiSpec : Spec where
  id := "water.twi"
  leanDecl := "EEMT.Legacy.Smoke.twi"
  inputs := #["n_cells", "beta_rad"]
  outputs := #["lambda"]
  exact := false
  eval := fun x => #[Legacy.Smoke.twi x[0]! x[1]!]
  cases := #[
    c "single_cell_flat" "guard" #[1.0, 0.0],
    c "single_cell_0_1" "regression" #[1.0, 0.1],
    c "many_cells" "interior" #[86.0, 0.05],
    c "steep" "boundary" #[1.0, 1.5]]

def legacyPrecomputeTwiSpec : Spec where
  id := "water.twi"
  leanDecl := "EEMT.Legacy.Precompute.twi"
  inputs := #["n_cells", "beta_rad"]
  outputs := #["lambda"]
  exact := false
  eval := fun x => #[Legacy.Precompute.twi x[0]! x[1]!]
  cases := #[
    c "floor_active_0_05" "regression" #[1.0, 0.05],
    c "single_cell_0_1" "regression" #[1.0, 0.1],
    c "floor_inactive" "regression" #[100.0, 1.0],
    c "steep" "boundary" #[1.0, 1.5]]

def legacyAngleFloorSpec : Spec where
  id := "water.twi_slope_floor"
  leanDecl := "EEMT.Legacy.Docs.twiAngleFloor"
  inputs := #["a_m", "beta_rad"]
  outputs := #["lambda"]
  exact := false
  eval := fun x => #[Legacy.Docs.twiAngleFloor x[0]! x[1]!]
  cases := #[
    c "flat" "guard" #[10.0, 0.0],
    c "below_floor" "guard" #[10.0, 0.0009999],
    c "interior" "interior" #[10.0, 0.3]]

def legacyAreaSpec : Spec where
  id := "water.specific_catchment_area"
  leanDecl := "EEMT.Legacy.Smoke.area"
  inputs := #["n_cells", "c_m"]
  outputs := #["A_m2"]
  exact := true
  eval := fun x => #[Legacy.Smoke.area x[0]! x[1]!]
  cases := #[
    c "single_cell_10m" "regression" #[1.0, 10.0],
    c "hundred_cells_10m" "regression" #[100.0, 10.0]]

def legacyFGuardedSpec : Spec where
  id := "water.redistributed_flux"
  leanDecl := "EEMT.Legacy.Reemt.fGuarded"
  inputs := #["PPT_mm", "alpha", "P_eff_mm"]
  outputs := #["F_mm"]
  exact := true
  eval := fun x => #[Legacy.Reemt.fGuarded x[0]! x[1]! x[2]!]
  cases := #[
    c "ppt_zero" "guard" #[0.0, 1.0, 0.0],
    c "ppt_positive" "guard" #[0.001, 1.0, 0.001],
    c "typical" "interior" #[100.0, 1.2, 40.0]]

def waterLegacyFamily : Family := { name := "water_legacy", specs := #[
  legacyPeffTradSpec, legacyPeffTopoVegSpec, legacyPetRatioSpec, legacyAetPythonSpec,
  legacyAetZbSpec, legacyMcwiReemtSpec, legacyMcwiMedianSpec, legacySmokeTwiSpec,
  legacyPrecomputeTwiSpec, legacyAngleFloorSpec, legacyAreaSpec, legacyFGuardedSpec] }

end EEMT.RefVec
