-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.BiomassSupport
import EEMTKernel.BiomassSupportLegacy
import EEMTKernel.RefVec
/-!
# Reference-vector cases for the `biomass` and `support` families

Two files: `biomass-support.json` (canonical kernels) and `biomass-support_legacy.json` (legacy
code and documentation forms; test oracles only). Inputs, outputs, domain and tolerance come from
each row's `lean.refvec` (canonical) or `lean.legacy_refvec` (legacy) in the registry.

List kernels are exercised with a fixed number of elements (the kernel itself is generic in the
list length): 9 values for `biomass.hhv_mean` (the length of both HHV tables), 4 for
`biomass.landscape_energy_sum` and `support.daymet_monthly_cdo_monmean`, 3 pairs for
`support.validation_metrics`.
-/
namespace EEMT.RefVec
open EEMT.Support EEMT.Biomass

private def c (name cls : String) (xs : Array Float) : Case := { name, cls, inputs := xs }

/-- `biomass.jucker_agb`. Domain H in [0, 40] m, CD in [0, 15] m. -/
def juckerAgbSpec : Spec where
  id := "biomass.jucker_agb"
  leanDecl := "EEMT.Biomass.juckerAgb"
  inputs := #["H_m", "CD_m"]
  outputs := #["agb_kg"]
  exact := false
  eval := fun xs => #[juckerAgb xs[0]! xs[1]!]
  cases := #[
    c "zero_height" "boundary" #[0.0, 0.0],
    c "zero_crown_guard" "guard" #[10.0, 0.0],
    c "small_2m" "interior" #[2.0, 1.8189],
    c "census_mean_tree_sdr057" "regression" #[8.6, 4.3],
    c "tall_20m_sdr057" "regression" #[20.0, 7.24],
    c "tallest_32m" "interior" #[32.0, 9.6],
    c "upper_bound" "boundary" #[40.0, 15.0]
  ]

/-- `biomass.jucker_loglinear`. Domain alpha in [-5, 5], beta in [0, 3], x in [0.001, 10000]. -/
def logAllometrySpec : Spec where
  id := "biomass.jucker_loglinear"
  leanDecl := "EEMT.Biomass.logAllometry"
  inputs := #["alpha", "beta", "x_m2"]
  outputs := #["agb_kg_uncorrected"]
  exact := false
  eval := fun xs => #[logAllometry xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "unit_anchor" "anchor" #[0.0, 1.0, 1.0],
    c "gymnosperm_census_mean" "interior" #[-2.2164073967529934, 1.79, 36.98],
    c "gymnosperm_x1" "interior" #[-2.2164073967529934, 1.79, 1.0],
    c "small_x_boundary" "boundary" #[-2.2164073967529934, 1.79, 0.001],
    c "large_x_boundary" "boundary" #[-2.2164073967529934, 1.79, 10000.0],
    c "beta_zero" "interior" #[1.0, 0.0, 50.0]
  ]

/-- `biomass.backtransform_correction`. Domain sigma in [0, 2]. -/
def backtransformSpec : Spec where
  id := "biomass.backtransform_correction"
  leanDecl := "EEMT.Biomass.backtransformCF"
  inputs := #["sigma"]
  outputs := #["cf"]
  exact := false
  eval := fun xs => #[backtransformCF xs[0]!]
  cases := #[
    c "zero_anchor" "anchor" #[0.0],
    c "jucker_binned_0_204_sdr057" "regression" #[0.204],
    c "jucker_sigma_v_0_69" "interior" #[0.69],
    c "one" "interior" #[1.0],
    c "upper_bound" "boundary" #[2.0]
  ]

/-- `biomass.crown_diameter_from_height`. Domain H in [0, 40] m. -/
def crownDiameterSpec : Spec where
  id := "biomass.crown_diameter_from_height"
  leanDecl := "EEMT.Biomass.crownDiameterFromHeight"
  inputs := #["H_m"]
  outputs := #["CD_m"]
  exact := false
  eval := fun xs => #[crownDiameterFromHeight xs[0]!]
  cases := #[
    c "zero" "boundary" #[0.0],
    c "detection_floor_2m" "interior" #[2.0],
    c "census_mean_8_6m" "interior" #[8.6],
    c "tallest_32m_anchor" "anchor" #[32.0],
    c "upper_bound" "boundary" #[40.0]
  ]

/-- `biomass.hhv_mean` (kernel `listMean` on 9 values). Domain each value in [10, 30] MJ kg⁻¹. -/
def hhvMeanSpec : Spec where
  id := "biomass.hhv_mean"
  leanDecl := "EEMT.Support.listMean"
  inputs := #["hhv_1", "hhv_2", "hhv_3", "hhv_4", "hhv_5", "hhv_6", "hhv_7", "hhv_8", "hhv_9"]
  outputs := #["hhv_mean_mj_per_kg"]
  exact := false
  eval := fun xs => #[listMean xs.toList]
  cases := #[
    c "docs_table_sdr059" "regression"
      #[20.02, 20.42, 20.89, 21.05, 19.95, 20.08, 20.17, 20.30, 19.38],
    c "notebook_table" "interior"
      #[20.02, 20.37, 20.10, 19.85, 20.55, 20.54, 20.18, 20.32, 20.35],
    c "constant_20_25" "anchor"
      #[20.25, 20.25, 20.25, 20.25, 20.25, 20.25, 20.25, 20.25, 20.25],
    c "bounds" "boundary" #[10.0, 30.0, 10.0, 30.0, 10.0, 30.0, 10.0, 30.0, 10.0]
  ]

/-- `biomass.tree_energy`. Domain agb in [0, 100000] kg, hhv in [10, 30] MJ kg⁻¹. -/
def treeEnergySpec : Spec where
  id := "biomass.tree_energy"
  leanDecl := "EEMT.Biomass.treeEnergy"
  inputs := #["agb_kg", "hhv_mj_per_kg"]
  outputs := #["energy_mj"]
  exact := true
  eval := fun xs => #[treeEnergy xs[0]! xs[1]!]
  cases := #[
    c "zero_biomass" "boundary" #[0.0, 20.25],
    c "census_mean_tree" "interior" #[71.306, 20.25],
    c "hhv_docs_mean_anchor" "anchor" #[1.0, 20.25],
    c "large_tree" "interior" #[820.8, 20.2511],
    c "upper_bound" "boundary" #[100000.0, 30.0]
  ]

/-- `biomass.landscape_energy_sum` (kernel `listSum` on 4 values). Domain each in [0, 1e6] MJ. -/
def landscapeSumSpec : Spec where
  id := "biomass.landscape_energy_sum"
  leanDecl := "EEMT.Support.listSum"
  inputs := #["E_1", "E_2", "E_3", "E_4"]
  outputs := #["E_total_mj"]
  exact := false
  eval := fun xs => #[listSum xs.toList]
  cases := #[
    c "all_zero" "boundary" #[0.0, 0.0, 0.0, 0.0],
    c "four_trees" "interior" #[1444.0, 2297.11, 16621.2, 404.6],
    c "one_tree" "interior" #[0.0, 0.0, 2297.11, 0.0],
    c "upper_bound" "boundary" #[1000000.0, 1000000.0, 1000000.0, 1000000.0]
  ]

/-- `biomass.energy_density`. Domain E in [0, 1e16], A in [1e-6, 1e8] (any consistent units). -/
def energyDensitySpec : Spec where
  id := "biomass.energy_density"
  leanDecl := "EEMT.Biomass.energyDensity"
  inputs := #["E_total", "A"]
  outputs := #["e"]
  exact := true
  eval := fun xs => #[energyDensity xs[0]! xs[1]!]
  cases := #[
    c "zero_energy" "boundary" #[0.0, 2.6],
    c "docs_2_6_km2_sdr060" "regression" #[5.82e14, 2.6],
    c "detection_interior_km2_sdr060" "regression" #[5.822634e14, 12.817216],
    c "catchment_km2" "interior" #[8.1228e13, 1.78844],
    c "per_hectare" "interior" #[5.822634e8, 1281.7216],
    c "small_area" "boundary" #[1.0, 1e-6]
  ]

/-- `biomass.eemt_power_law`. Domain EEMT_TOPO in [0, 41] MJ m⁻² yr⁻¹ (the fitted range). -/
def powerLawSpec : Spec where
  id := "biomass.eemt_power_law"
  leanDecl := "EEMT.Biomass.biomassPowerLaw"
  inputs := #["eemt_topo_mj_m2_yr"]
  outputs := #["biomass_mg_ha"]
  exact := false
  eval := fun xs => #[biomassPowerLaw xs[0]!]
  cases := #[
    c "zero" "boundary" #[0.0],
    c "lowest_data_4" "interior" #[4.0],
    c "check_15" "anchor" #[15.0],
    c "check_25" "anchor" #[25.0],
    c "check_35" "anchor" #[35.0],
    c "upper_bound_41" "boundary" #[41.0]
  ]

/-- `biomass.soil_production_eemt`. Domain a in [0.001, 10], b in [0, 0.5], EEMT in [0, 200]. -/
def soilProductionSpec : Spec where
  id := "biomass.soil_production_eemt"
  leanDecl := "EEMT.Biomass.soilProductionMax"
  inputs := #["a", "b", "eemt_mj_m2_yr"]
  outputs := #["P0"]
  exact := false
  eval := fun xs => #[soilProductionMax xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "zero_eemt_anchor" "anchor" #[0.05, 0.02, 0.0],
    c "b_zero" "boundary" #[0.05, 0.0, 70.0],
    c "typical" "interior" #[0.05, 0.02, 30.0],
    c "regression_vs_docs_sign" "regression" #[0.05, 0.02, 70.0],
    c "upper_bound" "boundary" #[10.0, 0.5, 200.0]
  ]

/-- `biomass.regolith_depth_steady_state`. Domain H0 in [0.01, 10], P0 and U in [1e-6, 10]. -/
def regolithSpec : Spec where
  id := "biomass.regolith_depth_steady_state"
  leanDecl := "EEMT.Biomass.regolithDepthSteady"
  inputs := #["H0_m", "P0", "U"]
  outputs := #["H_S_m"]
  exact := false
  eval := fun xs => #[regolithDepthSteady xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "production_equals_uplift" "guard" #[0.5, 0.1, 0.1],
    c "production_just_above" "guard" #[0.5, 0.1000001, 0.1],
    c "production_just_below" "guard" #[0.5, 0.0999999, 0.1],
    c "e_times_uplift_anchor" "anchor" #[0.5, 0.2718281828459045, 0.1],
    c "lower_bounds" "boundary" #[0.01, 1e-6, 1e-6],
    c "deep" "interior" #[2.0, 10.0, 1e-6]
  ]

/-- `support.cz_exergy_balance`. Domain Λ in [-1000, 1000] W m⁻², T in [150, 400] K,
σ in [0, 10] W m⁻² K⁻¹. -/
def czExergySpec : Spec where
  id := "support.cz_exergy_balance"
  leanDecl := "EEMT.Support.czExergyBalance"
  inputs := #["lambda_w_m2", "T_K", "sigma_w_m2_K"]
  outputs := #["dphi_w_m2"]
  exact := true
  eval := fun xs => #[czExergyBalance xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "no_destruction" "boundary" #[100.0, 288.15, 0.0],
    c "steady_state_anchor" "anchor" #[288.0, 288.0, 1.0],
    c "storing" "interior" #[150.0, 290.0, 0.25],
    c "net_loss" "interior" #[10.0, 300.0, 0.5]
  ]

/-- `support.first_law`. Domain both rates in [-1e6, 1e6] W. -/
def firstLawSpec : Spec where
  id := "support.first_law"
  leanDecl := "EEMT.Support.firstLawRate"
  inputs := #["qdot_W", "wdot_W"]
  outputs := #["dUdt_W"]
  exact := true
  eval := fun xs => #[firstLawRate xs[0]! xs[1]!]
  cases := #[
    c "adiabatic" "interior" #[0.0, 25.0],
    c "heating" "interior" #[1000.0, 200.0],
    c "balanced_anchor" "anchor" #[50.0, 50.0]
  ]

/-- `support.second_law`. Domain Q̇ in [-1e6, 1e6] W, T in [1, 1000] K, σ in [0, 1000] W K⁻¹. -/
def secondLawSpec : Spec where
  id := "support.second_law"
  leanDecl := "EEMT.Support.entropyRate"
  inputs := #["qdot_W", "T_K", "sigma_W_K"]
  outputs := #["dSdt_W_K"]
  exact := true
  eval := fun xs => #[entropyRate xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "reversible" "boundary" #[300.0, 300.0, 0.0],
    c "cooling_with_production" "interior" #[-100.0, 290.0, 0.5],
    c "heating" "interior" #[1000.0, 288.15, 0.1]
  ]

/-- `support.exergy_definition`. Domain: U, U0 in [-1e9, 1e9] J; V, V0 in [0, 1000] m³; S, S0 in
[-1e7, 1e7] J K⁻¹; p0 in [0, 2e5] Pa; T0 in [1, 400] K. -/
def exergySpec : Spec where
  id := "support.exergy_definition"
  leanDecl := "EEMT.Support.exergy"
  inputs := #["U_J", "V_m3", "S_J_K", "U0_J", "V0_m3", "S0_J_K", "p0_Pa", "T0_K"]
  outputs := #["X_J"]
  exact := true
  eval := fun xs => #[exergy xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]!]
  cases := #[
    c "dead_state_anchor" "anchor" #[1000.0, 1.0, 5.0, 1000.0, 1.0, 5.0, 101325.0, 288.15],
    c "hot_body" "interior" #[2.0e6, 1.0, 6000.0, 1.0e6, 1.0, 2700.0, 101325.0, 288.15],
    c "constant_volume" "interior" #[5.0e5, 2.0, 1500.0, 4.0e5, 2.0, 1200.0, 101325.0, 300.0]
  ]

/-- `support.validation_metrics` (kernel `errRmse`; 3 observed/calculated pairs). Domain o in
[0.1, 500], c in [0, 500] MJ m⁻² yr⁻¹. -/
def validationSpec : Spec where
  id := "support.validation_metrics"
  leanDecl := "EEMT.Support.errRmse"
  inputs := #["o_1", "o_2", "o_3", "c_1", "c_2", "c_3"]
  outputs := #["rmse", "mae", "bias", "rrmse", "rbias"]
  exact := false
  eval := fun xs =>
    let o := [xs[0]!, xs[1]!, xs[2]!]
    let cc := [xs[3]!, xs[4]!, xs[5]!]
    #[errRmse o cc, errMae o cc, errBias o cc, errRelRmse o cc, errRelBias o cc]
  cases := #[
    c "perfect_anchor" "anchor" #[10.0, 20.0, 30.0, 10.0, 20.0, 30.0],
    c "constant_offset" "interior" #[10.0, 20.0, 30.0, 12.0, 22.0, 32.0],
    c "mixed_signs" "interior" #[10.0, 20.0, 30.0, 13.0, 18.0, 30.0],
    c "large_errors" "interior" #[0.1, 250.0, 500.0, 500.0, 0.0, 250.0]
  ]

/-- `support.ndvi`. Domain both reflectances in [0, 1]; (0, 0) is not emitted. -/
def ndviSpec : Spec where
  id := "support.ndvi"
  leanDecl := "EEMT.Support.ndvi"
  inputs := #["nir", "red"]
  outputs := #["ndvi"]
  exact := true
  eval := fun xs => #[ndvi xs[0]! xs[1]!]
  cases := #[
    c "vegetation" "interior" #[0.35, 0.05],
    c "bare_soil" "interior" #[0.25, 0.2],
    c "water" "interior" #[0.02, 0.05],
    c "equal_bands_zero" "anchor" #[0.3, 0.3],
    c "red_zero_upper" "boundary" #[0.4, 0.0],
    c "nir_zero_lower" "boundary" #[0.0, 0.4],
    c "sdr065_scaled_dn_8000_9000" "regression" #[0.02, 0.0475]
  ]

/-- `biomass.pixel_centre_georef`. Domain origin in [-1e7, 1e7] m, size in [-1000, 1000] m,
idx in [0, 100000]. -/
def pixelCentreSpec : Spec where
  id := "biomass.pixel_centre_georef"
  leanDecl := "EEMT.Biomass.pixelCentre"
  inputs := #["origin_m", "size_m", "idx"]
  outputs := #["centre_m"]
  exact := true
  eval := fun xs => #[pixelCentre xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "first_census_tree_x" "anchor" #[457358.125, 0.5, 4.0],
    c "first_census_tree_y" "anchor" #[4431077.0, -0.5, 4.0],
    c "last_column_centre_x" "anchor" #[457358.125, 0.5, 8675.0],
    c "first_pixel" "boundary" #[0.0, 10.0, 0.0],
    c "daymet_like" "interior" #[-4560750.0, 1000.0, 3982.0]
  ]

/-- `biomass.density_rasterisation` (kernel `cellEnergyDensityHa`). Domain sumE in [0, 1e7] MJ,
cell area in [1, 1e6] m². -/
def densityRasterSpec : Spec where
  id := "biomass.density_rasterisation"
  leanDecl := "EEMT.Biomass.cellEnergyDensityHa"
  inputs := #["sumE_mj", "cell_area_m2"]
  outputs := #["e_mj_per_ha"]
  exact := true
  eval := fun xs => #[cellEnergyDensityHa xs[0]! xs[1]!]
  cases := #[
    c "empty_cell" "boundary" #[0.0, 100.0],
    c "one_mean_tree_10m_cell" "interior" #[2297.11, 100.0],
    c "one_hectare_anchor" "anchor" #[1.0, 10000.0],
    c "dense_cell" "interior" #[45000.0, 100.0]
  ]

/-- `support.npp_definition`. Domain GPP and PR in [0, 1e-6] kg m⁻² s⁻¹. -/
def nppDefinitionSpec : Spec where
  id := "support.npp_definition"
  leanDecl := "EEMT.Support.nppDefinition"
  inputs := #["gpp_kg_m2_s", "pr_kg_m2_s"]
  outputs := #["npp_kg_m2_s"]
  exact := true
  eval := fun xs => #[nppDefinition xs[0]! xs[1]!]
  cases := #[
    c "half_respired" "interior" #[4.0e-8, 2.0e-8],
    c "no_respiration" "boundary" #[3.0e-8, 0.0],
    c "zero_npp_anchor" "anchor" #[2.5e-8, 2.5e-8]
  ]

/-- `support.exergy_balance_eq7`. Domain χ_FLOW in [-1000, 1000], χ_DESTROYED in [0, 1000]
W m⁻². -/
def exergyEq7Spec : Spec where
  id := "support.exergy_balance_eq7"
  leanDecl := "EEMT.Support.exergyStoredRate"
  inputs := #["chi_flow_w_m2", "chi_destroyed_w_m2"]
  outputs := #["dchi_stored_w_m2"]
  exact := true
  eval := fun xs => #[exergyStoredRate xs[0]! xs[1]!]
  cases := #[
    c "steady_state_anchor" "anchor" #[120.0, 120.0],
    c "no_destruction" "boundary" #[120.0, 0.0],
    c "storing" "interior" #[120.0, 80.5]
  ]

/-- `support.sensitivity_index`. Domain E_high, E_low in [0, 1000], E_base in [1, 1000],
p_high, p_low in [-1000, 1000], p_base in [0.1, 1000]; cases keep p_high ≠ p_low. -/
def sensitivitySpec : Spec where
  id := "support.sensitivity_index"
  leanDecl := "EEMT.Support.sensitivityIndex"
  inputs := #["E_high", "E_low", "E_base", "p_high", "p_low", "p_base"]
  outputs := #["S_p"]
  exact := true
  eval := fun xs => #[sensitivityIndex xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]!]
  cases := #[
    c "linear_anchor" "anchor" #[33.0, 27.0, 30.0, 11.0, 9.0, 10.0],
    c "insensitive" "interior" #[30.0, 30.0, 30.0, 11.0, 9.0, 10.0],
    c "square_law_pm10pct" "interior" #[36.3, 24.3, 30.0, 11.0, 9.0, 10.0],
    c "negative_response" "interior" #[25.0, 35.0, 30.0, 1.1, 0.9, 1.0]
  ]

/-- `support.outlier_3sigma`. Domain x and mean in [-1000, 1000], sd in [0, 1000]. -/
def outlierSpec : Spec where
  id := "support.outlier_3sigma"
  leanDecl := "EEMT.Support.outlierFlag"
  inputs := #["x", "mean", "sd"]
  outputs := #["flag"]
  exact := true
  eval := fun xs => #[outlierFlag xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "at_mean" "interior" #[50.0, 50.0, 10.0],
    c "exactly_3sd_not_flagged" "guard" #[80.0, 50.0, 10.0],
    c "just_above_3sd" "guard" #[80.000001, 50.0, 10.0],
    c "just_below_3sd" "guard" #[79.999999, 50.0, 10.0],
    c "below_mean_flagged" "interior" #[10.0, 50.0, 10.0],
    c "zero_sd_any_difference" "boundary" #[50.5, 50.0, 0.0]
  ]

/-- `support.aspect_sector_masks` (kernel `northSector`; outputs north and south masks). Domain
aspect in [0, 360] degrees clockwise from north. -/
def aspectSectorSpec : Spec where
  id := "support.aspect_sector_masks"
  leanDecl := "EEMT.Support.northSector"
  inputs := #["aspect_deg"]
  outputs := #["north", "south"]
  exact := true
  eval := fun xs => #[northSector xs[0]!, southSector xs[0]!]
  cases := #[
    c "north_0" "boundary" #[0.0],
    c "edge_45_in" "guard" #[45.0],
    c "edge_45_out" "guard" #[45.000001],
    c "east_90" "interior" #[90.0],
    c "edge_135_out" "guard" #[134.999999],
    c "edge_135_in" "guard" #[135.0],
    c "south_180" "interior" #[180.0],
    c "edge_225_in" "guard" #[225.0],
    c "edge_225_out" "guard" #[225.000001],
    c "west_270" "interior" #[270.0],
    c "edge_315_out" "guard" #[314.999999],
    c "edge_315_in" "guard" #[315.0],
    c "upper_360" "boundary" #[360.0]
  ]

/-- `support.daymet_monthly_cdo_monmean` (kernel `monthlyTotal`, 4 daily values standing in for a
month). Domain prcp in [0, 500] mm d⁻¹. -/
def monthlyTotalSpec : Spec where
  id := "support.daymet_monthly_cdo_monmean"
  leanDecl := "EEMT.Support.monthlyTotal"
  inputs := #["prcp_d1", "prcp_d2", "prcp_d3", "prcp_d4"]
  outputs := #["prcp_total_mm"]
  exact := false
  eval := fun xs => #[monthlyTotal xs.toList]
  cases := #[
    c "dry_anchor" "anchor" #[0.0, 0.0, 0.0, 0.0],
    c "one_storm_sdr065" "regression" #[0.0, 12.5, 0.0, 0.0],
    c "showers" "interior" #[1.2, 0.0, 3.4, 0.7],
    c "upper_bound" "boundary" #[500.0, 500.0, 500.0, 500.0]
  ]

def biomassSupportFamily : Family := { name := "biomass-support", specs := #[
  juckerAgbSpec, logAllometrySpec, backtransformSpec, crownDiameterSpec, hhvMeanSpec,
  treeEnergySpec, landscapeSumSpec, energyDensitySpec, powerLawSpec, soilProductionSpec,
  regolithSpec, czExergySpec, firstLawSpec, secondLawSpec, exergySpec, validationSpec, ndviSpec,
  pixelCentreSpec, densityRasterSpec, nppDefinitionSpec, exergyEq7Spec, sensitivitySpec,
  outlierSpec, aspectSectorSpec, monthlyTotalSpec] }

/-! ## Legacy forms (test oracles) -/

/-- notebooks/energetics.ipynb cell 13 line 24 with bias_correction = 1.02 (SDR-057). -/
def juckerAgbLegacySpec : Spec where
  id := "biomass.jucker_agb"
  leanDecl := "EEMT.Legacy.Biomass.juckerAgb"
  inputs := #["H_m", "CD_m"]
  outputs := #["agb_kg"]
  exact := false
  eval := fun xs => #[Legacy.Biomass.juckerAgb xs[0]! xs[1]!]
  cases := #[
    c "zero_crown_guard" "guard" #[10.0, 0.0],
    c "census_mean_tree_sdr057" "regression" #[8.6, 4.3],
    c "tall_20m_sdr057" "regression" #[20.0, 7.24],
    c "tallest_32m" "interior" #[32.0, 9.6]
  ]

/-- docs/algorithms/eemt-calculations.md:430-434 (`0.05 * exp(-0.02 * eemt)`; SDR-024). -/
def soilProductionLegacySpec : Spec where
  id := "biomass.soil_production_eemt"
  leanDecl := "EEMT.Legacy.Biomass.soilProductionDocs"
  inputs := #["eemt_mj_m2_yr"]
  outputs := #["P0"]
  exact := false
  eval := fun xs => #[Legacy.Biomass.soilProductionDocs xs[0]!]
  cases := #[
    c "zero_eemt" "anchor" #[0.0],
    c "typical" "interior" #[30.0],
    c "regression_vs_canonical_sign" "regression" #[70.0],
    c "upper_bound" "boundary" #[200.0]
  ]

/-- docs/data-sources/index.md:473 on unsigned 16-bit digital numbers (SDR-065). -/
def ndviLegacySpec : Spec where
  id := "support.ndvi"
  leanDecl := "EEMT.Legacy.Support.ndviUint16"
  inputs := #["nir_dn", "red_dn"]
  outputs := #["ndvi"]
  exact := true
  eval := fun xs => #[Legacy.Support.ndviUint16 xs[0]! xs[1]!]
  cases := #[
    c "nir_above_red_no_wrap" "interior" #[20000.0, 9000.0],
    c "witness_8000_9000_sdr065" "regression" #[8000.0, 9000.0],
    c "wrap_with_red_above_32768" "guard" #[100.0, 32769.0],
    c "wrap_with_red_32767" "guard" #[100.0, 32767.0],
    c "sum_wraps_above_65535" "guard" #[40000.0, 30000.0]
  ]

/-- docs/data-sources/index.md:560-569 `cdo -monmean` applied to precipitation (SDR-065). -/
def monthlyMeanLegacySpec : Spec where
  id := "support.daymet_monthly_cdo_monmean"
  leanDecl := "EEMT.Legacy.Support.cdoMonmean"
  inputs := #["prcp_d1", "prcp_d2", "prcp_d3", "prcp_d4"]
  outputs := #["prcp_monmean_mm_per_day"]
  exact := false
  eval := fun xs => #[Legacy.Support.cdoMonmean xs.toList]
  cases := #[
    c "dry_anchor" "anchor" #[0.0, 0.0, 0.0, 0.0],
    c "one_storm_sdr065" "regression" #[0.0, 12.5, 0.0, 0.0],
    c "showers" "interior" #[1.2, 0.0, 3.4, 0.7]
  ]

def biomassSupportLegacyFamily : Family := { name := "biomass-support_legacy", specs := #[
  juckerAgbLegacySpec, soilProductionLegacySpec, ndviLegacySpec, monthlyMeanLegacySpec] }

end EEMT.RefVec
