-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Pet
import EEMTKernel.PetLegacy
import EEMTKernel.RefVec
/-!
Reference-vector cases for the `pet` family (`equations/refvec/pet.json`) and the legacy
transcriptions (`equations/refvec/pet_legacy.json`).

Case classes: `interior` (typical values), `boundary` (registry domain end points), `guard`
(below, at and above a branch threshold), `anchor` (a value proved in Lean), `regression` (a
point that discriminates an approved decision from the legacy form). Every input lies inside the
row's `lean.refvec.domain` (or the `lean.legacy_refvec` entry's domain); `lake exe refvec` checks
this. Branch thresholds use binary-exact inputs so that "at" is exactly at the threshold.
-/
namespace EEMT.RefVec

private def c (name cls : String) (xs : Array Float) : Case := { name, cls, inputs := xs }

/-- `pet.hamon_1963`. Inputs D [h], ρ_sat [g m⁻³], K_PEC [1]. -/
def hamon1963Spec : Spec where
  id := "pet.hamon_1963"
  leanDecl := "EEMT.hamon1963"
  inputs := #["D_h", "rho_sat_g_m3", "K_PEC"]
  outputs := #["pet_mm_day"]
  exact := true
  eval := fun xs => #[hamon1963 xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "zero_daylight" "anchor" #[0.0, 17.3, 1.0],
    c "anchor_12h_K1" "anchor" #[12.0, 17.3, 1.0],
    c "lu2005_K1_2" "interior" #[12.0, 17.3, 1.2],
    c "summer_14h" "interior" #[14.0, 30.4, 1.0],
    c "polar_day_24h" "boundary" #[24.0, 9.4, 1.0],
    c "winter_9h_cold" "interior" #[9.5, 4.85, 1.0],
    c "upper_corner" "boundary" #[24.0, 150.0, 2.0]
  ]

/-- `pet.hamon_daily` (legacy linear form). Inputs D [h], e_s [kPa], T [°C]. -/
def hamonDailySpec : Spec where
  id := "pet.hamon_daily"
  leanDecl := "EEMT.hamonDaily"
  inputs := #["D_h", "e_s_kPa", "T_degC"]
  outputs := #["pet_mm_day"]
  exact := true
  eval := fun xs => #[hamonDaily xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "typical_12h_20C" "interior" #[12.0, 2.3383, 20.0],
    c "summer_14h_25C" "interior" #[14.0, 3.1686, 25.0],
    c "winter_10h_5C" "interior" #[10.0, 0.8726, 5.0],
    c "es_zero_guard" "guard" #[12.0, 0.0, 10.0],
    c "es_tiny_positive" "guard" #[12.0, 1.0e-9, 10.0],
    c "zero_daylight" "anchor" #[0.0, 2.3383, 20.0],
    c "max_daylight_hot" "boundary" #[24.0, 19.9, 60.0],
    c "freezing_T_es_positive" "interior" #[10.0, 0.4, -5.0],
    c "cold_end" "boundary" #[8.0, 0.02, -60.0]
  ]

/-- `pet.hamon_1961_haith_shoemaker` (SDR-007 B). Second output: `petHamon` (SDR-068 A). -/
def hamonHaithShoemakerSpec : Spec where
  id := "pet.hamon_1961_haith_shoemaker"
  leanDecl := "EEMT.hamonHaithShoemaker"
  inputs := #["H_h", "e_s_kPa", "T_degC"]
  outputs := #["pet_mm_day", "pet_sdr068_mm_day"]
  exact := true
  eval := fun xs => #[hamonHaithShoemaker xs[0]! xs[1]! xs[2]!, petHamon xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "typical_12h_20C" "regression" #[12.0, 2.3383, 20.0],
    c "summer_14h_25C" "interior" #[14.0, 3.1686, 25.0],
    c "crossover_14_19h" "interior" #[14.190476190476, 2.3383, 20.0],
    c "winter_10h_5C" "interior" #[10.0, 0.8726, 5.0],
    c "freeze_below" "guard" #[10.0, 0.6, -0.5],
    c "freeze_at_zero" "guard" #[10.0, 0.6108, 0.0],
    c "freeze_above" "guard" #[10.0, 0.63, 0.5],
    c "freeze_tiny_above" "guard" #[10.0, 0.6108, 1.0e-6],
    c "frozen_m20C" "interior" #[9.0, 0.125, -20.0],
    c "zero_daylight" "anchor" #[0.0, 2.3383, 20.0],
    c "max_daylight_hot" "boundary" #[24.0, 19.9, 60.0],
    c "cold_end" "boundary" #[8.0, 0.02, -60.0]
  ]

/-- `pet.hamon_period`. Inputs n [day], daily PET [mm day⁻¹]. -/
def hamonPeriodSpec : Spec where
  id := "pet.hamon_period"
  leanDecl := "EEMT.hamonPeriod"
  inputs := #["n_days", "pet_mm_day"]
  outputs := #["pet_mm_period"]
  exact := true
  eval := fun xs => #[hamonPeriod xs[0]! xs[1]!]
  cases := #[
    c "one_day_anchor" "anchor" #[1.0, 2.412],
    c "february" "interior" #[28.0, 1.1],
    c "leap_february" "interior" #[29.0, 1.1],
    c "april" "interior" #[30.0, 3.7],
    c "july_sdr007" "regression" #[31.0, 5.2],
    c "zero_pet" "boundary" #[31.0, 0.0],
    c "upper_corner" "boundary" #[366.0, 30.0]
  ]

/-- `pet.aero_resistance_open_water` (SDR-008b A). Inputs z_m, z_0 [m], U_z [m s⁻¹]. -/
def aeroResistanceOpenWaterSpec : Spec where
  id := "pet.aero_resistance_open_water"
  leanDecl := "EEMT.aeroResistanceOpenWater"
  inputs := #["z_m_m", "z_0_m", "U_z_m_s"]
  outputs := #["r_a_s_m"]
  exact := false
  eval := fun xs => #[aeroResistanceOpenWater xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "published_U5_sdr008b" "regression" #[2.0, 0.00137, 5.0],
    c "calm_U0" "boundary" #[2.0, 0.00137, 0.0],
    c "fig_s1_low_3_9" "interior" #[2.0, 0.00137, 3.9],
    c "fig_s1_high_6_2" "interior" #[2.0, 0.00137, 6.2],
    c "fao_default_U2" "interior" #[2.0, 0.00137, 2.0],
    c "storm_U30" "boundary" #[2.0, 0.00137, 30.0],
    c "zm_10m" "interior" #[10.0, 0.00137, 5.0],
    c "rough_z0_0_1" "interior" #[2.0, 0.1, 5.0]
  ]

/-- `pet.net_shortwave_radiation`. Inputs S [MJ m⁻² per period], albedo [1]. -/
def netShortwaveSpec : Spec where
  id := "pet.net_shortwave_radiation"
  leanDecl := "EEMT.netShortwave"
  inputs := #["S_MJ_m2", "albedo"]
  outputs := #["R_ns_MJ_m2"]
  exact := true
  eval := fun xs => #[netShortwave xs[0]! xs[1]!]
  cases := #[
    c "legacy_proxy_albedo0" "anchor" #[650.0, 0.0],
    c "conifer_0_1" "regression" #[650.0, 0.1],
    c "grass_0_23" "interior" #[650.0, 0.23],
    c "winter_north" "interior" #[120.0, 0.15],
    c "white_albedo1" "boundary" #[650.0, 1.0],
    c "zero_S" "boundary" #[0.0, 0.2],
    c "max_S" "boundary" #[1000.0, 0.2]
  ]

/-- `pet.net_longwave_fao56`. Inputs T_max,K, T_min,K [K], e_a [kPa], R_s/R_so [1]. The cases
above 1 must equal `clear_sky_P1` (FAO-56 limits the ratio to at most 1). -/
def netLongwaveFaoSpec : Spec where
  id := "pet.net_longwave_fao56"
  leanDecl := "EEMT.netLongwaveFao"
  inputs := #["T_max_K", "T_min_K", "e_a_kPa", "Rs_Rso"]
  outputs := #["R_nl_MJ_m2_day"]
  exact := false
  eval := fun xs => #[netLongwaveFao xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[
    c "fao56_example11" "interior" #[298.36, 292.16, 2.1, 0.8],
    c "clear_sky_P1" "anchor" #[303.16, 285.16, 1.2, 1.0],
    c "ratio_1_25_limited" "guard" #[303.16, 285.16, 1.2, 1.25],
    c "ratio_1_5_limited" "boundary" #[303.16, 285.16, 1.2, 1.5],
    c "clear_sky_P3" "interior" #[291.16, 276.16, 0.7, 1.0],
    c "dry_ea0" "boundary" #[303.16, 285.16, 0.0, 1.0],
    c "overcast_0_25" "boundary" #[288.16, 280.16, 1.0, 0.25],
    c "humid_6kPa" "boundary" #[313.16, 303.16, 6.0, 1.0],
    c "cold_233K" "boundary" #[243.16, 233.16, 0.05, 1.0]
  ]

/-- `pet.net_radiation` (SDR-008h S). Inputs S [MJ m⁻²], albedo, L_n [MJ m⁻², signed]. -/
def netRadiationSpec : Spec where
  id := "pet.net_radiation"
  leanDecl := "EEMT.netRadiation"
  inputs := #["S_MJ_m2", "albedo", "L_n_MJ_m2"]
  outputs := #["R_n_MJ_m2"]
  exact := true
  eval := fun xs => #[netRadiation xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "summer_month" "interior" #[650.0, 0.1, -200.0],
    c "legacy_proxy" "anchor" #[650.0, 0.0, 0.0],
    c "clamp_witness" "regression" #[1.0, 0.2, -2.0],
    c "north_winter_negative" "interior" #[120.0, 0.15, -250.0],
    c "branch_below" "guard" #[10.0, 0.25, -7.75],
    c "branch_at_zero" "guard" #[10.0, 0.25, -7.5],
    c "branch_above" "guard" #[10.0, 0.25, -7.25],
    c "zero_all" "boundary" #[0.0, 0.0, 0.0],
    c "max_S_min_L" "boundary" #[1000.0, 1.0, -500.0]
  ]

/-- `pet.soil_heat_flux_monthly` (FAO-56 Eq. 43 and Eq. 44). Inputs T_{i+1}, T_i, T_{i-1} [°C];
outputs Eq. 43 (uses T_{i+1}, T_{i-1}) and Eq. 44 (uses T_i, T_{i-1}). -/
def soilHeatFluxMonthlySpec : Spec where
  id := "pet.soil_heat_flux_monthly"
  leanDecl := "EEMT.soilHeatFluxMonthly"
  inputs := #["T_next_degC", "T_i_degC", "T_prev_degC"]
  outputs := #["G_eq43_MJ_m2_day", "G_eq44_MJ_m2_day"]
  exact := true
  eval := fun xs => #[soilHeatFluxMonthly xs[0]! xs[2]!, soilHeatFluxMonthlyBackward xs[1]! xs[2]!]
  cases := #[
    c "spring_12_17_22" "interior" #[22.0, 17.0, 12.0],
    c "autumn" "interior" #[8.0, 13.5, 19.0],
    c "zero_difference" "anchor" #[15.0, 15.0, 15.0],
    c "linear_series" "anchor" #[6.0, 4.0, 2.0],
    c "range_ends" "boundary" #[60.0, 0.0, -60.0]
  ]

/-- `pet.equilibrium_evaporation`. Inputs Δ, γ [kPa K⁻¹], R_n - G [J m⁻² per period]. -/
def equilibriumEvaporationSpec : Spec where
  id := "pet.equilibrium_evaporation"
  leanDecl := "EEMT.equilibriumEvaporation"
  inputs := #["Delta_kPa_K", "gamma_kPa_K", "RnG_J_m2"]
  outputs := #["E_eq_kg_m2"]
  exact := true
  eval := fun xs => #[equilibriumEvaporation xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "summer_month_P1" "regression" #[0.189, 0.0608, 4.5e8],
    c "winter_month_P3" "interior" #[0.061, 0.0498, 1.2e8],
    c "daily_20C" "interior" #[0.1447, 0.0665, 1.5e7],
    c "zero_radiation" "anchor" #[0.189, 0.0608, 0.0],
    c "zero_slope" "anchor" #[0.0, 0.0608, 4.5e8],
    c "max_inputs" "boundary" #[1.0, 0.08, 2.0e9]
  ]

/-- `pet.penman_aerodynamic_term`. Inputs ρ_a [kg m⁻³], VPD [kPa], τ [s], r_a [s m⁻¹],
Δ, γ [kPa K⁻¹]. -/
def penmanAerodynamicTermSpec : Spec where
  id := "pet.penman_aerodynamic_term"
  leanDecl := "EEMT.penmanAerodynamicTerm"
  inputs := #["rho_a_kg_m3", "vpd_kPa", "tau_s", "r_a_s_m", "Delta_kPa_K", "gamma_kPa_K"]
  outputs := #["E_a_kg_m2"]
  exact := true
  eval := fun xs => #[penmanAerodynamicTerm xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]!]
  cases := #[
    c "july_P1_31d" "regression" #[1.05, 2.4, 2678400.0, 68.09, 0.189, 0.0608],
    c "january_P3_31d" "interior" #[0.95, 0.35, 2678400.0, 68.09, 0.061, 0.0498],
    c "one_day" "interior" #[1.2, 1.0, 86400.0, 68.09, 0.1447, 0.0665],
    c "saturated_vpd0" "anchor" #[1.05, 0.0, 2678400.0, 68.09, 0.189, 0.0608],
    c "zero_period" "anchor" #[1.05, 2.4, 0.0, 68.09, 0.189, 0.0608],
    c "high_resistance" "boundary" #[1.5, 10.0, 2678400.0, 1000.0, 1.0, 0.08],
    c "low_resistance" "boundary" #[0.5, 10.0, 2678400.0, 1.0, 0.0, 0.03]
  ]

/-- `pet.penman_combination` (SDR-008 A). Second output: `petPenman` (SDR-068 A) with the
step's mean temperature T [°C] as the last input. -/
def penmanCombinationSpec : Spec where
  id := "pet.penman_combination"
  leanDecl := "EEMT.penmanCombination"
  inputs := #["Delta_kPa_K", "gamma_kPa_K", "RnG_J_m2", "rho_a_kg_m3", "vpd_kPa", "tau_s",
    "r_a_s_m", "T_mean_degC"]
  outputs := #["pet_kg_m2", "pet_sdr068_kg_m2"]
  exact := true
  eval := fun xs =>
    #[penmanCombination xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!,
      petPenman xs[7]! xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    c "july_P1" "regression" #[0.189, 0.0608, 4.5e8, 1.05, 2.4, 2678400.0, 68.09, 25.5],
    c "january_P3" "interior" #[0.061, 0.0498, 1.2e8, 0.95, 0.35, 2678400.0, 68.09, 1.5],
    c "daily_20C" "interior" #[0.1447, 0.0665, 1.5e7, 1.2, 1.0, 86400.0, 68.09, 20.0],
    c "freeze_below" "guard" #[0.045, 0.06, 1.0e8, 1.25, 0.2, 2678400.0, 68.09, -0.5],
    c "freeze_at_zero" "guard" #[0.045, 0.06, 1.0e8, 1.25, 0.2, 2678400.0, 68.09, 0.0],
    c "freeze_above" "guard" #[0.045, 0.06, 1.0e8, 1.25, 0.2, 2678400.0, 68.09, 0.5],
    c "saturated_vpd0" "anchor" #[0.189, 0.0608, 4.5e8, 1.05, 0.0, 2678400.0, 68.09, 25.5],
    c "zero_radiation" "interior" #[0.189, 0.0608, 0.0, 1.05, 2.4, 2678400.0, 68.09, 25.5],
    c "cold_end" "boundary" #[0.003, 0.03, 0.0, 1.5, 0.0, 86400.0, 1000.0, -60.0]
  ]

/-- `pet.penman_open_water_shuttleworth` (SDR-008 option B, not adopted). Inputs Δ, γ [kPa K⁻¹],
R [mm day⁻¹], U₂ [m s⁻¹], D [kPa]. -/
def penmanOpenWaterSpec : Spec where
  id := "pet.penman_open_water_shuttleworth"
  leanDecl := "EEMT.penmanOpenWater"
  inputs := #["Delta_kPa_K", "gamma_kPa_K", "R_mm_day", "U_2_m_s", "D_kPa"]
  outputs := #["E_p_mm_day"]
  exact := true
  eval := fun xs => #[penmanOpenWater xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    c "typical_20C" "interior" #[0.1447, 0.0665, 6.1, 2.0, 1.0],
    c "dry_windy" "interior" #[0.189, 0.0608, 8.0, 5.0, 2.4],
    c "saturated_D0" "anchor" #[0.1447, 0.0665, 6.1, 2.0, 0.0],
    c "calm_U0" "boundary" #[0.1447, 0.0665, 6.1, 0.0, 1.0],
    c "max_inputs" "boundary" #[1.0, 0.08, 30.0, 30.0, 10.0]
  ]

/-- `pet.priestley_taylor`. Inputs α [1], Δ, γ [kPa K⁻¹], A [MJ m⁻² day⁻¹]. -/
def priestleyTaylorSpec : Spec where
  id := "pet.priestley_taylor"
  leanDecl := "EEMT.priestleyTaylor"
  inputs := #["alpha_PT", "Delta_kPa_K", "gamma_kPa_K", "A_MJ_m2_day"]
  outputs := #["pet_mm_day"]
  exact := true
  eval := fun xs => #[priestleyTaylor xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[
    c "sea_level_20C" "interior" #[1.26, 0.1447, 0.0665, 15.0],
    c "docs_gamma_0_665" "regression" #[1.26, 0.1447, 0.665, 15.0],
    c "alpha_one" "interior" #[1.0, 0.1447, 0.0665, 15.0],
    c "zero_energy" "anchor" #[1.26, 0.1447, 0.0665, 0.0],
    c "max_inputs" "boundary" #[2.0, 1.0, 0.7, 40.0]
  ]

/-- `pet.penman_monteith` (experimental, SDR-050). Inputs Δ, γ [kPa K⁻¹], A [W m⁻²],
ρ_a [kg m⁻³], VPD [kPa], r_a, r_s [s m⁻¹]. -/
def penmanMonteithSpec : Spec where
  id := "pet.penman_monteith"
  leanDecl := "EEMT.penmanMonteith"
  inputs := #["Delta_kPa_K", "gamma_kPa_K", "A_W_m2", "rho_a_kg_m3", "vpd_kPa", "r_a_s_m",
    "r_s_s_m"]
  outputs := #["lambda_ET_W_m2"]
  exact := true
  eval := fun xs => #[penmanMonteith xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    c "grass_reference" "interior" #[0.1447, 0.0665, 150.0, 1.2, 1.0, 104.0, 70.0],
    c "conifer_rs45" "interior" #[0.122, 0.0608, 180.0, 1.0, 1.5, 15.0, 45.0],
    c "pan_rs0" "anchor" #[0.1447, 0.0665, 150.0, 1.2, 1.0, 104.0, 0.0],
    c "closed_stomata" "boundary" #[0.1447, 0.0665, 150.0, 1.2, 1.0, 104.0, 5000.0],
    c "zero_energy_vpd" "anchor" #[0.1447, 0.0665, 0.0, 1.2, 0.0, 104.0, 70.0]
  ]

/-- `pet.fao56_reference_et0`. Inputs Δ, γ [kPa °C⁻¹], R_n - G [MJ m⁻² day⁻¹], T [°C],
u₂ [m s⁻¹], VPD [kPa]. -/
def fao56ReferenceEt0Spec : Spec where
  id := "pet.fao56_reference_et0"
  leanDecl := "EEMT.fao56ReferenceEt0"
  inputs := #["Delta_kPa_C", "gamma_kPa_C", "RnG_MJ_m2_day", "T_degC", "u_2_m_s", "vpd_kPa"]
  outputs := #["ET_o_mm_day"]
  exact := true
  eval := fun xs => #[fao56ReferenceEt0 xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]!]
  cases := #[
    c "fao56_example17_like" "interior" #[0.122, 0.0666, 13.28, 16.9, 2.078, 0.589],
    c "hot_dry" "interior" #[0.2, 0.065, 18.0, 30.0, 3.0, 3.0],
    c "calm_u0" "boundary" #[0.1447, 0.0665, 10.0, 20.0, 0.0, 1.0],
    c "cold_end" "boundary" #[0.0058, 0.06, 0.0, -40.0, 1.0, 0.0],
    c "max_inputs" "boundary" #[1.0, 0.08, 40.0, 60.0, 30.0, 10.0]
  ]

/-- `pet.aero_resistance_log_law`. Inputs z_m, z_h, d, z_om, z_oh [m], U_z [m s⁻¹]. -/
def aeroResistanceLogLawSpec : Spec where
  id := "pet.aero_resistance_log_law"
  leanDecl := "EEMT.aeroResistanceLogLaw"
  inputs := #["z_m_m", "z_h_m", "d_m", "z_om_m", "z_oh_m", "U_z_m_s"]
  outputs := #["r_a_s_m"]
  exact := false
  eval := fun xs => #[aeroResistanceLogLaw xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]!]
  cases := #[
    c "fao56_grass_u1" "interior" #[2.0, 2.0, 0.08, 0.01476, 0.001476, 1.0],
    c "fao56_grass_u2" "interior" #[2.0, 2.0, 0.08, 0.01476, 0.001476, 2.0],
    c "printed_h1_zoh_eq_zom" "interior" #[2.0, 2.0, 0.6666666666666666, 0.123, 0.123, 5.0],
    c "sdr050A_h10" "regression" #[12.0, 12.0, 6.666666666666667, 1.23, 1.23, 5.0],
    c "sdr050A_h30" "interior" #[32.0, 32.0, 20.0, 3.69, 3.69, 5.0],
    c "low_wind" "boundary" #[2.0, 2.0, 0.08, 0.01476, 0.001476, 0.1],
    c "high_wind" "boundary" #[2.0, 2.0, 0.08, 0.01476, 0.001476, 30.0]
  ]

/-- `pet.surface_resistance_lai` (docs form, no source). Input LAI [m² m⁻²]. The conductance
floor `1e-6` is crossed at LAI = -2 ln(1 - 1e-6/0.008) ≈ 2.5e-4 and the upper clip 1000 at
LAI = -2 ln(1 - 0.125) ≈ 0.267. -/
def surfaceResistanceLaiSpec : Spec where
  id := "pet.surface_resistance_lai"
  leanDecl := "EEMT.Legacy.Docs.surfaceResistanceLai"
  inputs := #["LAI"]
  outputs := #["r_s_s_m"]
  exact := false
  eval := fun xs => #[Legacy.Docs.surfaceResistanceLai xs[0]!]
  cases := #[
    c "lai_zero_floor" "boundary" #[0.0],
    c "floor_below" "guard" #[2.4e-4],
    c "floor_above" "guard" #[2.6e-4],
    c "clip1000_below" "guard" #[0.26],
    c "clip1000_above" "guard" #[0.27],
    c "lai_1" "interior" #[1.0],
    c "lai_3" "interior" #[3.0],
    c "lai_9_5_conifer" "regression" #[9.5],
    c "lai_12" "boundary" #[12.0]
  ]

/-- `pet.canopy_height_from_lai` (docs form, no source). Inputs c [m], LAI. -/
def canopyHeightFromLaiSpec : Spec where
  id := "pet.canopy_height_from_lai"
  leanDecl := "EEMT.Legacy.Docs.canopyHeightFromLai"
  inputs := #["c_m", "LAI"]
  outputs := #["h_m"]
  exact := true
  eval := fun xs => #[Legacy.Docs.canopyHeightFromLai xs[0]! xs[1]!]
  cases := #[
    c "ra_copy_c2" "regression" #[2.0, 4.0],
    c "npp_copy_c2_5" "regression" #[2.5, 4.0],
    c "lai_zero" "anchor" #[2.0, 0.0],
    c "lai_max" "boundary" #[2.5, 12.0]
  ]

/-- `pet.hargreaves_samani`. Inputs T_mean, T_max, T_min [°C], R_a [mm day⁻¹]. -/
def hargreavesSamaniSpec : Spec where
  id := "pet.hargreaves_samani"
  leanDecl := "EEMT.hargreavesSamani"
  inputs := #["T_mean_degC", "T_max_degC", "T_min_degC", "R_a_mm_day"]
  outputs := #["ET_o_mm_day"]
  exact := false
  eval := fun xs => #[hargreavesSamani xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[
    c "summer" "interior" #[25.0, 33.0, 17.0, 16.5],
    c "winter" "interior" #[5.0, 12.0, -2.0, 6.1],
    c "no_range" "anchor" #[20.0, 20.0, 20.0, 15.0],
    c "lower_tmean" "boundary" #[-17.8, -10.0, -25.6, 5.0],
    c "max_inputs" "boundary" #[60.0, 60.0, -60.0, 30.0]
  ]

/-- `pet.pet_topo_period` (SDR-008 with SDR-008h, SDR-051, SDR-068): the composed PET_topo of one
period. Inputs n [days], S [MJ m⁻² per period], albedo, T_max,K, T_min,K [K], e_a [kPa],
R_s/R_so, T_mean [°C], Δ, γ [kPa K⁻¹], ρ_a [kg m⁻³], e_s - e_a [kPa], r_a [s m⁻¹]. -/
def petTopoPeriodSpec : Spec where
  id := "pet.pet_topo_period"
  leanDecl := "EEMT.petTopoPeriod"
  inputs := #["n_days", "S_MJ_m2", "albedo", "T_max_K", "T_min_K", "e_a_kPa", "Rs_Rso",
    "T_mean_degC", "Delta_kPa_K", "gamma_kPa_K", "rho_a_kg_m3", "vpd_kPa", "r_a_s_m"]
  outputs := #["pet_kg_m2"]
  exact := false
  eval := fun xs => #[petTopoPeriod xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]! xs[8]!
    xs[9]! xs[10]! xs[11]! xs[12]!]
  cases := #[
    c "july_P1" "regression" #[31.0, 750.0, 0.15, 306.16, 291.16, 1.2, 1.0, 25.5, 0.189, 0.0608,
      1.05, 2.4, 68.09],
    c "one_day_P1" "interior" #[1.0, 24.2, 0.15, 306.16, 291.16, 1.2, 1.0, 25.5, 0.189, 0.0608,
      1.05, 2.4, 68.09],
    c "january_P3" "interior" #[31.0, 300.0, 0.2, 285.16, 270.16, 0.4, 1.0, 4.5, 0.06, 0.06, 1.2,
      0.5, 68.09],
    c "rn_clamped_dark" "guard" #[31.0, 1.0, 0.2, 285.16, 270.16, 0.4, 1.0, 4.5, 0.06, 0.06, 1.2,
      0.5, 68.09],
    c "freeze_below" "guard" #[31.0, 300.0, 0.2, 285.16, 270.16, 0.4, 1.0, -0.5, 0.06, 0.06, 1.2,
      0.5, 68.09],
    c "freeze_at_zero" "guard" #[31.0, 300.0, 0.2, 285.16, 270.16, 0.4, 1.0, 0.0, 0.06, 0.06, 1.2,
      0.5, 68.09],
    c "freeze_above" "guard" #[31.0, 300.0, 0.2, 285.16, 270.16, 0.4, 1.0, 0.5, 0.06, 0.06, 1.2,
      0.5, 68.09],
    c "overcast_ratio_0_5" "interior" #[30.0, 400.0, 0.15, 298.16, 288.16, 1.5, 0.5, 20.0, 0.145,
      0.0665, 1.2, 1.0, 68.09],
    c "upper_corner" "boundary" #[31.0, 1500.0, 0.0, 333.15, 333.15, 0.0, 1.5, 60.0, 1.0, 0.03, 1.5,
      10.0, 1.0]
  ]

/-- `pet.sat_vapour_density`. Inputs e_s [hPa], T [°C]. -/
def satVapourDensitySpec : Spec where
  id := "pet.sat_vapour_density"
  leanDecl := "EEMT.satVapourDensity"
  inputs := #["e_s_hPa", "T_degC"]
  outputs := #["rho_sat_g_m3"]
  exact := true
  eval := fun xs => #[satVapourDensity xs[0]! xs[1]!]
  cases := #[
    c "dry" "boundary" #[0.0, 20.0],
    c "ice_point" "interior" #[6.108, 0.0],
    c "cold_lower" "boundary" #[0.1891, -40.0],
    c "fao56_20C" "interior" #[23.39, 20.0],
    c "warm_30C" "interior" #[42.43, 30.0],
    c "hot_upper" "boundary" #[199.3, 60.0],
    c "upper_corner" "boundary" #[250.0, 60.0]
  ]

/-- `pet.energy_to_water_depth` (SDR-022). Input E [J m⁻²]. -/
def energyToWaterDepthSpec : Spec where
  id := "pet.energy_to_water_depth"
  leanDecl := "EEMT.energyToWaterDepth"
  inputs := #["E_J_m2"]
  outputs := #["h_mm"]
  exact := true
  eval := fun xs => #[energyToWaterDepth xs[0]!]
  cases := #[
    c "zero" "anchor" #[0.0],
    c "one_MJ_fao56_0_408" "anchor" #[1000000.0],
    c "lambda_one_mm" "anchor" #[2450000.0],
    c "daily_net_radiation" "interior" #[15000000.0],
    c "annual_one_metre" "interior" #[2450000000.0],
    c "upper" "boundary" #[10000000000.0]
  ]

def petFamily : Family := { name := "pet", specs := #[
  hamon1963Spec, hamonDailySpec, hamonHaithShoemakerSpec, hamonPeriodSpec,
  aeroResistanceOpenWaterSpec, netShortwaveSpec, netLongwaveFaoSpec, netRadiationSpec,
  soilHeatFluxMonthlySpec, equilibriumEvaporationSpec, penmanAerodynamicTermSpec,
  penmanCombinationSpec, penmanOpenWaterSpec, priestleyTaylorSpec, penmanMonteithSpec,
  fao56ReferenceEt0Spec, aeroResistanceLogLawSpec, surfaceResistanceLaiSpec,
  canopyHeightFromLaiSpec, hargreavesSamaniSpec, petTopoPeriodSpec, satVapourDensitySpec,
  energyToWaterDepthSpec] }

/-! ## Legacy transcriptions (`pet_legacy.json`)

Each spec keeps the canonical row id; its `leanDecl` is the `EEMT.Legacy.*` kernel and the row's
`lean.legacy_refvec` entry with that kernel supplies inputs, outputs, domain and tolerance. The
cases repeat the canonical row's regression points where the inputs are shared, so a consumer can
compare legacy and canonical outputs case by case. -/

/-- reemt.sh:153 (and four Python copies) with `hours_sun = H`: the linear legacy kernel
against the approved quadratic row (SDR-007). -/
def hamonHsReemtSpec : Spec where
  id := "pet.hamon_1961_haith_shoemaker"
  leanDecl := "EEMT.Legacy.Reemt.petTrad"
  inputs := #["H_h", "e_s_kPa", "T_degC"]
  outputs := #["pet_mm_day"]
  exact := true
  eval := fun xs => #[Legacy.Reemt.petTrad xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "typical_12h_20C" "regression" #[12.0, 2.3383, 20.0],
    c "summer_14h_25C" "interior" #[14.0, 3.1686, 25.0],
    c "crossover_14_19h" "interior" #[14.190476190476, 2.3383, 20.0],
    c "freeze_below" "guard" #[10.0, 0.6, -0.5],
    c "es_zero_guard" "guard" #[10.0, 0.0, 10.0]
  ]

/-- reemt.sh:150-153 from T_min, T_max and hours: the legacy chain with per-term freezing guards
(SDR-044 option C, rejected) feeding the linear kernel. -/
def hamonChainReemtSpec : Spec where
  id := "pet.hamon_daily"
  leanDecl := "EEMT.Legacy.Reemt.petTradChain"
  inputs := #["hours_sun_h", "T_min_degC", "T_max_degC"]
  outputs := #["pet_mm_day"]
  exact := false
  eval := fun xs => #[Legacy.Reemt.petTradChain xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "typical" "interior" #[12.0, 10.0, 30.0],
    c "tmin_below_zero_sdr044" "regression" #[10.0, -4.0, 8.0],
    c "tmean_below" "guard" #[10.0, -4.0, 3.5],
    c "tmean_at_zero" "guard" #[10.0, -4.0, 4.0],
    c "tmean_above" "guard" #[10.0, -4.0, 4.5],
    c "cold" "boundary" #[8.0, -60.0, -40.0]
  ]

/-- reemt.sh:197 `PET_Trad*10` (SDR-007): ignores the days in the period. -/
def hamonPeriodReemtSpec : Spec where
  id := "pet.hamon_period"
  leanDecl := "EEMT.Legacy.Reemt.petPeriod"
  inputs := #["pet_mm_day"]
  outputs := #["pet_mm_period"]
  exact := true
  eval := fun xs => #[Legacy.Reemt.petPeriod xs[0]!]
  cases := #[
    c "july_sdr007" "regression" #[5.2],
    c "february" "interior" #[1.1],
    c "zero_pet" "boundary" #[0.0],
    c "upper_pet" "boundary" #[30.0]
  ]

/-- scripts/eemt_smoke_test.py:641-642 with the monthly SUM of daily hours (`:1131-1132`). -/
def hamonPeriodSmokeSpec : Spec where
  id := "pet.hamon_period"
  leanDecl := "EEMT.Legacy.Smoke.petTradMonthly"
  inputs := #["hours_sun_sum_h", "e_s_kPa", "T_degC"]
  outputs := #["pet_mm_period"]
  exact := true
  eval := fun xs => #[Legacy.Smoke.petTradMonthly xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "july_31x14h" "regression" #[434.0, 3.1686, 25.0],
    c "february_28x10h" "interior" #[280.0, 0.8726, 5.0],
    c "es_zero_guard" "guard" #[300.0, 0.0, 10.0]
  ]

/-- reemt.sh:169, logarithm doubled instead of squared (SDR-008b). -/
def aeroResistanceReemtSpec : Spec where
  id := "pet.aero_resistance_open_water"
  leanDecl := "EEMT.Legacy.Reemt.ra"
  inputs := #["z_m_m", "z_0_m", "U_z_m_s"]
  outputs := #["r_a_s_m"]
  exact := false
  eval := fun xs => #[Legacy.Reemt.ra xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "published_U5_sdr008b" "regression" #[2.0, 0.00137, 5.0],
    c "calm_U0" "boundary" #[2.0, 0.00137, 0.0],
    c "zm_10m" "interior" #[10.0, 0.00137, 5.0]
  ]

/-- The ventilation part of reemt.sh:181 (`petTopoLine` with zero radiation) on the canonical
inputs: the deficit is read in hPa (10 × the kPa input) and there is no time factor, so `tau_s`
is not used (SDR-008e, SDR-008f). -/
def penmanAeroReemtSpec : Spec where
  id := "pet.penman_aerodynamic_term"
  leanDecl := "EEMT.Legacy.Reemt.petTopoLine"
  inputs := #["rho_a_kg_m3", "vpd_kPa", "tau_s", "r_a_s_m", "Delta_kPa_K", "gamma_kPa_K"]
  outputs := #["E_a_kg_m2"]
  exact := true
  eval := fun xs => #[Legacy.Reemt.petTopoLine xs[4]! xs[5]! 0.0 xs[0]! (10.0 * xs[1]!) xs[3]!]
  cases := #[
    c "july_P1_31d" "regression" #[1.05, 2.4, 2678400.0, 68.09, 0.189, 0.0608],
    c "one_day" "interior" #[1.2, 1.0, 86400.0, 68.09, 0.1447, 0.0665],
    c "saturated_vpd0" "anchor" #[1.05, 0.0, 2678400.0, 68.09, 0.189, 0.0608]
  ]

/-- reemt.sh:181 on the canonical inputs (radiation in J m⁻², deficit read in hPa, no time
factor), with its `tmean_topo > 0` guard. -/
def penmanCombinationReemtSpec : Spec where
  id := "pet.penman_combination"
  leanDecl := "EEMT.Legacy.Reemt.petTopo"
  inputs := #["Delta_kPa_K", "gamma_kPa_K", "RnG_J_m2", "rho_a_kg_m3", "vpd_kPa", "tau_s",
    "r_a_s_m", "T_mean_degC"]
  outputs := #["pet_kg_m2"]
  exact := true
  eval := fun xs =>
    #[Legacy.Reemt.petTopo xs[7]! xs[0]! xs[1]! xs[2]! xs[3]! (10.0 * xs[4]!) xs[6]!]
  cases := #[
    c "july_P1" "regression" #[0.189, 0.0608, 4.5e8, 1.05, 2.4, 2678400.0, 68.09, 25.5],
    c "freeze_below" "guard" #[0.045, 0.06, 1.0e8, 1.25, 0.2, 2678400.0, 68.09, -0.5],
    c "freeze_at_zero" "guard" #[0.045, 0.06, 1.0e8, 1.25, 0.2, 2678400.0, 68.09, 0.0],
    c "freeze_above" "guard" #[0.045, 0.06, 1.0e8, 1.25, 0.2, 2678400.0, 68.09, 0.5]
  ]

/-- The radiation part of scripts/eemt_smoke_test.py:618-620 with the legacy `g_psy` (no
divisor ε λ, SDR-008a) and the legacy slope fit; inputs elevation z [m], T [°C], R [J m⁻²]. -/
def penmanCombinationSmokeRadSpec : Spec where
  id := "pet.penman_combination"
  leanDecl := "EEMT.Legacy.Smoke.petTopoRad"
  inputs := #["z_m", "T_mean_degC", "R_J_m2"]
  outputs := #["pet_rad_kg_m2"]
  exact := false
  eval := fun xs => #[Legacy.Smoke.petTopoRad xs[0]! xs[1]! xs[2]!]
  cases := #[
    c "P1_945m_july" "regression" #[945.0, 25.5, 4.5e8],
    c "P3_2512m_january" "interior" #[2512.0, 1.5, 1.2e8],
    c "stretch_corner" "boundary" #[4000.0, 40.0, 1.0e9]
  ]

/-- pinaleno/scripts/eemt_pinaleno_year.py:215: constant 1 where T > 0 (SDR-049). -/
def penmanCombinationPinalenoSpec : Spec where
  id := "pet.penman_combination"
  leanDecl := "EEMT.Legacy.Pinaleno.petTopo"
  inputs := #["T_mean_degC"]
  outputs := #["pet_mm"]
  exact := true
  eval := fun xs => #[Legacy.Pinaleno.petTopo xs[0]!]
  cases := #[
    c "summer" "regression" #[25.5],
    c "freeze_below" "guard" #[-0.5],
    c "freeze_at_zero" "guard" #[0.0],
    c "freeze_above" "guard" #[0.5]
  ]

/-- docs/workflows/index.md:622 aerodynamic resistance (no clip, no wind floor) with
docs/workflows/index.md:621 `h = 2 LAI`; inputs h [m], u [m s⁻¹]. -/
def logLawDocsSpec : Spec where
  id := "pet.aero_resistance_log_law"
  leanDecl := "EEMT.Legacy.Docs.raDocs"
  inputs := #["h_m", "u_m_s"]
  outputs := #["r_a_s_m"]
  exact := false
  eval := fun xs => #[Legacy.Docs.raDocs xs[0]! xs[1]!]
  cases := #[
    c "grass_h0_12" "interior" #[0.12, 2.0],
    c "h20_zero" "anchor" #[20.0, 2.0],
    c "h25_negative" "regression" #[25.0, 2.0]
  ]

/-- docs/examples/index.md:406-407 "PET (simplified Hamon)" on Daymet temperatures in °C. -/
def hargreavesDocsSpec : Spec where
  id := "pet.hargreaves_samani"
  leanDecl := "EEMT.Legacy.Docs.petSimplifiedHamon"
  inputs := #["T_mean_degC"]
  outputs := #["pet_mm_day"]
  exact := false
  eval := fun xs => #[Legacy.Docs.petSimplifiedHamon xs[0]!]
  cases := #[
    c "daymet_20C" "regression" #[20.0],
    c "daymet_m10C" "interior" #[-10.0],
    c "daymet_60C" "boundary" #[60.0]
  ]

def petLegacyFamily : Family := { name := "pet_legacy", specs := #[
  hamonHsReemtSpec, hamonChainReemtSpec, hamonPeriodReemtSpec, hamonPeriodSmokeSpec,
  aeroResistanceReemtSpec, penmanAeroReemtSpec, penmanCombinationReemtSpec,
  penmanCombinationSmokeRadSpec, penmanCombinationPinalenoSpec, logLawDocsSpec,
  hargreavesDocsSpec] }

end EEMT.RefVec
