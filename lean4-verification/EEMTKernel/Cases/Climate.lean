-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Climate
import EEMTKernel.RefVec
/-!
# Reference-vector cases for the `climate` family (canonical kernels)

Input names, domains and tolerances come from the registry rows (`lean.refvec`); `lake exe refvec`
refuses a case outside the domain or a non-finite output. Points where ℝ and Float totalise
differently (`x / 0`, `log` of a non-positive number, `rpow` with a non-positive base) are outside
every domain below. Classes: `interior`, `boundary` (domain end points), `guard` (both sides of a
branch or legacy-guard threshold), `anchor` (a value proved in Lean), `regression` (a point that
separates the approved option from the legacy form of an SDR), `scenario` (a published example).
-/
namespace EEMT.RefVec
open EEMT.Climate

/-- `climate.lapse_adjust` (SDR-010 C). -/
def lapseAdjustSpec : Spec where
  id := "climate.lapse_adjust"
  leanDecl := "EEMT.Climate.lapseAdjust"
  inputs := #["Gamma_degC_per_m", "T_ref_degC", "z_ref_m", "z_m"]
  outputs := #["T_loc_degC"]
  exact := true
  eval := fun xs => #[lapseAdjust xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[
    { name := "at_reference", cls := "anchor", inputs := #[0.00649, 12.5, 2000.0, 2000.0] },
    { name := "zero_rate", cls := "boundary", inputs := #[0.0, 12.5, 2000.0, 2500.0] },
    { name := "default_up_300m", cls := "interior", inputs := #[0.00649, 12.5, 2245.0, 2545.0] },
    { name := "default_down_300m", cls := "interior", inputs := #[0.00649, 12.5, 2245.0, 1945.0] },
    { name := "sdr010_fao_rate_1500m", cls := "regression", inputs := #[0.0065, 10.0, 800.0, 2300.0] },
    { name := "sdr010_default_1500m", cls := "regression", inputs := #[0.00649, 10.0, 800.0, 2300.0] },
    { name := "monthly_local_rate", cls := "interior", inputs := #[0.0046, -2.0, 945.0, 2512.0] },
    { name := "below_sea_level", cls := "boundary", inputs := #[0.00649, 35.0, 0.0, -430.0] },
    { name := "high_summit", cls := "boundary", inputs := #[0.00649, 5.0, 5000.0, 9000.0] },
    { name := "max_rate_cold", cls := "boundary", inputs := #[0.01, -60.0, 9000.0, -430.0] }
  ]

/-- `climate.mean_temperature`. -/
def meanTempSpec : Spec where
  id := "climate.mean_temperature"
  leanDecl := "EEMT.Climate.meanTemp"
  inputs := #["T_min_degC", "T_max_degC"]
  outputs := #["T_mean_degC"]
  exact := true
  eval := fun xs => #[meanTemp xs[0]! xs[1]!]
  cases := #[
    { name := "equal", cls := "anchor", inputs := #[7.5, 7.5] },
    { name := "fao56_example3", cls := "scenario", inputs := #[15.0, 24.5] },
    { name := "freezing_night", cls := "interior", inputs := #[-8.0, 6.0] },
    { name := "mean_zero_guard", cls := "guard", inputs := #[-3.0, 3.0] },
    { name := "both_cold", cls := "boundary", inputs := #[-60.0, -40.0] },
    { name := "both_hot", cls := "boundary", inputs := #[40.0, 60.0] }
  ]

/-- `climate.solar_index` (SDR-009 A). Sums in Wh m⁻² per period. -/
def solarIndexSpec : Spec where
  id := "climate.solar_index"
  leanDecl := "EEMT.Climate.solarIndex"
  inputs := #["S_topo_Wh_m2", "S_flat_Wh_m2"]
  outputs := #["S_i"]
  exact := true
  eval := fun xs => #[solarIndex xs[0]! xs[1]!]
  cases := #[
    { name := "flat_equivalent", cls := "anchor", inputs := #[150000.0, 150000.0] },
    { name := "fully_shaded", cls := "boundary", inputs := #[0.0, 150000.0] },
    { name := "south_slope_winter", cls := "interior", inputs := #[120000.0, 80000.0] },
    { name := "north_slope_winter", cls := "interior", inputs := #[30000.0, 80000.0] },
    { name := "summer_east", cls := "interior", inputs := #[215000.0, 230000.0] },
    { name := "small_flat_sum", cls := "boundary", inputs := #[3.0, 1.0] },
    { name := "max_sums", cls := "boundary", inputs := #[500000.0, 500000.0] }
  ]

/-- `climate.solar_temperature_term` (SDR-009 A, `C = 1`, `LAI_max = 10`). -/
def solarTermSpec : Spec where
  id := "climate.solar_temperature_term"
  leanDecl := "EEMT.Climate.solarTerm"
  inputs := #["C_degC", "S_i", "LAI", "LAI_max"]
  outputs := #["DeltaT_S_degC"]
  exact := true
  eval := fun xs => #[solarTerm xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[
    { name := "flat_equivalent", cls := "anchor", inputs := #[1.0, 1.0, 0.0, 10.0] },
    { name := "full_canopy", cls := "anchor", inputs := #[1.0, 1.5, 10.0, 10.0] },
    { name := "topo_sunny", cls := "interior", inputs := #[1.0, 1.5, 0.0, 10.0] },
    { name := "topo_shaded", cls := "interior", inputs := #[1.0, 0.5, 0.0, 10.0] },
    { name := "veg_half_canopy", cls := "interior", inputs := #[1.0, 1.2, 5.0, 10.0] },
    { name := "inverse_pair_a", cls := "interior", inputs := #[1.0, 0.25, 0.0, 10.0] },
    { name := "inverse_pair_b", cls := "interior", inputs := #[1.0, 4.0, 0.0, 10.0] },
    { name := "docs_c2_regression", cls := "regression", inputs := #[2.0, 1.5, 0.0, 10.0] },
    { name := "clip_low_s", cls := "boundary", inputs := #[1.0, 0.01, 0.0, 10.0] },
    { name := "clip_high_s", cls := "boundary", inputs := #[1.0, 100.0, 0.0, 10.0] }
  ]

/-- `climate.topo_temperature` (VZJ Eq. 6, composite). -/
def topoTempSpec : Spec where
  id := "climate.topo_temperature"
  leanDecl := "EEMT.Climate.topoTemp"
  inputs := #["Gamma_degC_per_m", "C_degC", "T_b_degC", "z_b_m", "z_m", "S_i", "LAI", "LAI_max"]
  outputs := #["T_i_degC"]
  exact := true
  eval := fun xs => #[topoTemp xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]!]
  cases := #[
    { name := "flat_equivalent", cls := "anchor",
      inputs := #[0.00649, 1.0, 20.0, 800.0, 2300.0, 1.0, 0.0, 10.0] },
    { name := "topo_south", cls := "interior",
      inputs := #[0.00649, 1.0, 20.0, 800.0, 2300.0, 1.4, 0.0, 10.0] },
    { name := "topo_north", cls := "interior",
      inputs := #[0.00649, 1.0, 20.0, 800.0, 2300.0, 0.3, 0.0, 10.0] },
    { name := "veg_canopy", cls := "interior",
      inputs := #[0.00649, 1.0, 20.0, 800.0, 2300.0, 1.4, 6.0, 10.0] },
    { name := "station_base", cls := "anchor",
      inputs := #[0.0065, 1.0, 31.0, 945.0, 945.0, 1.0, 0.0, 10.0] }
  ]

/-- `climate.reference_elevation` (SDR-046 A): four bilinear weights and the four Daymet cell
elevations `z̄_k` of the 2×2 neighbourhood (inputs, as Daymet assigns them; no block mean). -/
def refElevationSpec : Spec where
  id := "climate.reference_elevation"
  leanDecl := "EEMT.Climate.refElevation"
  inputs := #["w00", "w10", "w01", "w11", "zbar00_m", "zbar10_m", "zbar01_m", "zbar11_m"]
  outputs := #["z_ref_m"]
  exact := true
  eval := fun xs => #[refElevation [xs[0]!, xs[1]!, xs[2]!, xs[3]!] [xs[4]!, xs[5]!, xs[6]!, xs[7]!]]
  cases := #[
    { name := "equal_cell_elevations", cls := "anchor",
      inputs := #[0.25, 0.25, 0.25, 0.25, 2545.0, 2545.0, 2545.0, 2545.0] },
    { name := "cell_centre", cls := "interior",
      inputs := #[1.0, 0.0, 0.0, 0.0, 2545.0, 2610.0, 2480.0, 2700.0] },
    { name := "bilinear_middle", cls := "interior",
      inputs := #[0.25, 0.25, 0.25, 0.25, 2545.0, 2610.0, 2480.0, 2700.0] },
    { name := "bilinear_offset", cls := "interior",
      inputs := #[0.42, 0.18, 0.28, 0.12, 2545.0, 2610.0, 2480.0, 2700.0] }
  ]

/-- `climate.svp_tetens` (SDR-047 A, SDR-044 A: unguarded). -/
def svpSpec : Spec where
  id := "climate.svp_tetens"
  leanDecl := "EEMT.Climate.svp"
  inputs := #["T_degC"]
  outputs := #["e0_kPa"]
  exact := false
  eval := fun xs => #[svp xs[0]!]
  cases := #[
    { name := "lower_bound_m60", cls := "boundary", inputs := #[-60.0] },
    { name := "cold_m40", cls := "interior", inputs := #[-40.0] },
    { name := "sdr044_frozen_m10", cls := "regression", inputs := #[-10.0] },
    { name := "below_zero_guard", cls := "guard", inputs := #[-0.5] },
    { name := "zero_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "above_zero_guard", cls := "guard", inputs := #[0.5] },
    { name := "sdr047_20C", cls := "regression", inputs := #[20.0] },
    { name := "fao56_tmax_example3", cls := "scenario", inputs := #[24.5] },
    { name := "hot_40", cls := "interior", inputs := #[40.0] },
    { name := "upper_bound_60", cls := "boundary", inputs := #[60.0] }
  ]

/-- `climate.svp_mean` (SDR-044 A). -/
def svpMeanSpec : Spec where
  id := "climate.svp_mean"
  leanDecl := "EEMT.Climate.svpMean"
  inputs := #["T_min_degC", "T_max_degC"]
  outputs := #["e_s_kPa"]
  exact := false
  eval := fun xs => #[svpMean xs[0]! xs[1]!]
  cases := #[
    { name := "fao56_example3", cls := "scenario", inputs := #[15.0, 24.5] },
    { name := "equal_extremes", cls := "anchor", inputs := #[10.0, 10.0] },
    { name := "sdr044_m5_9", cls := "regression", inputs := #[-5.0, 9.0] },
    { name := "both_frozen", cls := "regression", inputs := #[-10.0, -2.0] },
    { name := "tmin_guard_below", cls := "guard", inputs := #[-0.5, 12.0] },
    { name := "tmin_guard_above", cls := "guard", inputs := #[0.5, 12.0] },
    { name := "mean_guard_below", cls := "guard", inputs := #[-3.0, 2.9] },
    { name := "mean_guard_above", cls := "guard", inputs := #[-3.0, 3.1] },
    { name := "bounds", cls := "boundary", inputs := #[-60.0, 60.0] },
    -- T_max = tmaxTopoReemt 7 0.3 = 7 + (0.3 - 1/0.3) in binary64 (the climate_legacy
    -- topo_temperature case order_reversal_s0_3); with vpTmin's sdr008c_5C output it gives the
    -- negative deficit quoted by the vapour_pressure_actual_tmin finding.
    { name := "sdr008c_order_reversal", cls := "regression", inputs := #[5.0, 3.9666666666666663] }
  ]

/-- `climate.vapour_pressure_actual_tmin` (SDR-008c A). -/
def vpTminSpec : Spec where
  id := "climate.vapour_pressure_actual_tmin"
  leanDecl := "EEMT.Climate.vapourPressureFromTmin"
  inputs := #["T_min_degC"]
  outputs := #["e_a_kPa"]
  exact := false
  eval := fun xs => #[vapourPressureFromTmin xs[0]!]
  cases := #[
    { name := "lower_bound", cls := "boundary", inputs := #[-60.0] },
    { name := "zero_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "sdr008c_5C", cls := "regression", inputs := #[5.0] },
    { name := "fao56_example3_tmin", cls := "scenario", inputs := #[15.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[60.0] }
  ]

/-- `climate.vapour_pressure_actual_daymet` (SDR-008i A). -/
def paToKPaSpec : Spec where
  id := "climate.vapour_pressure_actual_daymet"
  leanDecl := "EEMT.Climate.paToKPa"
  inputs := #["vp_Pa"]
  outputs := #["e_a_kPa"]
  exact := true
  eval := fun xs => #[paToKPa xs[0]!]
  cases := #[
    { name := "dry", cls := "boundary", inputs := #[0.0] },
    { name := "daymet_typical", cls := "interior", inputs := #[480.0] },
    { name := "humid", cls := "interior", inputs := #[2338.0] },
    { name := "upper", cls := "boundary", inputs := #[10000.0] }
  ]

/-- `climate.vpd`. -/
def vpdSpec : Spec where
  id := "climate.vpd"
  leanDecl := "EEMT.Climate.vpd"
  inputs := #["e_s_kPa", "e_a_kPa"]
  outputs := #["VPD_kPa"]
  exact := true
  eval := fun xs => #[vpd xs[0]! xs[1]!]
  cases := #[
    { name := "saturated", cls := "anchor", inputs := #[2.39, 2.39] },
    { name := "fao56_example", cls := "scenario", inputs := #[2.39, 1.409] },
    { name := "dry_air", cls := "boundary", inputs := #[3.0, 0.0] },
    { name := "negative_when_ea_gt_es", cls := "regression", inputs := #[0.80, 0.83] }
  ]

/-- `climate.svp_slope` (FAO-56 Eq. 13; documented). -/
def svpSlopeSpec : Spec where
  id := "climate.svp_slope"
  leanDecl := "EEMT.Climate.svpSlope"
  inputs := #["T_degC"]
  outputs := #["Delta_kPa_per_K"]
  exact := false
  eval := fun xs => #[svpSlope xs[0]!]
  cases := #[
    { name := "lower_bound", cls := "boundary", inputs := #[-60.0] },
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "sdr045_6_25C", cls := "regression", inputs := #[6.25] },
    { name := "warm_25", cls := "interior", inputs := #[25.0] },
    { name := "hot_40", cls := "interior", inputs := #[40.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[60.0] }
  ]

/-- `climate.svp_slope_exp_fit` (SDR-045 S). -/
def svpSlopeFitSpec : Spec where
  id := "climate.svp_slope_exp_fit"
  leanDecl := "EEMT.Climate.svpSlopeFit"
  inputs := #["T_degC"]
  outputs := #["Delta_kPa_per_K"]
  exact := false
  eval := fun xs => #[svpSlopeFit xs[0]!]
  cases := #[
    { name := "lower_bound", cls := "boundary", inputs := #[-60.0] },
    { name := "zero_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "sdr045_6_25C", cls := "regression", inputs := #[6.25] },
    { name := "warm_25", cls := "interior", inputs := #[25.0] },
    { name := "hot_40", cls := "interior", inputs := #[40.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[60.0] }
  ]

/-- `climate.pressure_fao56` (SDR-008g A). -/
def pressureFaoSpec : Spec where
  id := "climate.pressure_fao56"
  leanDecl := "EEMT.Climate.pressureFao"
  inputs := #["z_m"]
  outputs := #["P_kPa"]
  exact := false
  eval := fun xs => #[pressureFao xs[0]!]
  cases := #[
    { name := "below_sea_level", cls := "boundary", inputs := #[-430.0] },
    { name := "sea_level_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "saguaro_800m", cls := "interior", inputs := #[800.0] },
    { name := "fao56_example2_1800m", cls := "scenario", inputs := #[1800.0] },
    { name := "sdr008g_2500m", cls := "regression", inputs := #[2500.0] },
    { name := "high_4000m", cls := "interior", inputs := #[4000.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[9000.0] }
  ]

/-- `climate.pressure_isothermal` (analysis only, SDR-043 A). -/
def pressureIsoSpec : Spec where
  id := "climate.pressure_isothermal"
  leanDecl := "EEMT.Climate.pressureIso"
  inputs := #["p0_Pa", "g_m_s2", "M_kg_mol", "R_J_mol_K", "T0_K", "z_m"]
  outputs := #["p_Pa"]
  exact := false
  eval := fun xs => #[pressureIso xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]!]
  cases := #[
    { name := "isa_sea_level", cls := "anchor",
      inputs := #[101325.0, 9.80665, 0.0289644, 8.31447, 288.15, 0.0] },
    { name := "isa_1500m", cls := "interior",
      inputs := #[101325.0, 9.80665, 0.0289644, 8.31447, 288.15, 1500.0] },
    { name := "sdr043_isa_2500m", cls := "regression",
      inputs := #[101325.0, 9.80665, 0.0289644, 8.31447, 288.15, 2500.0] },
    { name := "isa_9000m", cls := "boundary",
      inputs := #[101325.0, 9.80665, 0.0289644, 8.31447, 288.15, 9000.0] },
    { name := "isa_below_sea_level", cls := "boundary",
      inputs := #[101325.0, 9.80665, 0.0289644, 8.31447, 288.15, -430.0] }
  ]

/-- `climate.psychrometric_constant` (SDR-008a S). -/
def psychroSpec : Spec where
  id := "climate.psychrometric_constant"
  leanDecl := "EEMT.Climate.psychro"
  inputs := #["P_kPa"]
  outputs := #["gamma_kPa_per_K"]
  exact := true
  eval := fun xs => #[psychro xs[0]!]
  cases := #[
    { name := "sea_level", cls := "interior", inputs := #[101.3] },
    { name := "fao56_example2", cls := "scenario", inputs := #[81.8] },
    { name := "sdr008a_2500m", cls := "regression", inputs := #[75.0] },
    { name := "lower_bound", cls := "boundary", inputs := #[30.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[110.0] }
  ]

/-- `climate.air_density` (SDR-008d A). -/
def airDensitySpec : Spec where
  id := "climate.air_density"
  leanDecl := "EEMT.Climate.airDensity"
  inputs := #["P_kPa", "T_degC"]
  outputs := #["rho_a_kg_m3"]
  exact := true
  eval := fun xs => #[airDensity xs[0]! xs[1]!]
  cases := #[
    { name := "sea_level_20C", cls := "interior", inputs := #[101.3, 20.0] },
    { name := "sdr008d_2500m_12_5C", cls := "regression", inputs := #[75.0, 12.5] },
    { name := "legacy_pole_guard_below", cls := "guard", inputs := #[90.0, -0.5] },
    { name := "legacy_pole_guard_above", cls := "guard", inputs := #[90.0, 0.5] },
    { name := "warm_1500m", cls := "interior", inputs := #[84.8, 25.0] },
    { name := "cold_bound", cls := "boundary", inputs := #[30.0, -60.0] },
    { name := "hot_bound", cls := "boundary", inputs := #[110.0, 60.0] }
  ]

/-- `climate.dew_point` (documented). -/
def dewPointSpec : Spec where
  id := "climate.dew_point"
  leanDecl := "EEMT.Climate.dewPoint"
  inputs := #["e_a_kPa"]
  outputs := #["T_dew_degC"]
  exact := false
  eval := fun xs => #[dewPoint xs[0]!]
  cases := #[
    { name := "lower_bound", cls := "boundary", inputs := #[0.001] },
    { name := "dry", cls := "interior", inputs := #[0.3] },
    { name := "zero_anchor", cls := "anchor", inputs := #[0.6108] },
    { name := "fao56_example", cls := "scenario", inputs := #[1.409] },
    { name := "humid", cls := "interior", inputs := #[3.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[20.0] }
  ]

/-- `climate.relative_humidity` (documented). -/
def relHumSpec : Spec where
  id := "climate.relative_humidity"
  leanDecl := "EEMT.Climate.relHum"
  inputs := #["e_a_kPa", "T_degC"]
  outputs := #["RH_percent"]
  exact := false
  eval := fun xs => #[relHum xs[0]! xs[1]!]
  cases := #[
    { name := "dry", cls := "boundary", inputs := #[0.0, 20.0] },
    { name := "typical", cls := "interior", inputs := #[1.409, 20.0] },
    { name := "near_saturation_0C", cls := "anchor", inputs := #[0.6108, 0.0] },
    { name := "cold", cls := "interior", inputs := #[0.1, -10.0] },
    { name := "hot", cls := "boundary", inputs := #[5.0, 60.0] }
  ]

/-- `climate.specific_humidity` (documented; Pa). -/
def specHumSpec : Spec where
  id := "climate.specific_humidity"
  leanDecl := "EEMT.Climate.specHum"
  inputs := #["e_a_Pa", "p_Pa"]
  outputs := #["q_kg_per_kg"]
  exact := true
  eval := fun xs => #[specHum xs[0]! xs[1]!]
  cases := #[
    { name := "dry", cls := "boundary", inputs := #[0.0, 101325.0] },
    { name := "docs_sea_level", cls := "interior", inputs := #[1409.0, 101325.0] },
    { name := "high_site", cls := "interior", inputs := #[800.0, 75000.0] },
    { name := "humid", cls := "interior", inputs := #[3000.0, 101325.0] }
  ]

/-- `climate.diurnal_temperature` (documented, unsourced; SDR-024). -/
def diurnalSpec : Spec where
  id := "climate.diurnal_temperature"
  leanDecl := "EEMT.Climate.diurnalTemp"
  inputs := #["h_hour", "T_min_degC", "T_max_degC"]
  outputs := #["T_degC"]
  exact := false
  eval := fun xs => #[diurnalTemp xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "midnight", cls := "boundary", inputs := #[0.0, 5.0, 20.0] },
    { name := "before_6_guard", cls := "guard", inputs := #[5.999, 5.0, 20.0] },
    { name := "at_6_anchor", cls := "anchor", inputs := #[6.0, 5.0, 20.0] },
    { name := "morning", cls := "interior", inputs := #[10.0, 5.0, 20.0] },
    { name := "before_15_guard", cls := "guard", inputs := #[14.999, 5.0, 20.0] },
    { name := "at_15_anchor", cls := "anchor", inputs := #[15.0, 5.0, 20.0] },
    { name := "after_15_guard", cls := "guard", inputs := #[15.001, 5.0, 20.0] },
    { name := "late_evening", cls := "boundary", inputs := #[23.999, 5.0, 20.0] }
  ]

/-- `climate.vapour_pressure_actual_rh` (published method, not the approved pipeline input). -/
def eaFromRhSpec : Spec where
  id := "climate.vapour_pressure_actual_rh"
  leanDecl := "EEMT.Climate.eaFromRh"
  inputs := #["RH_percent", "e_s_kPa"]
  outputs := #["e_a_kPa"]
  exact := true
  eval := fun xs => #[eaFromRh xs[0]! xs[1]!]
  cases := #[
    { name := "dry", cls := "anchor", inputs := #[0.0, 2.39] },
    { name := "saturated", cls := "anchor", inputs := #[100.0, 2.39] },
    { name := "fig_s1_june_2545m", cls := "interior", inputs := #[26.0, 3.1] },
    { name := "fig_s1_august_2545m", cls := "interior", inputs := #[61.0, 2.6] }
  ]

/-- `climate.svp_clausius_clapeyron` (Rasmussen 2012, analysis only). -/
def svpCCSpec : Spec where
  id := "climate.svp_clausius_clapeyron"
  leanDecl := "EEMT.Climate.svpCC"
  inputs := #["T_K"]
  outputs := #["e_s_Pa"]
  exact := false
  eval := fun xs => #[svpCC xs[0]!]
  cases := #[
    { name := "lower_bound", cls := "boundary", inputs := #[200.0] },
    { name := "triple_point_anchor", cls := "anchor", inputs := #[273.16] },
    { name := "t20C", cls := "interior", inputs := #[293.15] },
    { name := "t40C", cls := "interior", inputs := #[313.15] },
    { name := "upper_bound", cls := "boundary", inputs := #[340.0] }
  ]

/-- `climate.latent_heat_vaporisation`: the constant 2.45 MJ kg⁻¹ and the linear alternative. -/
def latentHeatSpec : Spec where
  id := "climate.latent_heat_vaporisation"
  leanDecl := "EEMT.Climate.latentHeat"
  inputs := #["T_degC"]
  outputs := #["lambda_MJ_kg", "lambda_linear_MJ_kg"]
  exact := true
  eval := fun xs => #[latentHeat, latentHeatLinear xs[0]!]
  cases := #[
    { name := "zero", cls := "boundary", inputs := #[0.0] },
    { name := "fao56_20C", cls := "interior", inputs := #[20.0] },
    { name := "crossing_21_6C", cls := "interior", inputs := #[21.6] },
    { name := "upper", cls := "boundary", inputs := #[40.0] }
  ]

def climateFamily : Family := { name := "climate", specs := #[
  lapseAdjustSpec, meanTempSpec, solarIndexSpec, solarTermSpec, topoTempSpec, refElevationSpec,
  svpSpec, svpMeanSpec, vpTminSpec, paToKPaSpec, vpdSpec, svpSlopeSpec, svpSlopeFitSpec,
  pressureFaoSpec, pressureIsoSpec, psychroSpec, airDensitySpec, dewPointSpec, relHumSpec,
  specHumSpec, diurnalSpec, eaFromRhSpec, svpCCSpec, latentHeatSpec] }

end EEMT.RefVec
