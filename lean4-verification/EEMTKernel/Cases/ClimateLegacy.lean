-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.ClimateLegacy
import EEMTKernel.RefVec
/-!
# Reference-vector cases for the legacy climate forms (`climate_legacy`)

Test oracles only (owner, 2026-11-15: legacy variants exist only as test oracles until removed).
Each spec keeps the id of the canonical row it diverges from; that row's `lean.legacy_refvec`
entry for the kernel supplies inputs, outputs, domain and tolerance. Regression cases use the same
inputs as the canonical regression cases in `climate.json`, so the two files tabulate old versus
new at the same points.
-/
namespace EEMT.RefVec
open EEMT.Climate

/-- `Legacy.lapseReemt` (reemt.sh:141-142): identical to the canonical kernel at 0.00649. -/
def lapseReemtSpec : Spec where
  id := "climate.lapse_adjust"
  leanDecl := "EEMT.Climate.Legacy.lapseReemt"
  inputs := #["T_ref_degC", "z_ref_m", "z_m"]
  outputs := #["T_loc_degC"]
  exact := true
  eval := fun xs => #[Legacy.lapseReemt xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "default_up_300m", cls := "interior", inputs := #[12.5, 2245.0, 2545.0] },
    { name := "sdr010_default_1500m", cls := "regression", inputs := #[10.0, 800.0, 2300.0] }
  ]

/-- `Legacy.tmeanReemt` (reemt.sh:149). -/
def tmeanReemtSpec : Spec where
  id := "climate.mean_temperature"
  leanDecl := "EEMT.Climate.Legacy.tmeanReemt"
  inputs := #["T_min_degC", "T_max_degC"]
  outputs := #["T_mean_degC"]
  exact := true
  eval := fun xs => #[Legacy.tmeanReemt xs[0]! xs[1]!]
  cases := #[
    { name := "fao56_example3", cls := "scenario", inputs := #[15.0, 24.5] },
    { name := "mean_zero_guard", cls := "guard", inputs := #[-3.0, 3.0] }
  ]

/-- `Legacy.svpGuarded` (reemt.sh:150-151): `if(T > 0, e°(T), 0)` (SDR-044). -/
def svpGuardedSpec : Spec where
  id := "climate.svp_tetens"
  leanDecl := "EEMT.Climate.Legacy.svpGuarded"
  inputs := #["T_degC"]
  outputs := #["e0_kPa"]
  exact := false
  eval := fun xs => #[Legacy.svpGuarded xs[0]!]
  cases := #[
    { name := "sdr044_frozen_m10", cls := "regression", inputs := #[-10.0] },
    { name := "below_zero_guard", cls := "guard", inputs := #[-0.5] },
    { name := "zero_guard", cls := "guard", inputs := #[0.0] },
    { name := "above_zero_guard", cls := "guard", inputs := #[0.5] },
    { name := "sdr047_20C", cls := "regression", inputs := #[20.0] }
  ]

/-- `Legacy.svpPrinted12`: the supplement as printed (12.27; SDR-047). -/
def svpPrinted12Spec : Spec where
  id := "climate.svp_tetens"
  leanDecl := "EEMT.Climate.Legacy.svpPrinted12"
  inputs := #["T_degC"]
  outputs := #["e0_kPa"]
  exact := false
  eval := fun xs => #[Legacy.svpPrinted12 xs[0]!]
  cases := #[
    { name := "zero_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "sdr047_20C", cls := "regression", inputs := #[20.0] },
    { name := "hot_40", cls := "interior", inputs := #[40.0] }
  ]

/-- `Legacy.esGuarded` (reemt.sh:152; SDR-044). -/
def esGuardedSpec : Spec where
  id := "climate.svp_mean"
  leanDecl := "EEMT.Climate.Legacy.esGuarded"
  inputs := #["T_min_degC", "T_max_degC"]
  outputs := #["e_s_kPa"]
  exact := false
  eval := fun xs => #[Legacy.esGuarded xs[0]! xs[1]!]
  cases := #[
    { name := "fao56_example3", cls := "scenario", inputs := #[15.0, 24.5] },
    { name := "sdr044_m5_9", cls := "regression", inputs := #[-5.0, 9.0] },
    { name := "both_frozen", cls := "regression", inputs := #[-10.0, -2.0] },
    { name := "tmin_guard_below", cls := "guard", inputs := #[-0.5, 12.0] },
    { name := "tmin_guard_above", cls := "guard", inputs := #[0.5, 12.0] },
    { name := "mean_guard_below", cls := "guard", inputs := #[-3.0, 2.9] },
    { name := "mean_guard_above", cls := "guard", inputs := #[-3.0, 3.1] }
  ]

/-- `Legacy.vpSTopo` (reemt.sh:173-175): the guarded mean in hPa (SDR-008e). -/
def vpSTopoSpec : Spec where
  id := "climate.svp_mean"
  leanDecl := "EEMT.Climate.Legacy.vpSTopo"
  inputs := #["T_min_degC", "T_max_degC"]
  outputs := #["vp_s_hPa"]
  exact := false
  eval := fun xs => #[Legacy.vpSTopo xs[0]! xs[1]!]
  cases := #[
    { name := "fao56_example3", cls := "scenario", inputs := #[15.0, 24.5] },
    { name := "sdr044_m5_9", cls := "regression", inputs := #[-5.0, 9.0] },
    { name := "equal_5C", cls := "regression", inputs := #[5.0, 5.0] },
    { name := "equal_20C", cls := "regression", inputs := #[20.0, 20.0] }
  ]

/-- `Legacy.vpLocPython` (seaz:371, smoke:602): base-10 form with `+1e-10` (SDR-008c). -/
def vpLocPythonSpec : Spec where
  id := "climate.vapour_pressure_actual_tmin"
  leanDecl := "EEMT.Climate.Legacy.vpLocPython"
  inputs := #["T_min_degC"]
  outputs := #["vp_loc_hPa"]
  exact := false
  eval := fun xs => #[Legacy.vpLocPython xs[0]!]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "sdr008c_5C", cls := "regression", inputs := #[5.0] },
    { name := "equal_20C", cls := "regression", inputs := #[20.0] },
    { name := "lower_bound", cls := "boundary", inputs := #[-40.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[40.0] }
  ]

/-- `Legacy.vpLocReemt` (reemt.sh:171): the misplaced parenthesis (SDR-008c). Domain [-40, 40]
keeps `10^(7.5 T)` finite in binary64. -/
def vpLocReemtSpec : Spec where
  id := "climate.vapour_pressure_actual_tmin"
  leanDecl := "EEMT.Climate.Legacy.vpLocReemt"
  inputs := #["T_min_degC"]
  outputs := #["vp_loc_hPa"]
  exact := false
  eval := fun xs => #[Legacy.vpLocReemt xs[0]!]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "sdr008c_5C", cls := "regression", inputs := #[5.0] },
    { name := "lower_bound", cls := "boundary", inputs := #[-40.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[40.0] }
  ]

/-- `Legacy.svpBase10`: the kernel of row `climate.svp_tetens_base10` (NWS sheet form). -/
def svpBase10Spec : Spec where
  id := "climate.svp_tetens_base10"
  leanDecl := "EEMT.Climate.Legacy.svpBase10"
  inputs := #["T_degC"]
  outputs := #["e0_10_hPa"]
  exact := false
  eval := fun xs => #[Legacy.svpBase10 xs[0]!]
  cases := #[
    { name := "lower_bound", cls := "boundary", inputs := #[-60.0] },
    { name := "ratio_bound_m40", cls := "boundary", inputs := #[-40.0] },
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "sdr008c_5C", cls := "regression", inputs := #[5.0] },
    { name := "ratio_bound_50", cls := "boundary", inputs := #[50.0] },
    { name := "upper_bound", cls := "boundary", inputs := #[60.0] }
  ]

/-- `Legacy.solarIndexProxy`: the kernel of row `climate.solar_index_domain_mean_proxy`. -/
def solarIndexProxySpec : Spec where
  id := "climate.solar_index_domain_mean_proxy"
  leanDecl := "EEMT.Climate.Legacy.solarIndexProxy"
  inputs := #["S_topo_Wh_m2", "S_topo_domain_mean_Wh_m2"]
  outputs := #["S_proxy"]
  exact := true
  eval := fun xs => #[Legacy.solarIndexProxy xs[0]! xs[1]!]
  cases := #[
    { name := "mean_zero_branch", cls := "guard", inputs := #[5000.0, 0.0] },
    { name := "mean_at_eps_branch", cls := "guard", inputs := #[5000.0, 0.0000000001] },
    { name := "mean_above_eps_clip_high", cls := "guard", inputs := #[5000.0, 0.0000000002] },
    { name := "equal_to_mean", cls := "anchor", inputs := #[150000.0, 150000.0] },
    { name := "sdr009_south_slope", cls := "regression", inputs := #[120000.0, 100000.0] },
    { name := "clip_low", cls := "guard", inputs := #[500.0, 100000.0] },
    { name := "just_above_clip_low", cls := "guard", inputs := #[1001.0, 100000.0] },
    { name := "shaded_zero", cls := "boundary", inputs := #[0.0, 100000.0] }
  ]

/-- `Legacy.tmaxTopoReemt` (reemt.sh:158). -/
def tmaxTopoReemtSpec : Spec where
  id := "climate.topo_temperature"
  leanDecl := "EEMT.Climate.Legacy.tmaxTopoReemt"
  inputs := #["T_max_loc_degC", "S_i"]
  outputs := #["T_max_topo_degC"]
  exact := true
  eval := fun xs => #[Legacy.tmaxTopoReemt xs[0]! xs[1]!]
  cases := #[
    { name := "flat_equivalent", cls := "anchor", inputs := #[20.0, 1.0] },
    { name := "order_reversal_s0_3", cls := "regression", inputs := #[7.0, 0.3] },
    { name := "topo_south", cls := "interior", inputs := #[20.0, 1.4] }
  ]

/-- `Legacy.tmeanTopoSeaz` (seaz_eemt_streaming.py:367). -/
def tmeanTopoSeazSpec : Spec where
  id := "climate.topo_temperature"
  leanDecl := "EEMT.Climate.Legacy.tmeanTopoSeaz"
  inputs := #["T_min_loc_degC", "T_max_loc_degC", "S_i"]
  outputs := #["T_mean_topo_degC"]
  exact := true
  eval := fun xs => #[Legacy.tmeanTopoSeaz xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "flat_equivalent", cls := "anchor", inputs := #[5.0, 20.0, 1.0] },
    { name := "order_reversal_s0_3", cls := "regression", inputs := #[5.0, 7.0, 0.3] },
    { name := "topo_south", cls := "interior", inputs := #[5.0, 20.0, 1.4] }
  ]

/-- `Legacy.mVp` (reemt.sh:167): identical to the canonical `svpSlopeFit` (SDR-045 S). -/
def mVpSpec : Spec where
  id := "climate.svp_slope_exp_fit"
  leanDecl := "EEMT.Climate.Legacy.mVp"
  inputs := #["T_degC"]
  outputs := #["Delta_kPa_per_K"]
  exact := false
  eval := fun xs => #[Legacy.mVp xs[0]!]
  cases := #[
    { name := "zero_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "sdr045_6_25C", cls := "regression", inputs := #[6.25] }
  ]

/-- `Legacy.gPsy` (reemt.sh:165 as a function of `P`; SDR-008a). -/
def gPsySpec : Spec where
  id := "climate.psychrometric_constant"
  leanDecl := "EEMT.Climate.Legacy.gPsy"
  inputs := #["P_kPa"]
  outputs := #["g_psy"]
  exact := true
  eval := fun xs => #[Legacy.gPsy xs[0]!]
  cases := #[
    { name := "sea_level", cls := "interior", inputs := #[101.3] },
    { name := "sdr008a_2500m", cls := "regression", inputs := #[75.0] }
  ]

/-- `Legacy.pressureReemt` (reemt.sh:165 pressure, 0.00649; SDR-008g). -/
def pressureReemtSpec : Spec where
  id := "climate.pressure_fao56"
  leanDecl := "EEMT.Climate.Legacy.pressureReemt"
  inputs := #["z_m"]
  outputs := #["P_kPa"]
  exact := false
  eval := fun xs => #[Legacy.pressureReemt xs[0]!]
  cases := #[
    { name := "sea_level_anchor", cls := "anchor", inputs := #[0.0] },
    { name := "saguaro_800m", cls := "interior", inputs := #[800.0] },
    { name := "sdr008g_2500m", cls := "regression", inputs := #[2500.0] },
    { name := "high_4000m", cls := "interior", inputs := #[4000.0] }
  ]

/-- `Legacy.pressureIsoReemt` (reemt.sh:177 numerator, molar mass 0.289644; SDR-043). -/
def pressureIsoReemtSpec : Spec where
  id := "climate.pressure_isothermal"
  leanDecl := "EEMT.Climate.Legacy.pressureIsoReemt"
  inputs := #["z_m"]
  outputs := #["p_Pa"]
  exact := false
  eval := fun xs => #[Legacy.pressureIsoReemt xs[0]!]
  cases := #[
    { name := "sea_level", cls := "anchor", inputs := #[0.0] },
    { name := "z_1500m", cls := "interior", inputs := #[1500.0] },
    { name := "sdr043_2500m", cls := "regression", inputs := #[2500.0] }
  ]

/-- `Legacy.rhoA` (reemt.sh:177 divisor; `p` in Pa; SDR-008d). `T = 0` is a pole: guard cases on
both sides only. -/
def rhoASpec : Spec where
  id := "climate.air_density"
  leanDecl := "EEMT.Climate.Legacy.rhoA"
  inputs := #["p_Pa", "T_degC"]
  outputs := #["rho_a_kg_m3"]
  exact := true
  eval := fun xs => #[Legacy.rhoA xs[0]! xs[1]!]
  cases := #[
    { name := "sdr008d_2500m_12_5C", cls := "regression", inputs := #[75000.0, 12.5] },
    { name := "legacy_pole_guard_below", cls := "guard", inputs := #[90000.0, -0.5] },
    { name := "legacy_pole_guard_above", cls := "guard", inputs := #[90000.0, 0.5] },
    { name := "warm_1500m", cls := "interior", inputs := #[84800.0, 25.0] }
  ]

/-- `Legacy.rhoAReemt` (reemt.sh:177 as written: elevation and mean temperature in). -/
def rhoAReemtSpec : Spec where
  id := "climate.air_density"
  leanDecl := "EEMT.Climate.Legacy.rhoAReemt"
  inputs := #["z_m", "T_degC"]
  outputs := #["rho_a_kg_m3"]
  exact := false
  eval := fun xs => #[Legacy.rhoAReemt xs[0]! xs[1]!]
  cases := #[
    { name := "sdr008d_2500m_12_5C", cls := "regression", inputs := #[2500.0, 12.5] },
    { name := "crossing_2500m", cls := "guard", inputs := #[2500.0, 0.07] },
    { name := "crossing_800m", cls := "guard", inputs := #[800.0, 0.43] },
    { name := "negative_mean_temperature", cls := "guard", inputs := #[800.0, -5.0] }
  ]

def climateLegacyFamily : Family := { name := "climate_legacy", specs := #[
  lapseReemtSpec, tmeanReemtSpec, svpGuardedSpec, svpPrinted12Spec, esGuardedSpec, vpSTopoSpec,
  vpLocPythonSpec, vpLocReemtSpec, svpBase10Spec, solarIndexProxySpec, tmaxTopoReemtSpec,
  tmeanTopoSeazSpec, mVpSpec, gPsySpec, pressureReemtSpec, pressureIsoReemtSpec, rhoASpec,
  rhoAReemtSpec] }

end EEMT.RefVec
