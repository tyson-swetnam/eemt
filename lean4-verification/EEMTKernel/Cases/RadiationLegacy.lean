-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Cases.Radiation
import EEMTKernel.RadiationLegacy
/-!
# Legacy reference vectors for the `radiation` family (`radiation_legacy.json`)

Test oracles for the legacy code that approved decisions replace (EEMTKernel.RadiationLegacy).
Each spec keeps the canonical row id; the row's `lean.legacy_refvec` entry with the same kernel
supplies inputs, outputs, domain and tolerance. The regression cases are the points where the
canonical and the legacy value differ (divergence theorems in `EEMTVerify.Radiation`).
-/
namespace EEMT.RefVec
open EEMT.Radiation

private def c (name cls : String) (xs : Array Float) : Case := { name, cls, inputs := xs }

/-- SDR-021: the rsun chain (the `90 - c` / `450 - c` aspect conversion, then the Jenco kernel). -/
def rsunPipelineCosIncidenceSpec : Spec where
  id := "radiation.cos_incidence"
  leanDecl := "EEMT.Radiation.Legacy.rsunPipelineCosIncidence"
  inputs := #["lat_rad", "decl_rad", "T_rad", "gamma_rad", "AN_rad"]
  outputs := #["s0"]
  exact := false
  eval := fun xs => #[Legacy.rsunPipelineCosIncidence xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    c "south30_noon_day355" "regression" #[0.5674, -0.4091, 0.0, 0.5235987755982988, 3.141592653589793],
    c "north30_noon_day355" "regression" #[0.5674, -0.4091, 0.0, 0.5235987755982988, 0.3],
    c "witness_lat30_slope30_aspect45" "regression" #[0.5235987755982988, 0.0, 0.0, 0.5235987755982988, 0.7853981633974483],
    c "east30_morning" "regression" #[0.5674, 0.4091, -1.0, 0.5235987755982988, 1.4],
    c "flat" "anchor" #[0.5674, 0.4091, 0.3, 0.0, 2.0]]

/-- SDR-021: rsun's `|slope| < 1e-6` horizontal predicate. -/
def rsunFlatSpec : Spec where
  id := "radiation.horizontal_branch_predicate"
  leanDecl := "EEMT.Radiation.Legacy.rsunFlat"
  inputs := #["gamma_rad"]
  outputs := #["flat"]
  exact := true
  eval := fun xs => #[Legacy.rsunFlat xs[0]!]
  cases := #[c "slope0" "guard" #[0.0], c "slope_1e_7_differs" "regression" #[0.0000001],
    c "slope_1e_6" "guard" #[0.000001], c "slope_0_1" "interior" #[0.1]]

/-- SDR-030: rsun CPU/CUDA ceil rule and while loop. -/
def rsunSampleTimesSpec : Spec where
  id := "radiation.daily_sample_times"
  leanDecl := "EEMT.Radiation.Legacy.rsunSampleTimes"
  inputs := #["step_h", "t_sr_h", "t_ss_h"]
  outputs := #["t_first_h", "n_samples", "t_last_h"]
  exact := false
  eval := fun xs =>
    #[Legacy.rsunFirstSampleTime xs[0]! xs[1]!, Legacy.rsunSampleCount xs[0]! xs[1]! xs[2]!,
      (Legacy.rsunSampleTimes xs[0]! xs[1]! xs[2]!).foldl (fun _ t => t) (Legacy.rsunFirstSampleTime xs[0]! xs[1]!)]
  cases := #[c "day355_step0_5" "regression" #[0.5, 7.0693, 16.9307],
    c "day172_step0_5_count29" "regression" #[0.5, 4.9306, 19.0694],
    c "two_samples_witness" "regression" #[1.0, 6.4, 7.6], c "integer_sunrise" "regression" #[0.5, 6.0, 18.0]]

/-- SDR-017: the legacy pipelines pass the minutes value as r.sun's step in hours. -/
def legacyStepDailySpec : Spec where
  id := "radiation.daily_irradiation"
  leanDecl := "EEMT.Radiation.Legacy.stepHoursAsPassed"
  inputs := #["step_min", "t_sr_h", "t_ss_h", "G_peak_W_m2"]
  outputs := #["H_Wh_m2"]
  exact := false
  eval := fun xs =>
    let dt := Legacy.stepHoursAsPassed xs[0]!
    #[dailyIrradiation dt (synthAlt xs[1]! xs[2]!) (synthG xs[1]! xs[2]! xs[3]!) (sampleTimes dt xs[1]! xs[2]!)]
  cases := #[c "step15_day355" "regression" #[15.0, 7.0693, 16.9307, 900.0],
    c "step15_late_sunrise_night_sample" "regression" #[15.0, 7.6, 16.4, 900.0]]

/-- SDR-026: the notebook slope factor fed the South-origin azimuth. -/
def legacyNbSlopeFactorSpec : Spec where
  id := "radiation.nb_slope_radiation_factor"
  leanDecl := "EEMT.Radiation.Legacy.nbSlopeFactor"
  inputs := #["h_rad", "beta_rad", "aspect_rad", "AN_rad"]
  outputs := #["f"]
  exact := false
  eval := fun xs => #[Legacy.nbSlopeFactor xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[c "south_slope_sun_south" "regression" #[1.0, 0.5235987755982988, 3.141592653589793, 3.141592653589793],
    c "north_slope_sun_south" "regression" #[0.5235987755982988, 0.5235987755982988, 0.0, 3.141592653589793],
    c "night" "guard" #[-0.1, 0.5235987755982988, 3.141592653589793, 3.141592653589793]]

def radiationLegacyFamily : Family := { name := "radiation_legacy", specs := #[
  rsunPipelineCosIncidenceSpec, rsunFlatSpec, rsunSampleTimesSpec, legacyStepDailySpec,
  legacyNbSlopeFactorSpec] }

end EEMT.RefVec
