-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Time
import EEMTKernel.TimeLegacy
import EEMTKernel.Climate
import EEMTKernel.RefVec
/-!
# Reference-vector cases for the `time` family

Index inputs (month, day of year, year, calendar code) are carried as binary64 integers and
converted with `Float.toUInt64`. Calendar code: 0 = non-leap, 1 = leap (366 days),
2 = Daymet leap year (365 days, December 31 dropped). Aggregation kernels are exercised on the
linear daily series `x_d = a + b·d` (`d` the 1-based day of year), so that the index set of each
month is visible in the result (a constant series counts days; the slope locates them).
-/
namespace EEMT.RefVec
open EEMT.Time

/-- Calendar code to calendar. -/
def calOfCode (x : Float) : Cal :=
  if x < 0.5 then .nonLeap else if x < 1.5 then .leap else .daymetLeap

/-- A binary64 integer input as a natural number. -/
def natOf (x : Float) : Nat := x.toUInt64.toNat

/-- The linear daily series `x_d = a + b·d`. -/
def linSeries (a b : Float) : Nat → Float := fun d => a + b * natE d

private def mcase (n : String) (cls : String) (xs : List Float) : Case :=
  { name := n, cls := cls, inputs := xs.toArray }

/-- Twelve month cases (input: month). -/
private def monthCases (reg : Nat) (regName : String) : Array Case :=
  ((List.range' 1 12).map fun m =>
    mcase s!"month_{m}" (if m == 1 || m == 12 then "boundary" else "interior") [m.toFloat]
  ).toArray.push (mcase regName "regression" [reg.toFloat])

def monthDaysNonLeapSpec : Spec where
  id := "time.month_days_nonleap"
  leanDecl := "EEMT.Time.monthDaysNonLeap"
  inputs := #["month"]
  outputs := #["days"]
  exact := true
  eval := fun xs => #[monthDaysNonLeap (natOf xs[0]!)]
  cases := monthCases 5 "sdr018_may_31_days"

def monthDaysLeapSpec : Spec where
  id := "time.month_days_leap"
  leanDecl := "EEMT.Time.monthDaysLeap"
  inputs := #["month"]
  outputs := #["days"]
  exact := true
  eval := fun xs => #[monthDaysLeap (natOf xs[0]!)]
  cases := monthCases 2 "sdr018_february_29_days"

def monthDaysDaymetLeapSpec : Spec where
  id := "time.month_days_daymet_leap"
  leanDecl := "EEMT.Time.monthDaysDaymetLeap"
  inputs := #["month"]
  outputs := #["days"]
  exact := true
  eval := fun xs => #[monthDaysDaymetLeap (natOf xs[0]!)]
  cases := monthCases 12 "sdr018_december_30_days"

def isLeapYearSpec : Spec where
  id := "time.is_leap_year"
  leanDecl := "EEMT.Time.isLeapYear"
  inputs := #["year"]
  outputs := #["leap"]
  exact := true
  eval := fun xs => #[isLeapYear (natOf xs[0]!)]
  cases := #[
    mcase "first_daymet_year_1950" "boundary" [1950.0],
    mcase "div4_1980" "interior" [1980.0],
    mcase "nonleap_1999" "interior" [1999.0],
    mcase "div400_2000_leap" "guard" [2000.0],
    mcase "s1_fixture_2020" "regression" [2020.0],
    mcase "nonleap_2023" "interior" [2023.0],
    mcase "leap_2024" "interior" [2024.0],
    mcase "century_2100_not_leap" "boundary" [2100.0]]

def monthRangeSpec : Spec where
  id := "time.month_doy_range"
  leanDecl := "EEMT.Time.monthRange"
  inputs := #["calendar", "month"]
  outputs := #["first_doy", "last_doy"]
  exact := true
  eval := fun xs => let r := monthRange (calOfCode xs[0]!) (natOf xs[1]!); #[r.1, r.2]
  cases := Id.run do
    let mut cs := #[]
    for c in [0, 1, 2] do
      for m in List.range' 1 12 do
        let cls := if c == 0 && m == 5 then "regression"
          else if m == 1 || m == 12 then "boundary" else "interior"
        cs := cs.push (mcase s!"cal{c}_month_{m}" cls [c.toFloat, m.toFloat])
    return cs

def doyToMonthSpec : Spec where
  id := "time.doy_to_month"
  leanDecl := "EEMT.Time.doyToMonth"
  inputs := #["calendar", "doy"]
  outputs := #["month"]
  exact := true
  eval := fun xs => #[doyToMonth (calOfCode xs[0]!) (natOf xs[1]!)]
  cases := #[
    mcase "nonleap_first_day" "boundary" [0.0, 1.0],
    mcase "nonleap_jan31" "guard" [0.0, 31.0],
    mcase "nonleap_feb1" "guard" [0.0, 32.0],
    mcase "nonleap_doy59" "guard" [0.0, 59.0],
    mcase "nonleap_doy60_mar1" "guard" [0.0, 60.0],
    mcase "nonleap_doy151_may31" "regression" [0.0, 151.0],
    mcase "nonleap_doy152_jun1" "guard" [0.0, 152.0],
    mcase "nonleap_doy200" "interior" [0.0, 200.0],
    mcase "nonleap_last_day" "boundary" [0.0, 365.0],
    mcase "leap_doy60_feb29" "guard" [1.0, 60.0],
    mcase "leap_doy61_mar1" "guard" [1.0, 61.0],
    mcase "leap_doy366_dec31" "boundary" [1.0, 366.0],
    mcase "daymet_leap_doy60_feb29" "regression" [2.0, 60.0],
    mcase "daymet_leap_doy91_mar31" "regression" [2.0, 91.0],
    mcase "daymet_leap_doy152_may31" "regression" [2.0, 152.0],
    mcase "daymet_leap_doy335_nov30" "regression" [2.0, 335.0],
    mcase "daymet_leap_doy336_dec1" "guard" [2.0, 336.0],
    mcase "daymet_leap_last_day_dec30" "boundary" [2.0, 365.0]]

def solarDaySpec : Spec where
  id := "time.solar_day_index"
  leanDecl := "EEMT.Time.solarDayOfYday"
  inputs := #["yday"]
  outputs := #["rsun_day"]
  exact := true
  eval := fun xs => #[solarDayOfYday (natOf xs[0]!)]
  cases := #[
    mcase "first_day" "boundary" [1.0], mcase "doy59" "interior" [59.0],
    mcase "doy60_feb29_in_leap_years" "regression" [60.0], mcase "doy151" "interior" [151.0],
    mcase "last_day" "boundary" [365.0]]

/-- Cases for kernels of the daily series `(a, b, calendar, month)`. -/
private def seriesMonthCases : Array Case := #[
  mcase "const1_nonleap_jan" "boundary" [1.0, 0.0, 0.0, 1.0],
  mcase "const1_nonleap_feb" "interior" [1.0, 0.0, 0.0, 2.0],
  mcase "const1_nonleap_may_sdr018" "regression" [1.0, 0.0, 0.0, 5.0],
  mcase "const1_nonleap_dec" "boundary" [1.0, 0.0, 0.0, 12.0],
  mcase "const1_leap_feb" "interior" [1.0, 0.0, 1.0, 2.0],
  mcase "const1_leap_dec" "boundary" [1.0, 0.0, 1.0, 12.0],
  mcase "const1_daymet_leap_feb" "interior" [1.0, 0.0, 2.0, 2.0],
  mcase "const1_daymet_leap_dec" "regression" [1.0, 0.0, 2.0, 12.0],
  mcase "doy_nonleap_may" "regression" [0.0, 1.0, 0.0, 5.0],
  mcase "doy_nonleap_jun" "interior" [0.0, 1.0, 0.0, 6.0],
  mcase "doy_daymet_leap_mar" "regression" [0.0, 1.0, 2.0, 3.0],
  mcase "irradiation_like_nonleap_jul" "interior" [6500.0, 2.5, 0.0, 7.0],
  mcase "negative_slope_leap_nov" "interior" [-12.5, -0.75, 1.0, 11.0]]

def monthlySumSpec : Spec where
  id := "time.monthly_sum"
  leanDecl := "EEMT.Time.monthlySum"
  inputs := #["a", "b", "calendar", "month"]
  outputs := #["sum"]
  exact := false
  eval := fun xs => #[monthlySum (calOfCode xs[2]!) (linSeries xs[0]! xs[1]!) (natOf xs[3]!)]
  cases := seriesMonthCases

def monthlyMeanSpec : Spec where
  id := "time.monthly_mean"
  leanDecl := "EEMT.Time.monthlyMean"
  inputs := #["a", "b", "calendar", "month"]
  outputs := #["mean"]
  exact := false
  eval := fun xs => #[monthlyMean (calOfCode xs[2]!) (linSeries xs[0]! xs[1]!) (natOf xs[3]!)]
  cases := seriesMonthCases

def annualSumSpec : Spec where
  id := "time.annual_sum"
  leanDecl := "EEMT.Time.annualSum"
  inputs := #["a", "b", "calendar"]
  outputs := #["sum"]
  exact := false
  eval := fun xs => #[annualSum (calOfCode xs[2]!) (linSeries xs[0]! xs[1]!)]
  cases := #[
    mcase "const1_nonleap_365" "anchor" [1.0, 0.0, 0.0],
    mcase "const1_leap_366" "anchor" [1.0, 0.0, 1.0],
    mcase "const1_daymet_leap_365" "anchor" [1.0, 0.0, 2.0],
    mcase "doy_nonleap_sdr018" "regression" [0.0, 1.0, 0.0],
    mcase "doy_daymet_leap" "interior" [0.0, 1.0, 2.0],
    mcase "precip_like_nonleap" "interior" [1.25, 0.01, 0.0]]

private def mnames : Array String :=
  #["m1", "m2", "m3", "m4", "m5", "m6", "m7", "m8", "m9", "m10", "m11", "m12"]

/-- The monthly-means function of a 13-input vector `(calendar, m1..m12)`. -/
def monthsOf (xs : Array Float) : Nat → Float := fun m => if 1 ≤ m ∧ m ≤ 12 then xs[m]! else 0.0

private def seasonal : List Float := [-5.0, -4.0, 0.0, 4.0, 9.0, 14.0, 17.0, 16.0, 12.0, 6.0, 0.0, -4.0]

def annualMeanWeightedSpec : Spec where
  id := "time.annual_mean_weighted"
  leanDecl := "EEMT.Time.annualMeanWeighted"
  inputs := #["calendar"] ++ mnames
  outputs := #["mean"]
  exact := false
  eval := fun xs => #[annualMeanWeighted (calOfCode xs[0]!) (monthsOf xs)]
  cases := #[
    mcase "const_10_nonleap" "anchor" (0.0 :: List.replicate 12 10.0),
    mcase "feb_only_nonleap_sdr039" "regression"
      [0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    mcase "feb_only_daymet_leap" "regression"
      [2.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    mcase "seasonal_nonleap" "interior" (0.0 :: seasonal),
    mcase "seasonal_leap" "interior" (1.0 :: seasonal),
    mcase "seasonal_daymet_leap" "interior" (2.0 :: seasonal),
    mcase "cold_bound_m60" "boundary" (0.0 :: List.replicate 12 (-60.0)),
    mcase "hot_bound_60" "boundary" (0.0 :: List.replicate 12 60.0)]

def annualRateToPeriodSpec : Spec where
  id := "time.annual_rate_to_period"
  leanDecl := "EEMT.Time.annualRateToPeriod"
  inputs := #["R", "n_days", "N_days"]
  outputs := #["amount"]
  exact := true
  eval := fun xs => #[annualRateToPeriod xs[0]! xs[1]! xs[2]!]
  cases := #[
    mcase "zero_rate" "boundary" [0.0, 31.0, 365.0],
    mcase "one_day" "boundary" [1000.0, 1.0, 365.0],
    mcase "january_sdr002" "regression" [1500.0, 31.0, 365.0],
    mcase "february" "interior" [1500.0, 28.0, 365.0],
    mcase "whole_year" "anchor" [1500.0, 365.0, 365.0],
    mcase "leap_feb_366" "interior" [1500.0, 29.0, 366.0],
    mcase "leap_year_over_365" "guard" [1500.0, 366.0, 365.0],
    mcase "max_rate_whole_leap_year" "boundary" [3000.0, 366.0, 366.0]]

def secondsPerDaysSpec : Spec where
  id := "time.seconds_per_period"
  leanDecl := "EEMT.Time.secondsPerDays"
  inputs := #["n_days"]
  outputs := #["seconds"]
  exact := true
  eval := fun xs => #[secondsPerDays xs[0]!]
  cases := #[
    mcase "zero" "boundary" [0.0], mcase "one_day" "anchor" [1.0],
    mcase "february" "interior" [28.0], mcase "docs_30_4_sdr023" "regression" [30.4],
    mcase "long_month" "interior" [31.0], mcase "year_365" "anchor" [365.0],
    mcase "year_366" "boundary" [366.0]]

def periodTotalToFluxSpec : Spec where
  id := "time.period_total_to_flux"
  leanDecl := "EEMT.Time.periodTotalToFlux"
  inputs := #["X", "n_days"]
  outputs := #["flux"]
  exact := true
  eval := fun xs => #[periodTotalToFlux xs[0]! xs[1]!]
  cases := #[
    mcase "zero_total" "boundary" [0.0, 31.0],
    mcase "one_day" "boundary" [86.4, 1.0],
    mcase "hess_table1_133mm_month" "regression" [133.0, 30.416666666666668],
    mcase "january_100" "interior" [100.0, 31.0],
    mcase "february_100" "interior" [100.0, 28.0],
    mcase "negative_total" "interior" [-50.0, 30.0],
    mcase "annual_1000_365" "interior" [1000.0, 365.0],
    mcase "annual_1000_366" "boundary" [1000.0, 366.0]]

def fluxToPeriodEnergySpec : Spec where
  id := "time.flux_to_period_energy"
  leanDecl := "EEMT.Time.fluxToPeriodEnergyMJ"
  inputs := #["Phi_W_m2", "n_days"]
  outputs := #["E_MJ_m2"]
  exact := true
  eval := fun xs => #[fluxToPeriodEnergyMJ xs[0]! xs[1]!]
  cases := #[
    mcase "zero_flux" "boundary" [0.0, 365.0],
    mcase "one_wm2_year_31_536_sdr023" "regression" [1.0, 365.0],
    mcase "one_wm2_leap_year" "boundary" [1.0, 366.0],
    mcase "one_wm2_january_0_0864x31" "anchor" [1.0, 31.0],
    mcase "threshold_70mj" "interior" [2.2196854,  365.0],
    mcase "eemt_like_month" "interior" [5.5, 30.0],
    mcase "negative_flux_day" "interior" [-3.0, 1.0]]

def stepEnergySpec : Spec where
  id := "time.power_time_energy"
  leanDecl := "EEMT.Time.stepEnergyWh"
  inputs := #["Phi_W_m2", "dt_h"]
  outputs := #["E_Wh_m2"]
  exact := true
  eval := fun xs => #[stepEnergyWh xs[0]! xs[1]!]
  cases := #[
    mcase "zero_irradiance" "boundary" [0.0, 0.25],
    mcase "quarter_hour_sdr017" "regression" [800.0, 0.25],
    mcase "one_minute" "boundary" [800.0, 0.016666666666666666],
    mcase "half_hour" "interior" [432.1, 0.5],
    mcase "one_hour_max" "boundary" [1367.0, 1.0]]

def stepMinutesSpec : Spec where
  id := "time.step_minutes_to_hours"
  leanDecl := "EEMT.Time.stepMinutesToHours"
  inputs := #["step_minutes"]
  outputs := #["step_hours"]
  exact := true
  eval := fun xs => #[stepMinutesToHours xs[0]!]
  cases := #[
    mcase "one_minute" "boundary" [1.0], mcase "three_minutes" "interior" [3.0],
    mcase "default_15_sdr017" "regression" [15.0], mcase "thirty" "interior" [30.0],
    mcase "fortyfive" "interior" [45.0], mcase "sixty" "boundary" [60.0]]

def whToJSpec : Spec where
  id := "time.wh_to_j"
  leanDecl := "EEMT.Time.whToJ"
  inputs := #["E_Wh"]
  outputs := #["E_J"]
  exact := true
  eval := fun xs => #[whToJ xs[0]!]
  cases := #[
    mcase "zero" "anchor" [0.0], mcase "one" "anchor" [1.0],
    mcase "daily_glob_rad" "interior" [6543.21], mcase "negative" "interior" [-12.5],
    mcase "mcn_day151_sdr022" "regression" [8780.8],
    mcase "lower" "boundary" [-10000000.0], mcase "upper" "boundary" [10000000.0]]

def jToMJSpec : Spec where
  id := "time.j_to_mj"
  leanDecl := "EEMT.Time.jToMJ"
  inputs := #["E_J"]
  outputs := #["E_MJ"]
  exact := true
  eval := fun xs => #[jToMJ xs[0]!]
  cases := #[
    mcase "zero" "anchor" [0.0], mcase "one_mj" "anchor" [1000000.0],
    mcase "monthly_e_bio_sdr040" "regression" [123456789.0], mcase "negative" "interior" [-2500.0],
    mcase "lower" "boundary" [-1000000000000.0], mcase "upper" "boundary" [1000000000000.0]]

def whToMJSpec : Spec where
  id := "time.wh_to_mj"
  leanDecl := "EEMT.Time.whToMJ"
  inputs := #["E_Wh"]
  outputs := #["E_MJ"]
  exact := false
  eval := fun xs => #[whToMJ xs[0]!]
  cases := #[
    mcase "zero" "anchor" [0.0], mcase "one" "interior" [1.0],
    mcase "daily_glob_rad" "interior" [6543.21], mcase "annual_sum" "interior" [2000000.0],
    mcase "mcn_annual_sdr022" "regression" [2235276.0],
    mcase "lower" "boundary" [-10000000.0], mcase "upper" "boundary" [10000000.0]]

def depthToArealMassSpec : Spec where
  id := "time.depth_to_areal_mass"
  leanDecl := "EEMT.Time.depthMmToArealMass"
  inputs := #["rho_w", "h_mm"]
  outputs := #["m_kg_m2"]
  exact := true
  eval := fun xs => #[depthMmToArealMass xs[0]! xs[1]!]
  cases := #[
    mcase "canonical_zero" "boundary" [1000.0, 0.0],
    mcase "canonical_1mm_sdr038" "regression" [1000.0, 1.0],
    mcase "canonical_monthly_precip" "interior" [1000.0, 87.3],
    mcase "canonical_negative_peff" "interior" [1000.0, -12.0],
    mcase "density_20C" "interior" [998.2, 100.0],
    mcase "density_lower" "boundary" [990.0, 100.0]]

def mmToMSpec : Spec where
  id := "time.mm_to_m"
  leanDecl := "EEMT.Time.mmToM"
  inputs := #["h_mm"]
  outputs := #["h_m"]
  exact := true
  eval := fun xs => #[mmToM xs[0]!]
  cases := #[mcase "zero" "anchor" [0.0], mcase "one_mm" "interior" [1.0],
    mcase "peff_100mm_sdr038" "regression" [100.0],
    mcase "annual_precip" "interior" [650.0], mcase "negative" "interior" [-3.5],
    mcase "lower" "boundary" [-100000.0], mcase "upper" "boundary" [100000.0]]

def cmToMmSpec : Spec where
  id := "time.cm_to_mm"
  leanDecl := "EEMT.Time.cmToMm"
  inputs := #["h_cm"]
  outputs := #["h_mm"]
  exact := true
  eval := fun xs => #[cmToMm xs[0]!]
  cases := #[mcase "zero" "anchor" [0.0], mcase "one_cm" "interior" [1.0],
    mcase "hamon_like_sdr007" "regression" [7.3], mcase "negative" "interior" [-0.25],
    mcase "lower" "boundary" [-10000.0], mcase "upper" "boundary" [10000.0]]

def gToKgSpec : Spec where
  id := "time.g_to_kg"
  leanDecl := "EEMT.Time.gToKg"
  inputs := #["m_g"]
  outputs := #["m_kg"]
  exact := true
  eval := fun xs => #[gToKg xs[0]!]
  cases := #[mcase "zero" "anchor" [0.0], mcase "one_kg" "anchor" [1000.0],
    mcase "lieth_npp_sdr003" "regression" [1846.0], mcase "negative" "interior" [-250.0],
    mcase "lower" "boundary" [-100000.0], mcase "upper" "boundary" [100000.0]]

def celsiusToKelvinSpec : Spec where
  id := "time.celsius_to_kelvin"
  leanDecl := "EEMT.Time.celsiusToKelvin"
  inputs := #["t_degC"]
  outputs := #["T_K"]
  exact := true
  eval := fun xs => #[celsiusToKelvin xs[0]!]
  cases := #[
    mcase "absolute_zero" "boundary" [-273.15], mcase "pipeline_low" "interior" [-60.0],
    mcase "freezing" "guard" [0.0], mcase "typical" "interior" [15.0],
    mcase "warm_sdr006" "regression" [25.0], mcase "pipeline_high" "boundary" [60.0]]

def daylToHoursSpec : Spec where
  id := "time.daymet_dayl_hours"
  leanDecl := "EEMT.Time.daylToHours"
  inputs := #["dayl_s"]
  outputs := #["H_h"]
  exact := true
  eval := fun xs => #[daylToHours xs[0]!]
  cases := #[
    mcase "polar_night" "boundary" [0.0],
    mcase "daymet_2020_yday1" "regression" [34645.92],
    mcase "equinox_12h" "anchor" [43200.0],
    mcase "summer_14_4h" "interior" [51840.0],
    mcase "polar_day" "boundary" [86400.0]]

def depthRateSpec : Spec where
  id := "time.depth_per_period_to_rate"
  leanDecl := "EEMT.Time.depthPerPeriodToRate"
  inputs := #["h_mm", "n_days"]
  outputs := #["q_m_s"]
  exact := true
  eval := fun xs => #[depthPerPeriodToRate xs[0]! xs[1]!]
  cases := #[
    mcase "zero" "boundary" [0.0, 30.0],
    mcase "one_mm_per_day" "anchor" [1.0, 1.0],
    mcase "monthly_pet_sdr042" "regression" [120.0, 31.0],
    mcase "february" "interior" [55.5, 28.0],
    mcase "annual" "boundary" [650.0, 366.0],
    mcase "negative" "interior" [-20.0, 30.0]]

/-- `time.pa_to_kpa` (SDR-008): the shared kernel `EEMT.Climate.paToKPa`. -/
def paToKPaTimeSpec : Spec where
  id := "time.pa_to_kpa"
  leanDecl := "EEMT.Climate.paToKPa"
  inputs := #["p_Pa"]
  outputs := #["p_kPa"]
  exact := true
  eval := fun xs => #[EEMT.Climate.paToKPa xs[0]!]
  cases := #[
    mcase "zero" "boundary" [0.0], mcase "daymet_vp_typical" "interior" [480.0],
    mcase "magnus_ref_610_8" "anchor" [610.8], mcase "docs_611" "regression" [611.0],
    mcase "humid_vp" "interior" [2338.0], mcase "standard_atmosphere" "anchor" [101325.0],
    mcase "upper" "boundary" [120000.0]]

/-- `time.pa_to_hpa` (SDR-008). -/
def paToHPaSpec : Spec where
  id := "time.pa_to_hpa"
  leanDecl := "EEMT.Time.paToHPa"
  inputs := #["p_Pa"]
  outputs := #["p_hPa"]
  exact := true
  eval := fun xs => #[paToHPa xs[0]!]
  cases := #[
    mcase "zero" "boundary" [0.0], mcase "daymet_vp_typical" "interior" [480.0],
    mcase "magnus_ref_610_8" "anchor" [610.8], mcase "tetens_611" "regression" [611.0],
    mcase "humid_vp" "interior" [2338.0], mcase "standard_atmosphere" "interior" [101325.0],
    mcase "upper" "boundary" [120000.0]]

def timeFamily : Family := { name := "time", specs := #[
  monthDaysNonLeapSpec, monthDaysLeapSpec, monthDaysDaymetLeapSpec, isLeapYearSpec,
  monthRangeSpec, doyToMonthSpec, solarDaySpec, monthlySumSpec, monthlyMeanSpec, annualSumSpec,
  annualMeanWeightedSpec, annualRateToPeriodSpec, secondsPerDaysSpec, periodTotalToFluxSpec,
  fluxToPeriodEnergySpec, stepEnergySpec, stepMinutesSpec, whToJSpec, jToMJSpec, whToMJSpec,
  depthToArealMassSpec, mmToMSpec, cmToMmSpec, gToKgSpec, celsiusToKelvinSpec, daylToHoursSpec,
  depthRateSpec, paToKPaTimeSpec, paToHPaSpec] }

/-! ## Legacy oracles (`time_legacy.json`; tolerance and domain from `lean.legacy_refvec`) -/

def legacyMonthRangeSpec : Spec where
  id := "time.month_doy_range"
  leanDecl := "EEMT.Time.Legacy.monthRangeSol"
  inputs := #["month"]
  outputs := #["first_doy", "last_doy"]
  exact := true
  eval := fun xs => let r := Legacy.monthRangeSol (natOf xs[0]!); #[r.1, r.2]
  cases := monthCases 5 "sdr018_may_ends_150"

private def legacySeriesCases : Array Case := #[
  mcase "const1_jan" "boundary" [1.0, 0.0, 1.0],
  mcase "const1_may_sdr018" "regression" [1.0, 0.0, 5.0],
  mcase "const1_jun" "interior" [1.0, 0.0, 6.0],
  mcase "doy_may" "regression" [0.0, 1.0, 5.0],
  mcase "irradiation_like_jul" "interior" [6500.0, 2.5, 7.0],
  mcase "const1_dec" "boundary" [1.0, 0.0, 12.0]]

def legacyMonthlySumSpec : Spec where
  id := "time.monthly_sum"
  leanDecl := "EEMT.Time.Legacy.monthlySumSol"
  inputs := #["a", "b", "month"]
  outputs := #["sum"]
  exact := false
  eval := fun xs => #[Legacy.monthlySumSol (linSeries xs[0]! xs[1]!) (natOf xs[2]!)]
  cases := legacySeriesCases

def legacyFlatProxySpec : Spec where
  id := "time.monthly_mean"
  leanDecl := "EEMT.Time.Legacy.flatProxyMean"
  inputs := #["a", "b", "month"]
  outputs := #["mean"]
  exact := false
  eval := fun xs => #[Legacy.flatProxyMean (linSeries xs[0]! xs[1]!) (natOf xs[2]!)]
  cases := legacySeriesCases

def legacyAnnualSumSpec : Spec where
  id := "time.annual_sum"
  leanDecl := "EEMT.Time.Legacy.annualSumSol"
  inputs := #["a", "b"]
  outputs := #["sum"]
  exact := false
  eval := fun xs => #[Legacy.annualSumSol (linSeries xs[0]! xs[1]!)]
  cases := #[mcase "const1_364_sdr018" "regression" [1.0, 0.0],
    mcase "doy_missing_151" "regression" [0.0, 1.0],
    mcase "precip_like" "interior" [1.25, 0.01]]

def legacyDayToMonthSpec : Spec where
  id := "time.doy_to_month"
  leanDecl := "EEMT.Time.Legacy.dayToMonthNonLeap"
  inputs := #["doy"]
  outputs := #["month"]
  exact := true
  eval := fun xs => #[Legacy.dayToMonthNonLeap (natOf xs[0]!)]
  cases := #[mcase "first_day" "boundary" [1.0], mcase "doy59" "interior" [59.0],
    mcase "leap_doy60_sdr018" "regression" [60.0], mcase "leap_doy335" "regression" [335.0],
    mcase "last_day" "boundary" [365.0]]

def legacyStepSpec : Spec where
  id := "time.step_minutes_to_hours"
  leanDecl := "EEMT.Time.Legacy.stepAsHours"
  inputs := #["step_minutes"]
  outputs := #["step_hours"]
  exact := true
  eval := fun xs => #[Legacy.stepAsHours xs[0]!]
  cases := #[mcase "one_minute" "boundary" [1.0], mcase "default_15_sdr017" "regression" [15.0],
    mcase "sixty" "boundary" [60.0]]

def legacyMonthlyRateSpec : Spec where
  id := "time.annual_rate_to_period"
  leanDecl := "EEMT.Time.Legacy.monthlyRateNoWeight"
  inputs := #["R"]
  outputs := #["amount"]
  exact := true
  eval := fun xs => #[Legacy.monthlyRateNoWeight xs[0]!]
  cases := #[mcase "zero" "boundary" [0.0], mcase "lieth_1500_sdr002" "regression" [1500.0],
    mcase "max" "boundary" [3000.0]]

def legacyAnnualMeanSpec : Spec where
  id := "time.annual_mean_weighted"
  leanDecl := "EEMT.Time.Legacy.annualMeanUnweighted"
  inputs := mnames
  outputs := #["mean"]
  exact := false
  eval := fun xs => #[Legacy.annualMeanUnweighted (fun m =>
    if 1 ≤ m ∧ m ≤ 12 then xs[m - 1]! else 0.0)]
  cases := #[
    mcase "feb_only_sdr039" "regression" [0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    mcase "seasonal" "interior" seasonal,
    mcase "const_10" "anchor" (List.replicate 12 10.0)]

def legacyJToMJSpec : Spec where
  id := "time.j_to_mj"
  leanDecl := "EEMT.Time.Legacy.jToMJTwice"
  inputs := #["E_J"]
  outputs := #["E_MJ"]
  exact := true
  eval := fun xs => #[Legacy.jToMJTwice xs[0]!]
  cases := #[mcase "zero" "boundary" [0.0], mcase "monthly_e_bio_sdr040" "regression" [123456789.0],
    mcase "upper" "boundary" [1000000000000.0]]

def legacyDepthSpec : Spec where
  id := "time.depth_to_areal_mass"
  leanDecl := "EEMT.Time.Legacy.docsDepthNoDensity"
  inputs := #["h_mm"]
  outputs := #["m_kg_m2"]
  exact := true
  eval := fun xs => #[Legacy.docsDepthNoDensity xs[0]!]
  cases := #[mcase "zero" "boundary" [0.0], mcase "one_mm_sdr038" "regression" [1.0],
    mcase "monthly_precip" "interior" [87.3]]

def legacyDeltaTSpec : Spec where
  id := "time.celsius_to_kelvin"
  leanDecl := "EEMT.Time.Legacy.docsDeltaT"
  inputs := #["t_degC"]
  outputs := #["delta_T"]
  exact := true
  eval := fun xs => #[Legacy.docsDeltaT xs[0]!]
  cases := #[mcase "pipeline_low" "boundary" [-60.0], mcase "freezing" "interior" [0.0],
    mcase "warm_sdr006" "regression" [25.0], mcase "pipeline_high" "interior" [60.0],
    mcase "below_threshold_273" "guard" [273.0], mcase "at_threshold_273_15" "guard" [273.15],
    mcase "above_threshold_273_16" "guard" [273.16], mcase "nonzero_branch_300" "interior" [300.0],
    mcase "domain_upper_330" "boundary" [330.0]]

def legacyMonthFluxSpec : Spec where
  id := "time.period_total_to_flux"
  leanDecl := "EEMT.Time.Legacy.monthFlux304"
  inputs := #["X"]
  outputs := #["flux"]
  exact := true
  eval := fun xs => #[Legacy.monthFlux304 xs[0]!]
  cases := #[mcase "zero" "boundary" [0.0], mcase "january_100_sdr023" "regression" [100.0],
    mcase "negative" "interior" [-50.0]]

def timeLegacyFamily : Family := { name := "time_legacy", specs := #[
  legacyMonthRangeSpec, legacyMonthlySumSpec, legacyFlatProxySpec, legacyAnnualSumSpec,
  legacyDayToMonthSpec, legacyStepSpec, legacyMonthlyRateSpec, legacyAnnualMeanSpec,
  legacyJToMJSpec, legacyDepthSpec, legacyDeltaTSpec, legacyMonthFluxSpec] }

end EEMT.RefVec
