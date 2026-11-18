-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Solar.Geometry
import EEMTKernel.Solar.Legacy
import EEMTKernel.RefVec
import EEMTKernel.Cases.GrassFixture
/-!
# Reference-vector cases for the `solar` family

Input names, domains and tolerances are in the registry rows (`lean.refvec`, and
`lean.legacy_refvec` for `solarLegacyFamily`); `lake exe refvec` checks every case against them.
Derived inputs (day angles, declinations, latitudes in radians) are computed here with the same
Float kernels, so every input is an exact binary64 value written to the vector file as bits.

Points kept out of the vectors (Float/ℝ differences, `EEMTVerify.Atan2`): the zenith itself
(`sin h₀` may round above 1, `asin` gives NaN in Float), `L_x = L_y = 0` for the azimuth,
`(0, 0)` for `atan2`, and `cos φ cos δ = 0` exactly for the sunrise argument.
-/
namespace EEMT.RefVec
open EEMT.Solar

/-- Degrees to radians in Float (binary64 π). -/
private def rad (x : Float) : Float := x * 3.141592653589793 / 180.0

/-- Declination (astronomical sign) of an integer day, Float. -/
private def declOf (day : Float) : Float := declination (dayAngle day)

private def lat325 : Float := rad 32.5
private def lat40 : Float := rad 40.0
private def lat70 : Float := rad 70.0
private def lat35 : Float := rad 35.0
private def piF : Float := 3.141592653589793

def dayAngleSpec : Spec where
  id := "solar.day_angle"
  leanDecl := "EEMT.Solar.dayAngle"
  inputs := #["day_of_year"]
  outputs := #["day_angle_rad"]
  exact := false
  eval := fun xs => #[dayAngle xs[0]!]
  cases := #[
    { name := "day_1", cls := "boundary", inputs := #[1.0] },
    { name := "day_80", cls := "interior", inputs := #[80.0] },
    { name := "day_172", cls := "interior", inputs := #[172.0] },
    { name := "day_266", cls := "interior", inputs := #[266.0] },
    { name := "day_355", cls := "interior", inputs := #[355.0] },
    { name := "day_365", cls := "interior", inputs := #[365.0] },
    { name := "day_365_25_is_2pi", cls := "anchor", inputs := #[365.25] },
    { name := "day_366_leap", cls := "boundary", inputs := #[366.0] }
  ]

def declinationSpec : Spec where
  id := "solar.declination"
  leanDecl := "EEMT.Solar.declination"
  inputs := #["day_angle_rad"]
  outputs := #["declination_rad"]
  exact := false
  eval := fun xs => #[declination xs[0]!]
  cases := #[
    { name := "j_0", cls := "boundary", inputs := #[0.0] },
    { name := "day_1_negative", cls := "regression", inputs := #[dayAngle 1.0] },
    { name := "day_80", cls := "interior", inputs := #[dayAngle 80.0] },
    { name := "day_172_positive", cls := "regression", inputs := #[dayAngle 172.0] },
    { name := "day_266", cls := "interior", inputs := #[dayAngle 266.0] },
    { name := "day_355", cls := "interior", inputs := #[dayAngle 355.0] },
    { name := "day_366", cls := "boundary", inputs := #[dayAngle 366.0] },
    { name := "j_6_3", cls := "boundary", inputs := #[6.3] }
  ]

def eccentricitySpec : Spec where
  id := "solar.eccentricity_factor"
  leanDecl := "EEMT.Solar.eccentricityFactor"
  inputs := #["day_angle_rad"]
  outputs := #["eccentricity_factor"]
  exact := false
  eval := fun xs => #[eccentricityFactor xs[0]!]
  cases := #[
    { name := "j_0", cls := "boundary", inputs := #[0.0] },
    { name := "max_at_0_048869", cls := "anchor", inputs := #[0.048869] },
    { name := "min_at_0_048869_plus_pi", cls := "anchor", inputs := #[0.048869 + piF] },
    { name := "day_1", cls := "interior", inputs := #[dayAngle 1.0] },
    { name := "day_3", cls := "interior", inputs := #[dayAngle 3.0] },
    { name := "day_172", cls := "interior", inputs := #[dayAngle 172.0] },
    { name := "day_185", cls := "interior", inputs := #[dayAngle 185.0] },
    { name := "j_6_3", cls := "boundary", inputs := #[6.3] }
  ]

def extraterrestrialSpec : Spec where
  id := "solar.extraterrestrial_normal_irradiance"
  leanDecl := "EEMT.Solar.extraterrestrialNormal"
  inputs := #["I0_W_m2", "day_angle_rad"]
  outputs := #["G0_W_m2"]
  exact := false
  eval := fun xs => #[extraterrestrialNormal xs[0]! xs[1]!]
  cases := #[
    { name := "I1367_day_1", cls := "interior", inputs := #[1367.0, dayAngle 1.0] },
    { name := "I1367_day_172", cls := "interior", inputs := #[1367.0, dayAngle 172.0] },
    { name := "I1367_day_355", cls := "interior", inputs := #[1367.0, dayAngle 355.0] },
    { name := "I1367_max", cls := "anchor", inputs := #[1367.0, 0.048869] },
    { name := "I1367_min", cls := "anchor", inputs := #[1367.0, 0.048869 + piF] },
    { name := "sdr019_B_I1361_day_1", cls := "regression", inputs := #[1361.0, dayAngle 1.0] },
    { name := "I_lo_j_0", cls := "boundary", inputs := #[1300.0, 0.0] },
    { name := "I_hi_j_6_3", cls := "boundary", inputs := #[1400.0, 6.3] }
  ]

def hourAngleSpec : Spec where
  id := "solar.hour_angle"
  leanDecl := "EEMT.Solar.hourAngle"
  inputs := #["solar_time_h"]
  outputs := #["hour_angle_rad"]
  exact := false
  eval := fun xs => #[hourAngle xs[0]!]
  cases := #[
    { name := "t_0", cls := "boundary", inputs := #[0.0] },
    { name := "t_6", cls := "anchor", inputs := #[6.0] },
    { name := "t_7_5", cls := "interior", inputs := #[7.5] },
    { name := "noon", cls := "anchor", inputs := #[12.0] },
    { name := "t_15", cls := "interior", inputs := #[15.0] },
    { name := "t_18", cls := "anchor", inputs := #[18.0] },
    { name := "t_24", cls := "boundary", inputs := #[24.0] }
  ]

private def angleCases : Array Case := #[
  { name := "lat32_5_day172", cls := "interior", inputs := #[lat325, declOf 172.0] },
  { name := "lat32_5_day355", cls := "interior", inputs := #[lat325, declOf 355.0] },
  { name := "lat40_day80", cls := "interior", inputs := #[lat40, declOf 80.0] },
  { name := "equator_day172", cls := "anchor", inputs := #[0.0, declOf 172.0] },
  { name := "lat_m32_5_day172", cls := "interior", inputs := #[-lat325, declOf 172.0] },
  { name := "lat70_day355", cls := "interior", inputs := #[lat70, declOf 355.0] },
  { name := "lat_lo_decl_lo", cls := "boundary", inputs := #[-1.5706, -0.41] },
  { name := "lat_hi_decl_hi", cls := "boundary", inputs := #[1.5706, 0.41] }
]

def lumConstantsSpec : Spec where
  id := "solar.lum_constants"
  leanDecl := "EEMT.Solar.lumConstants"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["C11", "C13", "C22", "C31", "C33"]
  exact := false
  eval := fun xs => let c := lumConstants xs[0]! xs[1]!; #[c.c11, c.c13, c.c22, c.c31, c.c33]
  cases := angleCases

/-- (φ, δ, T) points: noon, mid-morning, afternoon, below the horizon. -/
private def positionCases : Array Case := #[
  { name := "lat32_5_day172_noon", cls := "anchor", inputs := #[lat325, declOf 172.0, 0.0] },
  { name := "lat32_5_day355_0900", cls := "interior",
    inputs := #[lat325, declOf 355.0, hourAngle 9.0] },
  { name := "lat32_5_day355_1500", cls := "interior",
    inputs := #[lat325, declOf 355.0, hourAngle 15.0] },
  { name := "lat40_day172_0600", cls := "interior", inputs := #[lat40, declOf 172.0, hourAngle 6.0] },
  { name := "lat40_day80_1630", cls := "interior", inputs := #[lat40, declOf 80.0, hourAngle 16.5] },
  { name := "lat_m32_5_day172_1000", cls := "interior",
    inputs := #[-lat325, declOf 172.0, hourAngle 10.0] },
  { name := "lat32_5_day355_midnight_below", cls := "boundary",
    inputs := #[lat325, declOf 355.0, piF] },
  { name := "lat32_5_day172_T_minus_pi", cls := "boundary",
    inputs := #[lat325, declOf 172.0, -piF] }
]

def sinAltitudeSpec : Spec where
  id := "solar.sin_altitude"
  leanDecl := "EEMT.Solar.sinSolarAltitude"
  inputs := #["lat_rad", "decl_rad", "hour_angle_rad"]
  outputs := #["sin_altitude"]
  exact := false
  eval := fun xs => #[sinSolarAltitude xs[0]! xs[1]! xs[2]!]
  cases := positionCases

def altitudeSpec : Spec where
  id := "solar.altitude"
  leanDecl := "EEMT.Solar.solarAltitude"
  inputs := #["lat_rad", "decl_rad", "hour_angle_rad"]
  outputs := #["altitude_rad"]
  exact := false
  eval := fun xs => #[solarAltitude xs[0]! xs[1]! xs[2]!]
  cases := positionCases ++ GrassFixture.noonAltitudeCases

def sunVectorSpec : Spec where
  id := "solar.sun_vector_horizontal"
  leanDecl := "EEMT.Solar.sunVectorHorizontal"
  inputs := #["lat_rad", "decl_rad", "hour_angle_rad"]
  outputs := #["Lx", "Ly"]
  exact := false
  eval := fun xs => let v := sunVectorHorizontal xs[0]! xs[1]! xs[2]!; #[v.1, v.2]
  cases := positionCases

def signConventionSpec : Spec where
  id := "solar.sign_convention_grass"
  leanDecl := "EEMT.AstroAngles.toGrass"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["lat_grass_rad", "decl_grass_rad"]
  exact := true
  eval := fun xs => let g := AstroAngles.toGrass ⟨xs[0]!, xs[1]!⟩; #[g.lat, g.decl]
  cases := angleCases

def azimuthSpec : Spec where
  id := "solar.azimuth"
  leanDecl := "EEMT.Solar.azimuthFromVector"
  inputs := #["Lx", "Ly"]
  outputs := #["azimuth_rad"]
  exact := false
  eval := fun xs => #[azimuthFromVector xs[0]! xs[1]!]
  cases := #[
    { name := "plus_Ly_axis_0", cls := "anchor", inputs := #[0.0, 1.0] },
    { name := "minus_Ly_axis_pi", cls := "anchor", inputs := #[0.0, -1.0] },
    { name := "plus_Lx_axis_half_pi", cls := "anchor", inputs := #[1.0, 0.0] },
    { name := "minus_Lx_axis_3half_pi", cls := "anchor", inputs := #[-1.0, 0.0] },
    { name := "branch_Lx_0_Ly_pos", cls := "guard", inputs := #[0.0, 0.5] },
    { name := "branch_Lx_neg_tiny_Ly_pos", cls := "guard", inputs := #[-0.000001, 0.5] },
    { name := "branch_Lx_pos_tiny_Ly_pos", cls := "guard", inputs := #[0.000001, 0.5] },
    { name := "quadrant_1", cls := "interior", inputs := #[0.6, 0.3] },
    { name := "quadrant_2", cls := "interior", inputs := #[0.6, -0.3] },
    { name := "quadrant_3", cls := "interior", inputs := #[-0.6, -0.3] },
    { name := "quadrant_4", cls := "interior", inputs := #[-0.6, 0.3] },
    { name := "small_vector", cls := "boundary", inputs := #[0.0002, -0.0001] }
  ]

def sunAzimuthAngleSpec : Spec where
  id := "solar.sun_azimuth_angle"
  leanDecl := "EEMT.Solar.sunAzimuthAngle"
  inputs := #["azimuth_compass_rad"]
  outputs := #["sun_azimuth_angle_rad"]
  exact := false
  eval := fun xs => #[sunAzimuthAngle xs[0]!]
  cases := #[
    { name := "north_0", cls := "boundary", inputs := #[0.0] },
    { name := "below_east", cls := "guard", inputs := #[piF / 2.0 - 0.000001] },
    { name := "east_half_pi_is_0", cls := "guard", inputs := #[piF / 2.0] },
    { name := "above_east", cls := "guard", inputs := #[piF / 2.0 + 0.000001] },
    { name := "south_pi", cls := "anchor", inputs := #[piF] },
    { name := "west_3half_pi", cls := "anchor", inputs := #[1.5 * piF] },
    { name := "near_2pi", cls := "boundary", inputs := #[6.28318] }
  ]

/-- (φ, δ) points for sunrise, sunset and day length, including both sides of the polar
transitions (`pom = ∓1` where `φ = π/2 - |δ|`) and the transitions themselves
(`*_threshold`: `φ = π/2 - 0.4`, `δ = ±0.4`; in binary64 `pom = ∓1.0000000000000002`, so the
clamp acts there). -/
private def sunriseCases : Array Case := #[
  { name := "equinox_decl_0_lat40", cls := "anchor", inputs := #[lat40, 0.0] },
  { name := "equator_day172", cls := "anchor", inputs := #[0.0, declOf 172.0] },
  { name := "lat32_5_day172", cls := "interior", inputs := #[lat325, declOf 172.0] },
  { name := "lat32_5_day355", cls := "interior", inputs := #[lat325, declOf 355.0] },
  { name := "lat40_day172", cls := "interior", inputs := #[lat40, declOf 172.0] },
  { name := "lat40_day355", cls := "interior", inputs := #[lat40, declOf 355.0] },
  { name := "lat_m40_day172", cls := "interior", inputs := #[-lat40, declOf 172.0] },
  { name := "polar_day_lat70_day172", cls := "guard", inputs := #[lat70, declOf 172.0] },
  { name := "polar_night_lat70_day355", cls := "guard", inputs := #[lat70, declOf 355.0] },
  { name := "polar_day_edge_inside", cls := "guard", inputs := #[piF / 2.0 - 0.4 - 0.001, 0.4] },
  { name := "polar_day_threshold", cls := "guard", inputs := #[piF / 2.0 - 0.4, 0.4] },
  { name := "polar_day_edge_outside", cls := "guard", inputs := #[piF / 2.0 - 0.4 + 0.001, 0.4] },
  { name := "polar_night_edge_inside", cls := "guard", inputs := #[piF / 2.0 - 0.4 - 0.001, -0.4] },
  { name := "polar_night_threshold", cls := "guard", inputs := #[piF / 2.0 - 0.4, -0.4] },
  { name := "polar_night_edge_outside", cls := "guard", inputs := #[piF / 2.0 - 0.4 + 0.001, -0.4] },
  { name := "lat_hi_decl_hi", cls := "boundary", inputs := #[1.5706, 0.41] },
  { name := "lat_lo_decl_hi", cls := "boundary", inputs := #[-1.5706, 0.41] }
]

def sunriseHourAngleSpec : Spec where
  id := "solar.sunrise_hour_angle"
  leanDecl := "EEMT.Solar.sunriseHourAngle"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["sunrise_hour_angle_rad"]
  exact := false
  eval := fun xs => #[sunriseHourAngle xs[0]! xs[1]!]
  cases := sunriseCases

def sunriseSunsetSpec : Spec where
  id := "solar.sunrise_sunset_times"
  leanDecl := "EEMT.Solar.sunriseSunset"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["sunrise_h", "sunset_h"]
  exact := false
  eval := fun xs => let p := sunriseSunset xs[0]! xs[1]!; #[p.1, p.2]
  cases := sunriseCases

def dayLengthSpec : Spec where
  id := "solar.day_length"
  leanDecl := "EEMT.Solar.dayLength"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["day_length_h"]
  exact := false
  eval := fun xs => #[dayLength xs[0]! xs[1]!]
  cases := sunriseCases

def declinationSpencerSpec : Spec where
  id := "solar.declination_spencer"
  leanDecl := "EEMT.Solar.declinationSpencer"
  inputs := #["day_of_year"]
  outputs := #["declination_rad"]
  exact := false
  eval := fun xs => #[declinationSpencer xs[0]!]
  cases := #[
    { name := "day_1", cls := "boundary", inputs := #[1.0] },
    { name := "sdr020_day_80", cls := "regression", inputs := #[80.0] },
    { name := "gamma_half_pi_d92_25", cls := "anchor", inputs := #[92.25] },
    { name := "day_172", cls := "interior", inputs := #[172.0] },
    { name := "day_266", cls := "interior", inputs := #[266.0] },
    { name := "day_355", cls := "interior", inputs := #[355.0] },
    { name := "day_365", cls := "boundary", inputs := #[365.0] }
  ]

def declinationCooperSpec : Spec where
  id := "solar.declination_cooper"
  leanDecl := "EEMT.Solar.declinationCooper"
  inputs := #["day_of_year"]
  outputs := #["declination_deg"]
  exact := false
  eval := fun xs => #[declinationCooper xs[0]!]
  cases := #[
    { name := "day_1", cls := "boundary", inputs := #[1.0] },
    { name := "day_80", cls := "interior", inputs := #[80.0] },
    { name := "equinox_day_81_zero", cls := "anchor", inputs := #[81.0] },
    { name := "sdr020_day_172", cls := "regression", inputs := #[172.0] },
    { name := "day_285", cls := "interior", inputs := #[285.0] },
    { name := "day_355", cls := "interior", inputs := #[355.0] },
    { name := "day_365", cls := "boundary", inputs := #[365.0] }
  ]

def eccentricitySpencerSpec : Spec where
  id := "solar.eccentricity_spencer"
  leanDecl := "EEMT.Solar.eccentricitySpencer"
  inputs := #["fractional_year_rad"]
  outputs := #["eccentricity_factor"]
  exact := false
  eval := fun xs => #[eccentricitySpencer xs[0]!]
  cases := #[
    { name := "gamma_0", cls := "boundary", inputs := #[0.0] },
    { name := "day_80", cls := "interior", inputs := #[spencerGamma 80.0] },
    { name := "day_172", cls := "interior", inputs := #[spencerGamma 172.0] },
    { name := "day_355", cls := "interior", inputs := #[spencerGamma 355.0] },
    { name := "gamma_pi", cls := "anchor", inputs := #[piF] },
    { name := "gamma_6_3", cls := "boundary", inputs := #[6.3] }
  ]

def distanceRatioSpec : Spec where
  id := "solar.distance_ratio"
  leanDecl := "EEMT.Solar.inverseSquareIrradiance"
  inputs := #["Sc_W_m2", "r0", "r"]
  outputs := #["irradiance_W_m2"]
  exact := false
  eval := fun xs => #[inverseSquareIrradiance xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "mean_distance", cls := "anchor", inputs := #[1367.0, 1.0, 1.0] },
    { name := "perihelion_0_98329", cls := "interior", inputs := #[1367.0, 1.0, 0.98329] },
    { name := "aphelion_1_01671", cls := "interior", inputs := #[1367.0, 1.0, 1.01671] },
    { name := "sdr019_B_1361", cls := "regression", inputs := #[1361.0, 1.0, 0.98329] },
    { name := "lo", cls := "boundary", inputs := #[1300.0, 0.98, 1.02] },
    { name := "hi", cls := "boundary", inputs := #[1400.0, 1.02, 0.98] }
  ]

def zenithSpec : Spec where
  id := "solar.zenith"
  leanDecl := "EEMT.Solar.zenith"
  inputs := #["altitude_rad"]
  outputs := #["zenith_rad"]
  exact := false
  eval := fun xs => #[zenith xs[0]!]
  cases := #[
    { name := "lo", cls := "boundary", inputs := #[-1.5708] },
    { name := "nadir_minus_half_pi", cls := "anchor", inputs := #[-piF / 2.0] },
    { name := "horizon_0", cls := "anchor", inputs := #[0.0] },
    { name := "alt_30deg", cls := "interior", inputs := #[rad 30.0] },
    { name := "zenith_half_pi", cls := "anchor", inputs := #[piF / 2.0] },
    { name := "hi", cls := "boundary", inputs := #[1.5708] }
  ]

def azimuthAtan2Spec : Spec where
  id := "solar.azimuth_atan2"
  leanDecl := "EEMT.Solar.azimuthAtan2"
  inputs := #["lat_rad", "decl_rad", "hour_angle_rad"]
  outputs := #["azimuth_nb_rad"]
  exact := false
  eval := fun xs => #[azimuthAtan2 xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "sdr026_lat35_day180_noon", cls := "regression",
      inputs := #[lat35, declOf 180.0, 0.0] },
    { name := "lat35_day180_0900", cls := "interior", inputs := #[lat35, declOf 180.0, hourAngle 9.0] },
    { name := "lat35_day180_1500", cls := "interior",
      inputs := #[lat35, declOf 180.0, hourAngle 15.0] },
    { name := "lat10_day172_noon_sun_north", cls := "guard",
      inputs := #[rad 10.0, declOf 172.0, 0.0] },
    { name := "lat32_5_day355_0900", cls := "interior",
      inputs := #[lat325, declOf 355.0, hourAngle 9.0] },
    { name := "lat_lo_0700", cls := "boundary", inputs := #[-1.0472, -0.41, hourAngle 7.0] },
    { name := "lat_hi_1700", cls := "boundary", inputs := #[1.0472, 0.41, hourAngle 17.0] }
  ]

def localSolarTimeSpec : Spec where
  id := "solar.local_solar_time_simple"
  leanDecl := "EEMT.Solar.localSolarTimeSimple"
  inputs := #["clock_time_h", "longitude_deg", "zone_h"]
  outputs := #["solar_time_h"]
  exact := false
  eval := fun xs => #[localSolarTimeSimple xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "zone_meridian_m105_m7", cls := "anchor", inputs := #[12.0, -105.0, -7.0] },
    { name := "tucson_m110_9_m7", cls := "interior", inputs := #[12.0, -110.9, -7.0] },
    { name := "greenwich", cls := "anchor", inputs := #[9.5, 0.0, 0.0] },
    { name := "lo", cls := "boundary", inputs := #[0.0, -180.0, -12.0] },
    { name := "hi", cls := "boundary", inputs := #[24.0, 180.0, 14.0] }
  ]

def dayLengthNbSpec : Spec where
  id := "solar.day_length_nb_sampled"
  leanDecl := "EEMT.Solar.dayLengthNbSampled"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["day_length_nb_h"]
  exact := false
  eval := fun xs => #[dayLengthNbSampled xs[0]! xs[1]!]
  cases := #[
    { name := "sdr028_lat32_5_day172", cls := "regression",
      inputs := #[lat325, declinationSpencer 172.0] },
    { name := "lat35_day180", cls := "interior", inputs := #[lat35, declinationSpencer 180.0] },
    { name := "lat40_day172", cls := "interior", inputs := #[lat40, declinationSpencer 172.0] },
    { name := "lat35_day80", cls := "interior", inputs := #[lat35, declinationSpencer 80.0] },
    { name := "lat32_5_day355", cls := "interior", inputs := #[lat325, declinationSpencer 355.0] },
    { name := "lat_lo", cls := "boundary", inputs := #[-1.0472, 0.41] },
    { name := "lat_hi", cls := "boundary", inputs := #[1.0472, 0.41] }
  ]

def solarFamily : Family := { name := "solar", specs := #[
  dayAngleSpec, declinationSpec, eccentricitySpec, extraterrestrialSpec, hourAngleSpec,
  lumConstantsSpec, sinAltitudeSpec, altitudeSpec, sunVectorSpec, signConventionSpec, azimuthSpec,
  sunAzimuthAngleSpec, sunriseHourAngleSpec, sunriseSunsetSpec, dayLengthSpec,
  declinationSpencerSpec, declinationCooperSpec, eccentricitySpencerSpec, distanceRatioSpec,
  zenithSpec, azimuthAtan2Spec, localSolarTimeSpec, dayLengthNbSpec] }

/-! ## Legacy oracles (`solar_legacy.json`): each case carries the legacy and the canonical
value. -/

def rsunAzimuthLegacySpec : Spec where
  id := "solar.azimuth"
  leanDecl := "EEMT.Solar.Legacy.Rsun.solarAzimuth"
  inputs := #["lat_rad", "decl_rad", "hour_angle_rad"]
  outputs := #["azimuth_rsun_rad", "azimuth_compass_rad"]
  exact := false
  eval := fun xs => #[Legacy.Rsun.solarAzimuth xs[0]! xs[1]! xs[2]!, solarAzimuth xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "sdr021_noon_south", cls := "regression", inputs := #[lat325, declOf 355.0, 0.0] },
    { name := "sdr021_lat32_5_day355_0900", cls := "regression",
      inputs := #[lat325, declOf 355.0, hourAngle 9.0] },
    { name := "lat32_5_day355_1500", cls := "regression",
      inputs := #[lat325, declOf 355.0, hourAngle 15.0] },
    { name := "lat40_day172_0600", cls := "regression", inputs := #[lat40, declOf 172.0, hourAngle 6.0] },
    { name := "lat10_day172_noon_sun_north", cls := "regression",
      inputs := #[rad 10.0, declOf 172.0, 0.0] }
  ]

def grassSunAzimuthAngleLegacySpec : Spec where
  id := "solar.sun_azimuth_angle"
  leanDecl := "EEMT.Solar.Legacy.Grass.sunAzimuthAngle"
  inputs := #["azimuth_compass_rad"]
  outputs := #["sun_azimuth_angle_grass_rad", "sun_azimuth_angle_rad"]
  exact := false
  eval := fun xs => #[Legacy.Grass.sunAzimuthAngle xs[0]!, sunAzimuthAngle xs[0]!]
  cases := #[
    { name := "north_0", cls := "interior", inputs := #[0.0] },
    { name := "below_east", cls := "guard", inputs := #[piF / 2.0 - 0.000001] },
    { name := "sdr021_east_half_pi", cls := "regression", inputs := #[piF / 2.0] },
    { name := "above_east", cls := "guard", inputs := #[piF / 2.0 + 0.000001] },
    { name := "south_pi", cls := "interior", inputs := #[piF] }
  ]

def cooperDocsLegacySpec : Spec where
  id := "solar.declination_cooper"
  leanDecl := "EEMT.Solar.Legacy.Docs.declinationCooperRadians"
  inputs := #["day_of_year"]
  outputs := #["declination_docs_literal_deg", "declination_deg"]
  exact := false
  eval := fun xs => #[Legacy.Docs.declinationCooperRadians xs[0]!, declinationCooper xs[0]!]
  cases := #[
    { name := "day_1", cls := "regression", inputs := #[1.0] },
    { name := "day_80", cls := "regression", inputs := #[80.0] },
    { name := "sdr020_day_172", cls := "regression", inputs := #[172.0] },
    { name := "day_355", cls := "regression", inputs := #[355.0] }
  ]

def rsunSunriseLegacySpec : Spec where
  id := "solar.sunrise_sunset_times"
  leanDecl := "EEMT.Solar.Legacy.Rsun.sunriseSunset"
  inputs := #["lat_rad", "decl_rad"]
  outputs := #["sunrise_rsun_h", "sunset_rsun_h", "sunrise_h", "sunset_h"]
  exact := false
  eval := fun xs =>
    let l := Legacy.Rsun.sunriseSunset xs[0]! xs[1]!
    let c := sunriseSunset xs[0]! xs[1]!
    #[l.1, l.2, c.1, c.2]
  cases := #[
    { name := "lat32_5_day172", cls := "interior", inputs := #[lat325, declOf 172.0] },
    { name := "lat40_day355", cls := "interior", inputs := #[lat40, declOf 355.0] },
    { name := "polar_day_lat70_day172", cls := "guard", inputs := #[lat70, declOf 172.0] },
    { name := "polar_night_lat70_day355", cls := "guard", inputs := #[lat70, declOf 355.0] },
    { name := "sdr027_c31_below_1e_4_equinox", cls := "regression", inputs := #[1.57075, 0.0] },
    { name := "c31_below_1e_4_summer", cls := "guard", inputs := #[1.57075, 0.4] },
    { name := "c31_above_1e_4_equinox", cls := "guard", inputs := #[1.5706, 0.0] }
  ]

def rsunDeclinationLegacySpec : Spec where
  id := "solar.declination"
  leanDecl := "EEMT.Solar.Legacy.Rsun.declination"
  inputs := #["day_of_year"]
  outputs := #["declination_rsun_rad", "declination_rad"]
  exact := false
  eval := fun xs => #[Legacy.Rsun.declination xs[0]!, declination (dayAngle xs[0]!)]
  cases := #[
    { name := "day_1", cls := "regression", inputs := #[1.0] },
    { name := "day_80", cls := "regression", inputs := #[80.0] },
    { name := "day_172", cls := "regression", inputs := #[172.0] },
    { name := "day_355", cls := "regression", inputs := #[355.0] },
    { name := "day_366", cls := "boundary", inputs := #[366.0] }
  ]

/-- GRASS `com_declin` (negated declination, main.c:2117-2130) next to the astronomical value. -/
def grassComDeclinSpec : Spec where
  id := "solar.declination"
  leanDecl := "EEMT.Solar.comDeclin"
  inputs := #["day_angle_rad"]
  outputs := #["declination_grass_internal_rad", "declination_rad"]
  exact := false
  eval := fun xs => #[comDeclin xs[0]!, declination xs[0]!]
  cases := #[
    { name := "day_1_grass_positive", cls := "regression", inputs := #[dayAngle 1.0] },
    { name := "day_172_grass_negative", cls := "regression", inputs := #[dayAngle 172.0] },
    { name := "day_355", cls := "regression", inputs := #[dayAngle 355.0] }
  ]

def solarLegacyFamily : Family := { name := "solar_legacy", specs := #[
  rsunAzimuthLegacySpec, grassSunAzimuthAngleLegacySpec, cooperDocsLegacySpec,
  rsunSunriseLegacySpec, rsunDeclinationLegacySpec, grassComDeclinSpec] }

end EEMT.RefVec
