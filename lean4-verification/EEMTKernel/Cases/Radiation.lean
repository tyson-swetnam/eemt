-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Radiation
import EEMTKernel.RadiationDaily
import EEMTKernel.RefVec
import EEMTKernel.Cases.GrassFixture
/-!
# Reference-vector cases for the `radiation` family

Input names, domains and tolerances come from the registry rows (`lean.refvec`). Points are chosen
inside each domain, at domain ends, on both sides of every branch threshold (`guard`), at values
proved exactly in Lean (`anchor`) and at the points the registry rows name (`regression`).

Float/ℝ differences kept out of the vectors (EEMTVerify.Atan2): `atan2` at `(0, 0)` and at a
negative zero, `x / 0`, `asin` outside `[-1, 1]`, `rpow` with a negative base. Exact cardinal
aspects are kept out of the `jenco_relative_longitude_grass` vectors (registry note: the exact-real
GRASS rule shifts by 12 h at `A_N = π`, the IEEE evaluation does not).
-/
namespace EEMT.RefVec
open EEMT.Radiation

/-- π/2 in binary64. -/
private def halfPi : Float := 1.5707963267948966
/-- π in binary64. -/
private def piF : Float := 3.141592653589793
/-- 2π in binary64. -/
private def twoPi : Float := 6.283185307179586

private def c (name cls : String) (xs : Array Float) : Case := { name, cls, inputs := xs }

def refractionCorrectionSpec : Spec where
  id := "radiation.refraction_correction"
  leanDecl := "EEMT.Radiation.refractionCorrection"
  inputs := #["h_rad"]
  outputs := #["dh_rad"]
  exact := false
  eval := fun xs => #[refractionCorrection xs[0]!]
  cases := #[c "zero_anchor" "anchor" #[0.0], c "h_0_001" "interior" #[0.001],
    c "h_0_1" "interior" #[0.1], c "h_0_5" "interior" #[0.5], c "h_1_0" "interior" #[1.0],
    c "half_pi" "boundary" #[halfPi]]

def refractedAltitudeSpec : Spec where
  id := "radiation.refracted_altitude"
  leanDecl := "EEMT.Radiation.refractedAltitude"
  inputs := #["h_rad"]
  outputs := #["href_rad"]
  exact := false
  eval := fun xs => #[refractedAltitude xs[0]!]
  cases := #[c "zero" "boundary" #[0.0], c "h_0_001" "interior" #[0.001],
    c "h_0_1" "interior" #[0.1], c "h_0_5" "interior" #[0.5], c "h_1_0" "interior" #[1.0],
    c "half_pi" "boundary" #[halfPi]]

def pressureCorrectionSpec : Spec where
  id := "radiation.pressure_correction"
  leanDecl := "EEMT.Radiation.pressureCorrection"
  inputs := #["z_m"]
  outputs := #["p_ratio"]
  exact := false
  eval := fun xs => #[pressureCorrection xs[0]!]
  cases := #[c "z_m500" "boundary" #[-500.0], c "sea_level_anchor" "anchor" #[0.0],
    c "z_1000" "interior" #[1000.0], c "z_1500" "interior" #[1500.0],
    c "z_2500" "interior" #[2500.0], c "z_4500" "interior" #[4500.0],
    c "z_9000" "boundary" #[9000.0]]

def opticalAirMassSpec : Spec where
  id := "radiation.optical_air_mass"
  leanDecl := "EEMT.Radiation.opticalAirMass"
  inputs := #["h_rad", "z_m"]
  outputs := #["m"]
  exact := false
  eval := fun xs => #[opticalAirMass xs[0]! xs[1]!]
  cases := Id.run do
    let mut cs := #[c "horizon_sea_level" "boundary" #[0.0, 0.0],
      c "zenith_sea_level" "boundary" #[halfPi, 0.0]]
    for h in [0.02, 0.1, 0.5236, 1.0, 1.5] do
      for z in [0.0, 1500.0, 3000.0] do
        cs := cs.push (c s!"h{h}_z{z}" "interior" #[h, z])
    return cs

def rayleighSpec : Spec where
  id := "radiation.rayleigh_optical_thickness"
  leanDecl := "EEMT.Radiation.rayleigh"
  inputs := #["m"]
  outputs := #["delta_R"]
  exact := false
  eval := fun xs => #[rayleigh xs[0]!]
  cases := #[c "m_0" "boundary" #[0.0], c "m_0_7" "interior" #[0.7], c "m_1" "interior" #[1.0],
    c "m_2" "interior" #[2.0], c "m_5" "interior" #[5.0], c "m_10" "interior" #[10.0],
    c "m_19_999" "guard" #[19.999], c "m_20_branch_point" "guard" #[20.0],
    c "m_20_001" "guard" #[20.001], c "m_25" "interior" #[25.0], c "m_30" "interior" #[30.0],
    c "m_40" "boundary" #[40.0]]

def beamTransmittanceSpec : Spec where
  id := "radiation.beam_transmittance"
  leanDecl := "EEMT.Radiation.beamTransmittance"
  inputs := #["linke", "m"]
  outputs := #["tau_b"]
  exact := false
  eval := fun xs => #[beamTransmittance xs[0]! xs[1]!]
  cases := Id.run do
    let mut cs := #[c "m_0_anchor" "anchor" #[3.0, 0.0], c "linke_1_9_default_m1" "regression" #[1.9, 1.0]]
    for t in [1.0, 3.0, 8.0] do
      for m in [1.0, 5.0, 19.999, 20.001] do
        cs := cs.push (c s!"linke{t}_m{m}" (if m == 19.999 || m == 20.001 then "guard" else "interior") #[t, m])
    return cs

def beamNormalSpec : Spec where
  id := "radiation.beam_normal"
  leanDecl := "EEMT.Radiation.beamNormal"
  inputs := #["G0_W_m2", "tau_b"]
  outputs := #["B0c_W_m2"]
  exact := false
  eval := fun xs => #[beamNormal xs[0]! xs[1]!]
  cases := #[c "g1321_tau0_5" "boundary" #[1321.0, 0.5], c "g1367_tau0_75" "interior" #[1367.0, 0.75],
    c "g1413_tau1" "boundary" #[1413.0, 1.0], c "g1367_tau0" "boundary" #[1367.0, 0.0]]

def beamHorizontalSpec : Spec where
  id := "radiation.beam_horizontal"
  leanDecl := "EEMT.Radiation.beamHorizontal"
  inputs := #["B0c_W_m2", "h_rad"]
  outputs := #["Bhc_W_m2"]
  exact := false
  eval := fun xs => #[beamHorizontal xs[0]! xs[1]!]
  cases := #[c "h0_anchor" "anchor" #[1000.0, 0.0], c "h_0_1" "interior" #[1000.0, 0.1],
    c "h_0_5236" "interior" #[1000.0, 0.5236], c "h_1_2" "interior" #[800.0, 1.2],
    c "zenith" "boundary" #[1000.0, halfPi]]

def beamTiltedSpec : Spec where
  id := "radiation.beam_tilted"
  leanDecl := "EEMT.Radiation.beamTilted"
  inputs := #["Bhc_W_m2", "s0", "h_rad"]
  outputs := #["Bic_W_m2"]
  exact := false
  eval := fun xs => #[beamTilted xs[0]! xs[1]! xs[2]!]
  cases := #[c "facing_away" "guard" #[500.0, -0.2, 0.5], c "s0_zero" "guard" #[500.0, 0.0, 0.5],
    c "s0_tiny" "guard" #[500.0, 0.000001, 0.5], c "h_zero" "guard" #[0.0, 0.5, 0.0],
    c "flat_s0_eq_sin_h" "anchor" #[500.0, 0.479425538604203, 0.5],
    c "south_slope" "interior" #[500.0, 0.8, 0.5], c "low_sun" "interior" #[30.0, 0.3, 0.05],
    c "zenith" "boundary" #[900.0, 1.0, halfPi]]

private def linkePts : List Float := [1.0, 1.9, 3.0, 5.82, 5.83, 7.0, 8.0]

private def linkeCases : Array Case := Id.run do
  let mut cs := #[]
  for t in linkePts do
    let cls := if t == 1.0 || t == 8.0 then "boundary" else if t == 5.82 || t == 5.83 then "guard"
      else if t == 1.9 then "regression" else "interior"
    cs := cs.push (c s!"linke_{t}" cls #[t])
  return cs

def diffuseTransmissionSpec : Spec where
  id := "radiation.diffuse_transmission"
  leanDecl := "EEMT.Radiation.diffuseTransmission"
  inputs := #["linke"]
  outputs := #["Tn"]
  exact := false
  eval := fun xs => #[diffuseTransmission xs[0]!]
  cases := linkeCases

def diffuseA1RawSpec : Spec where
  id := "radiation.diffuse_coeff_a1_raw"
  leanDecl := "EEMT.Radiation.diffuseA1Raw"
  inputs := #["linke"]
  outputs := #["A1_raw"]
  exact := false
  eval := fun xs => #[diffuseA1Raw xs[0]!]
  cases := linkeCases

def diffuseA1Spec : Spec where
  id := "radiation.diffuse_coeff_a1"
  leanDecl := "EEMT.Radiation.diffuseA1"
  inputs := #["linke"]
  outputs := #["A1"]
  exact := false
  eval := fun xs => #[diffuseA1 xs[0]!]
  cases := linkeCases

def diffuseA2Spec : Spec where
  id := "radiation.diffuse_coeff_a2"
  leanDecl := "EEMT.Radiation.diffuseA2"
  inputs := #["linke"]
  outputs := #["A2"]
  exact := false
  eval := fun xs => #[diffuseA2 xs[0]!]
  cases := linkeCases

def diffuseA3Spec : Spec where
  id := "radiation.diffuse_coeff_a3"
  leanDecl := "EEMT.Radiation.diffuseA3"
  inputs := #["linke"]
  outputs := #["A3"]
  exact := false
  eval := fun xs => #[diffuseA3 xs[0]!]
  cases := linkeCases

def diffuseAltitudeFnSpec : Spec where
  id := "radiation.diffuse_altitude_function"
  leanDecl := "EEMT.Radiation.diffuseAltitudeFn"
  inputs := #["linke", "h_rad"]
  outputs := #["Fd"]
  exact := false
  eval := fun xs => #[diffuseAltitudeFn xs[0]! xs[1]!]
  cases := Id.run do
    let mut cs := #[]
    for t in [1.0, 1.9, 3.0, 5.82, 5.83, 8.0] do
      for h in [0.0, 0.1, 0.5236, 1.1205, halfPi] do
        cs := cs.push (c s!"linke{t}_h{h}" (if h == 0.0 || h == halfPi then "boundary" else "interior") #[t, h])
    return cs

def diffuseHorizontalSpec : Spec where
  id := "radiation.diffuse_horizontal"
  leanDecl := "EEMT.Radiation.diffuseHorizontal"
  inputs := #["G0_W_m2", "linke", "h_rad"]
  outputs := #["Dhc_W_m2"]
  exact := false
  eval := fun xs => #[diffuseHorizontal xs[0]! xs[1]! xs[2]!]
  cases := Id.run do
    let mut cs := #[]
    for t in [1.0, 1.9, 3.0, 8.0] do
      for h in [0.01, 0.1, 0.5236, halfPi] do
        cs := cs.push (c s!"g1367_linke{t}_h{h}" "interior" #[1367.0, t, h])
    cs := cs.push (c "g1413_linke8_zenith" "boundary" #[1413.0, 8.0, halfPi])
    return cs

def globalHorizontalSpec : Spec where
  id := "radiation.global_horizontal"
  leanDecl := "EEMT.Radiation.globalHorizontal"
  inputs := #["Bhc_W_m2", "Dhc_W_m2"]
  outputs := #["Ghc_W_m2"]
  exact := false
  eval := fun xs => #[globalHorizontal xs[0]! xs[1]!]
  cases := #[c "shaded_beam_zero" "guard" #[0.0, 72.72916], c "noon" "interior" #[503.7102, 80.0],
    c "summer" "interior" #[979.1379, 110.5]]

def beamClearnessSpec : Spec where
  id := "radiation.beam_clearness"
  leanDecl := "EEMT.Radiation.beamClearness"
  inputs := #["Bhc_W_m2", "G0_W_m2", "h_rad"]
  outputs := #["Kb"]
  exact := false
  eval := fun xs => #[beamClearness xs[0]! xs[1]! xs[2]!]
  cases := #[c "shaded_zero" "guard" #[0.0, 1367.0, 0.5], c "noon" "interior" #[503.7102, 1400.0, 0.594],
    c "low" "interior" #[10.0, 1367.0, 0.05], c "zenith" "boundary" #[1000.0, 1367.0, halfPi]]

private def gammaCases : Array Case :=
  #[c "flat_anchor" "anchor" #[0.0], c "g_0_1" "interior" #[0.1], c "g_30deg" "interior" #[0.5235987755982988],
    c "g_1_0" "interior" #[1.0], c "g_90deg" "boundary" #[halfPi]]

def skyViewSpec : Spec where
  id := "radiation.sky_view_fraction"
  leanDecl := "EEMT.Radiation.skyViewFraction"
  inputs := #["gamma_rad"]
  outputs := #["r_i"]
  exact := false
  eval := fun xs => #[skyViewFraction xs[0]!]
  cases := gammaCases

def groundViewSpec : Spec where
  id := "radiation.ground_view_fraction"
  leanDecl := "EEMT.Radiation.groundViewFraction"
  inputs := #["gamma_rad"]
  outputs := #["r_g"]
  exact := false
  eval := fun xs => #[groundViewFraction xs[0]!]
  cases := gammaCases

def diffuseSlopeFnSpec : Spec where
  id := "radiation.diffuse_slope_function"
  leanDecl := "EEMT.Radiation.diffuseSlopeFn"
  inputs := #["gamma_rad"]
  outputs := #["f"]
  exact := false
  eval := fun xs => #[diffuseSlopeFn xs[0]!]
  cases := gammaCases

def diffuseNSpec : Spec where
  id := "radiation.diffuse_n_term"
  leanDecl := "EEMT.Radiation.diffuseNSunlit"
  inputs := #["Kb"]
  outputs := #["N"]
  exact := false
  eval := fun xs => #[diffuseNSunlit xs[0]!]
  cases := #[c "kb0" "boundary" #[0.0], c "kb_0_25" "interior" #[0.25], c "kb_0_5" "interior" #[0.5],
    c "kb_0_709" "interior" #[0.709], c "kb1" "boundary" #[1.0]]

def diffuseSkyFnSpec : Spec where
  id := "radiation.diffuse_sky_function"
  leanDecl := "EEMT.Radiation.diffuseSkyFn"
  inputs := #["gamma_rad", "N"]
  outputs := #["F"]
  exact := false
  eval := fun xs => #[diffuseSkyFn xs[0]! xs[1]!]
  cases := Id.run do
    let mut cs := #[]
    for g in [0.0, 0.5235987755982988, halfPi] do
      for n in [-1.39767, -0.3, 0.00263, 0.252271] do
        cs := cs.push (c s!"g{g}_N{n}" (if g == 0.0 then "anchor" else "interior") #[g, n])
    return cs

def sunSurfaceAzimuthDiffSpec : Spec where
  id := "radiation.sun_surface_azimuth_difference"
  leanDecl := "EEMT.Radiation.sunSurfaceAzimuthDiff"
  inputs := #["A0_rad", "AN_rad"]
  outputs := #["A_LN_rad"]
  exact := false
  eval := fun xs => #[sunSurfaceAzimuthDiff xs[0]! xs[1]!]
  cases := #[c "same" "interior" #[1.0, 1.0], c "east_sun_south_slope" "interior" #[halfPi, piF],
    c "wrap_plus" "guard" #[6.0, 0.5], c "wrap_minus" "guard" #[0.5, 6.0],
    c "diff_just_below_pi" "guard" #[3.6, 0.46], c "diff_just_above_pi" "guard" #[3.7, 0.5],
    c "ends" "boundary" #[twoPi, 0.0], c "ends_rev" "boundary" #[0.0, twoPi],
    -- exactly at the two wrap tests (`π < A0 - AN` and `A0 - AN < -π` are both false): no wrap
    c "diff_eq_pi" "guard" #[piF, 0.0], c "diff_eq_minus_pi" "guard" #[0.0, piF],
    c "diff_just_above_minus_pi" "guard" #[0.46, 3.6], c "diff_just_below_minus_pi" "guard" #[0.5, 3.7]]

def diffuseTiltedSunlitSpec : Spec where
  id := "radiation.diffuse_tilted_sunlit"
  leanDecl := "EEMT.Radiation.diffuseTiltedSunlit"
  inputs := #["Dhc_W_m2", "gamma_rad", "Kb", "s0", "h_rad"]
  outputs := #["Dic_W_m2"]
  exact := false
  eval := fun xs => #[diffuseTiltedSunlit xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[c "flat_limit_anchor" "anchor" #[80.0, 0.0, 0.6, 0.479425538604203, 0.5],
    c "kb0" "interior" #[80.0, 0.5235987755982988, 0.0, 0.7, 0.5],
    c "south30_noon" "interior" #[80.0, 0.5235987755982988, 0.6, 0.85, 0.6],
    c "north30" "interior" #[80.0, 0.5235987755982988, 0.6, 0.1, 0.6],
    c "h_at_0_1" "guard" #[30.0, 0.5235987755982988, 0.4, 0.3, 0.1],
    c "steep_zenith" "boundary" #[120.0, halfPi, 1.0, 1.0, halfPi]]

def diffuseTiltedLowSunSpec : Spec where
  id := "radiation.diffuse_tilted_low_sun"
  leanDecl := "EEMT.Radiation.diffuseTiltedLowSun"
  inputs := #["Dhc_W_m2", "gamma_rad", "Kb", "A_LN_rad", "h_rad"]
  outputs := #["Dic_W_m2"]
  exact := false
  eval := fun xs => #[diffuseTiltedLowSun xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := Id.run do
    let mut cs := #[]
    for h in [0.02, 0.05, 0.0999] do
      for g in [0.1, 0.5236] do
        for a in [0.0, 1.0, 2.5, -2.5] do
          cs := cs.push (c s!"h{h}_g{g}_a{a}" (if h == 0.0999 then "guard" else "interior") #[20.0, g, 0.5, a, h])
    -- registry DNP witness: negative value (h 5.67 deg, slope 8.07 deg, A_LN 134.3 deg, Kb 0.709)
    cs := cs.push (c "negative_witness" "regression" #[20.0, 0.14084807, 0.709, 2.34397716, 0.09896016])
    cs := cs.push (c "flat_limit_gamma0" "anchor" #[20.0, 0.0, 0.5, 1.0, 0.05])
    return cs

def diffuseTiltedShadowSpec : Spec where
  id := "radiation.diffuse_tilted_shadow"
  leanDecl := "EEMT.Radiation.diffuseTiltedShadow"
  inputs := #["Dhc_W_m2", "gamma_rad"]
  outputs := #["Dic_W_m2"]
  exact := false
  eval := fun xs => #[diffuseTiltedShadow xs[0]! xs[1]!]
  cases := #[c "flat_anchor" "anchor" #[64.85, 0.0], c "g30" "interior" #[64.85, 0.5235987755982988],
    c "g1" "interior" #[64.85, 1.0], c "g90" "boundary" #[64.85, halfPi]]

def reflectedTiltedSpec : Spec where
  id := "radiation.reflected_tilted"
  leanDecl := "EEMT.Radiation.reflectedTilted"
  inputs := #["rho_g", "Ghc_W_m2", "gamma_rad"]
  outputs := #["Ri_W_m2"]
  exact := false
  eval := fun xs => #[reflectedTilted xs[0]! xs[1]! xs[2]!]
  cases := #[c "flat_anchor" "anchor" #[0.2, 583.7, 0.0], c "south30" "interior" #[0.2, 583.7, 0.5235987755982988],
    c "shaded_beam_dropped" "regression" #[0.2, 72.7, 0.5235987755982988],
    c "rho0" "boundary" #[0.0, 583.7, 0.5235987755982988], c "rho1_g90" "boundary" #[1.0, 583.7, halfPi]]

private def jencoCases : Array Case := Id.run do
  let mut cs := #[]
  for φ in [-0.7854, 0.0, 0.5674, 1.2] do
    for g in [0.0, 0.5235987755982988, 1.4] do
      for a in [0.3, 1.5707963267948966, 3.141592653589793, 4.4, 6.0] do
        cs := cs.push (c s!"lat{φ}_g{g}_a{a}" (if g == 0.0 then "anchor" else "interior") #[φ, g, a])
  cs := cs.push (c "lat_south_pole_boundary" "boundary" #[-halfPi, 0.3, 2.0])
  cs := cs.push (c "lat_north_pole_boundary" "boundary" #[halfPi, halfPi, 0.0])
  return cs

def jencoSinLatSpec : Spec where
  id := "radiation.jenco_equivalent_latitude"
  leanDecl := "EEMT.Radiation.jencoSinLat"
  inputs := #["lat_rad", "gamma_rad", "AN_rad"]
  outputs := #["sin_lat_eq"]
  exact := false
  eval := fun xs => #[jencoSinLat xs[0]! xs[1]! xs[2]!]
  cases := jencoCases

def jencoPQSpec : Spec where
  id := "radiation.jenco_pq"
  leanDecl := "EEMT.Radiation.jencoPQ"
  inputs := #["lat_rad", "gamma_rad", "AN_rad"]
  outputs := #["p", "q"]
  exact := false
  eval := fun xs => let r := jencoPQ xs[0]! xs[1]! xs[2]!; #[r.1, r.2]
  cases := jencoCases

def jencoLambdaSpec : Spec where
  id := "radiation.jenco_relative_longitude"
  leanDecl := "EEMT.Radiation.jencoLambda"
  inputs := #["p", "q"]
  outputs := #["lambda_rad"]
  exact := false
  eval := fun xs => #[jencoLambda xs[0]! xs[1]!]
  cases := #[c "east_facing" "interior" #[0.5, 0.8], c "q_neg_p_pos" "interior" #[0.5, -0.8],
    c "q_neg_p_neg" "interior" #[-0.5, -0.8], c "q_pos_p_neg" "interior" #[-0.5, 0.8],
    c "q_zero_p_pos" "guard" #[0.6, 0.0], c "q_zero_p_neg" "guard" #[-0.6, 0.0],
    c "p_zero_q_pos" "guard" #[0.0, 0.9], c "corner" "boundary" #[1.0, -1.0]]

def jencoLambdaGrassSpec : Spec where
  id := "radiation.jenco_relative_longitude_grass"
  leanDecl := "EEMT.Radiation.jencoLambdaGrass"
  inputs := #["p", "q", "AN_rad"]
  outputs := #["lambda_rad"]
  exact := false
  eval := fun xs => #[jencoLambdaGrass xs[0]! xs[1]! xs[2]!]
  cases := #[c "east_q_pos" "interior" #[0.5, 0.8, 1.0], c "east_q_neg" "interior" #[0.5, -0.8, 2.0],
    c "west_q_pos" "interior" #[-0.5, 0.8, 4.0], c "west_q_neg" "interior" #[-0.5, -0.8, 5.0],
    c "q_zero_east" "guard" #[0.6, 0.0, 1.2], c "q_zero_west" "guard" #[-0.6, 0.0, 4.5],
    c "aspect_2pi" "boundary" #[-0.0001, 0.7, twoPi],
    -- exactly at the `A_N ≤ π` test: east branch
    c "aspect_pi" "guard" #[0.5, 0.8, piF]]

private def incidenceCases : Array Case := Id.run do
  let mut cs := #[]
  for φ in [0.5674, -0.6] do
    for δ in [-0.4091, 0.0, 0.4091] do
      for T in [-1.0, 0.0, 0.7854] do
        for (g, a) in [(0.0, 0.0), (0.5235987755982988, piF), (0.5235987755982988, 0.0),
                        (0.5235987755982988, halfPi), (1.2, 4.0)] do
          cs := cs.push (c s!"lat{φ}_d{δ}_T{T}_g{g}_a{a}" (if g == 0.0 then "anchor" else "interior") #[φ, δ, T, g, a])
  cs := cs.push (c "south30_noon_day355" "regression" #[0.5674, -0.4091, 0.0, 0.5235987755982988, piF])
  cs := cs.push (c "midnight_boundary" "boundary" #[0.5674, 0.4091, piF, 0.5235987755982988, 2.0])
  return cs

def cosIncidenceSpec : Spec where
  id := "radiation.cos_incidence"
  leanDecl := "EEMT.Radiation.cosIncidence"
  inputs := #["lat_rad", "decl_rad", "T_rad", "gamma_rad", "AN_rad"]
  outputs := #["s0"]
  exact := false
  eval := fun xs => #[cosIncidence xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := incidenceCases ++ GrassFixture.cosIncidenceCases

def cosIncidenceJencoSpec : Spec where
  id := "radiation.cos_incidence_jenco"
  leanDecl := "EEMT.Radiation.cosIncidenceJenco"
  inputs := #["decl_rad", "T_rad", "lat_eq_rad", "lambda_rad"]
  outputs := #["s0"]
  exact := false
  eval := fun xs => #[cosIncidenceJenco xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[c "flat_lambda0" "anchor" #[0.4091, 0.0, 0.5674, 0.0], c "tilted" "interior" #[-0.4091, -1.0, 0.2, 0.6],
    c "morning" "interior" #[0.1, -1.5, 0.9, -0.3], c "lambda_pi" "boundary" #[0.0, 0.5, -0.4, 3.141592653589793]]

def cosIncidenceHorizonSpec : Spec where
  id := "radiation.cos_incidence_horizon_form"
  leanDecl := "EEMT.Radiation.cosIncidenceHorizon"
  inputs := #["beta_rad", "Z_rad", "phi_s_rad", "phi_n_rad"]
  outputs := #["cos_theta_i"]
  exact := false
  eval := fun xs => #[cosIncidenceHorizon xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[c "flat" "anchor" #[0.0, 0.9, 2.0, 1.0], c "south30_sun_south" "interior" #[0.5235987755982988, 1.0, piF, piF],
    c "facing_away" "interior" #[0.5235987755982988, 1.2, 0.0, piF], c "vertical_sun_horizon" "boundary" #[halfPi, halfPi, 1.0, 1.0]]

def incidenceAngleSpec : Spec where
  id := "radiation.incidence_angle_output"
  leanDecl := "EEMT.Radiation.incidenceAngleDeg"
  inputs := #["s0"]
  outputs := #["theta_deg"]
  exact := false
  eval := fun xs => #[incidenceAngleDeg xs[0]!]
  cases := #[c "tiny" "boundary" #[0.000001], c "sin_34deg" "interior" #[0.559939],
    c "half" "anchor" #[0.5], c "one" "boundary" #[1.0]] ++ GrassFixture.incidenceAngleCases

def flatSlopeSpec : Spec where
  id := "radiation.horizontal_branch_predicate"
  leanDecl := "EEMT.Radiation.flatSlope"
  inputs := #["gamma_rad"]
  outputs := #["flat"]
  exact := true
  eval := fun xs => #[flatSlope xs[0]!]
  cases := #[c "slope0" "guard" #[0.0], c "slope_1e_7" "guard" #[0.0000001], c "slope_1e_6" "guard" #[0.000001],
    c "slope_0_1" "interior" #[0.1], c "slope_90" "boundary" #[halfPi]]

def globalTiltedSpec : Spec where
  id := "radiation.global_tilted"
  leanDecl := "EEMT.Radiation.globalTilted"
  inputs := #["Bic_W_m2", "Dic_W_m2", "Ri_W_m2"]
  outputs := #["Gic_W_m2"]
  exact := false
  eval := fun xs => #[globalTilted xs[0]! xs[1]! xs[2]!]
  cases := #[c "shaded" "guard" #[0.0, 64.85, 0.97], c "south30_noon" "interior" #[700.0, 85.0, 8.2],
    c "negative_low_sun_diffuse" "regression" #[0.0, -3.33, 0.1]]

/-! ## Daily integration (synthetic irradiance; the kernels' mechanics are what is tested) -/

/-- Synthetic solar altitude proxy `(t - t_sr)(t_ss - t)` (positive strictly between sunrise and
sunset); only its sign matters to the kernels. -/
def synthAlt (tsr tss t : Float) : Float := (t - tsr) * (tss - t)

/-- Synthetic irradiance: a parabola with peak `gpk` at mid-day. -/
def synthG (tsr tss gpk t : Float) : Float :=
  gpk * 4.0 * synthAlt tsr tss t / ((tss - tsr) * (tss - tsr))

private def dayCases : Array Case :=
  #[c "day355_step0_25" "interior" #[0.25, 7.0693, 16.9307], c "day355_step0_5" "interior" #[0.5, 7.0693, 16.9307],
    c "day172_step0_5" "interior" #[0.5, 4.9306, 19.0694], c "equinox_step0_25" "interior" #[0.25, 6.0, 18.0],
    c "legacy_step15_sr_le_7_5" "regression" #[15.0, 7.0693, 16.9307],
    c "legacy_step15_sr_gt_7_5" "regression" #[15.0, 7.6, 16.4],
    c "two_samples_witness" "regression" #[1.0, 6.4, 7.6],
    c "guard_half_step_below" "guard" #[0.5, 6.2499, 17.6], c "guard_half_step_at" "guard" #[0.5, 6.25, 17.6],
    c "guard_half_step_above" "guard" #[0.5, 6.2501, 17.6], c "step_24" "boundary" #[24.0, 6.0, 18.0],
    c "step_0_01" "boundary" #[0.01, 6.0, 18.0]]

/-- The guard cases above put sunset 0.15 h off the sample grid: the first-sample threshold is
what they test. `sunset_on_grid_ieee` puts sunset exactly on the grid (`6.25 + 23 · 0.5 = 17.75`):
the kernel loop in hours samples 17.75 (24 samples); GRASS 8.5.0 runs the same loop in hour angles
(`T += Δt·π/12`, stop once `T > (t_ss - 12)·π/12`, main.c:1394-1441), and a binary64 transcription
of that loop overshoots and stops at 17.25 (23 samples; r.sun itself was not run). Over ℝ the two
loops agree. This case is an IEEE-only GRASS divergence (registry row
`radiation.daily_sample_times`); a port of GRASS's angle loop is expected to fail it and no other
case. It is a case of `daily_sample_times` only, not of the daily sums built on `dayCases`. -/
def sampleTimesSpec : Spec where
  id := "radiation.daily_sample_times"
  leanDecl := "EEMT.Radiation.sampleTimes"
  inputs := #["step_h", "t_sr_h", "t_ss_h"]
  outputs := #["t_first_h", "n_samples", "t_last_h"]
  exact := false
  eval := fun xs =>
    #[firstSampleTime xs[0]! xs[1]!, sampleCount xs[0]! xs[1]! xs[2]!, lastSampleTime xs[0]! xs[1]! xs[2]!]
  cases := dayCases.push (c "sunset_on_grid_ieee" "regression" #[0.5, 6.25, 17.75])

def dailyIrradiationSpec : Spec where
  id := "radiation.daily_irradiation"
  leanDecl := "EEMT.Radiation.dailyIrradiation"
  inputs := #["step_h", "t_sr_h", "t_ss_h", "G_peak_W_m2"]
  outputs := #["H_Wh_m2"]
  exact := false
  eval := fun xs =>
    #[dailyIrradiation xs[0]! (synthAlt xs[1]! xs[2]!) (synthG xs[1]! xs[2]! xs[3]!)
        (sampleTimes xs[0]! xs[1]! xs[2]!)]
  cases := dayCases.map fun cs => { cs with inputs := cs.inputs.push 900.0 }

def insolationTimeSpec : Spec where
  id := "radiation.insolation_time"
  leanDecl := "EEMT.Radiation.insolationTime"
  inputs := #["step_h", "t_sr_h", "t_ss_h", "t_lit_h"]
  outputs := #["t_ins_h"]
  exact := false
  eval := fun xs =>
    #[insolationTime xs[0]! (synthAlt xs[1]! xs[2]!) (fun t => t - xs[3]!) (fun _ => 1.0)
        (sampleTimes xs[0]! xs[1]! xs[2]!)]
  cases := (dayCases.map fun cs => { cs with inputs := cs.inputs.push 0.0 }).push
    (c "east_facing_lit_after_10h" "interior" #[0.5, 7.0693, 16.9307, 10.0])

def docSampleCountSpec : Spec where
  id := "radiation.doc_sample_count"
  leanDecl := "EEMT.Radiation.docSampleCount"
  inputs := #["step_h", "t_sr_h", "t_ss_h"]
  outputs := #["n_doc"]
  exact := false
  eval := fun xs => #[docSampleCount xs[0]! xs[1]! xs[2]!]
  cases := dayCases

/-! ## Documented and notebook forms -/

def linkeDefinitionSpec : Spec where
  id := "radiation.linke_turbidity_definition"
  leanDecl := "EEMT.Radiation.linkeTurbidity"
  inputs := #["delta_atm", "delta_clean"]
  outputs := #["T_L"]
  exact := false
  eval := fun xs => #[linkeTurbidity xs[0]! xs[1]!]
  cases := #[c "clean" "anchor" #[0.1, 0.1], c "default_1_9" "interior" #[0.19, 0.1], c "hazy" "interior" #[0.8, 0.1]]

def linkeEstimateSpec : Spec where
  id := "radiation.linke_turbidity_estimate"
  leanDecl := "EEMT.Radiation.linkeEstimate"
  inputs := #["lat_deg", "z_km", "month"]
  outputs := #["T_L"]
  exact := false
  eval := fun xs => #[linkeEstimate xs[0]! xs[1]! xs[2]!]
  cases := #[c "lat32_z2_5_jan" "regression" #[32.0, 2.5, 1.0], c "lat32_z2_5_jul" "regression" #[32.0, 2.5, 7.0],
    c "lat45_sea_mar" "interior" #[45.0, 0.0, 3.0], c "lat70_z1" "interior" #[-70.0, 1.0, 6.0],
    c "clip_low_z7" "guard" #[32.0, 7.0, 12.0], c "lat_35_edge" "guard" #[35.0, 0.0, 3.0],
    -- exactly at `60 < |lat|` (both signs) and at the clip `raw < 1` (raw = (4 - 3)(1 + 0.3 sin 0) = 1)
    c "lat_60_edge" "guard" #[60.0, 0.0, 3.0], c "lat_minus_60_edge" "guard" #[-60.0, 0.0, 3.0],
    c "clip_at_1" "guard" #[32.0, 6.0, 3.0]]

def docDiffuseSkyViewSpec : Spec where
  id := "radiation.doc_diffuse_sky_view"
  leanDecl := "EEMT.Radiation.docDiffuseSkyView"
  inputs := #["I0_W_m2", "tau_d", "F_sky"]
  outputs := #["I_diffuse_W_m2"]
  exact := false
  eval := fun xs => #[docDiffuseSkyView xs[0]! xs[1]! xs[2]!]
  cases := #[c "open_sky_anchor" "anchor" #[1367.0, 0.2, 1.0],
    c "plane_30deg" "interior" #[1367.0, 0.2, 0.9330127018922193],
    c "valley" "interior" #[1361.0, 0.15, 0.6], c "tau0" "boundary" #[1413.0, 0.0, 0.8],
    c "fsky0" "boundary" #[1321.0, 0.3, 0.0]]

def docReflectedSpec : Spec where
  id := "radiation.doc_reflected_terrain"
  leanDecl := "EEMT.Radiation.docReflectedTerrain"
  inputs := #["rho", "I_direct_W_m2", "I_diffuse_W_m2", "F_terrain"]
  outputs := #["I_refl_W_m2"]
  exact := false
  eval := fun xs => #[docReflectedTerrain xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[c "south30_noon" "regression" #[0.2, 700.0, 85.0, 0.0669872981077807],
    c "rho0" "boundary" #[0.0, 700.0, 85.0, 0.5], c "full" "boundary" #[1.0, 700.0, 85.0, 1.0]]

def slopeFlatRatioSpec : Spec where
  id := "radiation.slope_flat_ratio"
  leanDecl := "EEMT.Radiation.slopeFlatRatio"
  inputs := #["I_slope", "I_flat"]
  outputs := #["ratio"]
  exact := false
  eval := fun xs => #[slopeFlatRatio xs[0]! xs[1]!]
  cases := #[c "equal_anchor" "anchor" #[5000.0, 5000.0], c "south" "interior" #[6200.0, 5000.0],
    c "north" "interior" #[2100.0, 5000.0], c "dark" "boundary" #[0.0, 5000.0]]

def qcAnnualSpec : Spec where
  id := "radiation.qc_annual_range"
  leanDecl := "EEMT.Radiation.qcAnnualInRange"
  inputs := #["H_MJ_m2_yr"]
  outputs := #["in_range"]
  exact := true
  eval := fun xs => #[qcAnnualInRange xs[0]!]
  cases := #[c "below" "guard" #[1000.0], c "s1_step15" "regression" #[5333.0], c "s1_step0_25" "regression" #[8047.0],
    c "above" "guard" #[9000.0], c "zero" "boundary" #[0.0]]

def nbSlopeFactorSpec : Spec where
  id := "radiation.nb_slope_radiation_factor"
  leanDecl := "EEMT.Radiation.nbSlopeFactor"
  inputs := #["h_rad", "beta_rad", "aspect_rad", "AN_rad"]
  outputs := #["f"]
  exact := false
  eval := fun xs => #[nbSlopeFactor xs[0]! xs[1]! xs[2]! xs[3]!]
  cases := #[c "night" "guard" #[-0.1, 0.5235987755982988, piF, piF],
    c "south_slope_sun_south" "interior" #[1.0, 0.5235987755982988, piF, piF],
    c "north_slope_sun_south_clamped" "guard" #[0.3, 1.2, 0.0, piF],
    c "east_morning" "interior" #[0.4, 0.5235987755982988, halfPi, 1.4],
    c "flat" "anchor" #[0.7, 0.0, 1.0, 2.0],
    -- exactly at `0 < h` (night branch, 0) and just above it
    c "h_zero" "guard" #[0.0, 0.5235987755982988, piF, piF],
    c "h_1e_6" "guard" #[0.000001, 0.5235987755982988, piF, piF],
    -- exactly at the clamp `s < 0`: h = β = 0.5 and A_N - aspect = π give
    -- s = sin h cos β - cos h sin β = 0 in IEEE (cos π = -1)
    c "incidence_zero" "guard" #[0.5, 0.5, 0.0, piF]]

def radiationFamily : Family := { name := "radiation", specs := #[
  refractionCorrectionSpec, refractedAltitudeSpec, pressureCorrectionSpec, opticalAirMassSpec,
  rayleighSpec, beamTransmittanceSpec, beamNormalSpec, beamHorizontalSpec, beamTiltedSpec,
  diffuseTransmissionSpec, diffuseA1RawSpec, diffuseA1Spec, diffuseA2Spec, diffuseA3Spec,
  diffuseAltitudeFnSpec, diffuseHorizontalSpec, globalHorizontalSpec, beamClearnessSpec,
  skyViewSpec, groundViewSpec, diffuseSlopeFnSpec, diffuseNSpec, diffuseSkyFnSpec,
  sunSurfaceAzimuthDiffSpec, diffuseTiltedSunlitSpec, diffuseTiltedLowSunSpec,
  diffuseTiltedShadowSpec, reflectedTiltedSpec, jencoSinLatSpec, jencoPQSpec, jencoLambdaSpec,
  jencoLambdaGrassSpec, cosIncidenceSpec, cosIncidenceJencoSpec, cosIncidenceHorizonSpec,
  incidenceAngleSpec, flatSlopeSpec, globalTiltedSpec, sampleTimesSpec, dailyIrradiationSpec,
  insolationTimeSpec, docSampleCountSpec, linkeDefinitionSpec, linkeEstimateSpec,
  docDiffuseSkyViewSpec, docReflectedSpec, slopeFlatRatioSpec, qcAnnualSpec, nbSlopeFactorSpec] }

end EEMT.RefVec
