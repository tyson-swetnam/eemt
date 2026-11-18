-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.TerrainHorizon
import EEMTKernel.TerrainHorizonLegacy
import EEMTKernel.RefVec
/-!
# Reference-vector cases for the `terrain` and `horizon` families

`terrainHorizonFamily` (file `terrain-horizon.json`) holds one spec per tier-1/2 row, keyed by
the row's kernel; extra outputs evaluate sibling kernels of the same row (e.g. `slopePercent`).
`terrainHorizonLegacyFamily` (file `terrain-horizon_legacy.json`) holds the `EEMT.Legacy.*` test
oracles named by the approved decisions, with domain and tolerance from the row's
`lean.legacy_refvec`. Horizon samples are passed as three `(L_k, z_k)` pairs in march order.
Classes: interior, boundary, guard (both sides of a branch), anchor (a value proved in
`EEMTVerify.TerrainHorizon.*`), regression (discriminating input of an SDR).
-/
namespace EEMT.RefVec

/-- `(xs[i], xs[i+1]), (xs[i+2], xs[i+3]), …` as a sample list. -/
def pairs (xs : Array Float) (i : Nat) : List (Float × Float) :=
  (List.range ((xs.size - i) / 2)).map fun k => (xs[i + 2 * k]!, xs[i + 2 * k + 1]!)

/-- `terrain.horn_dzdx`. -/
def hornDzDxSpec : Spec where
  id := "terrain.horn_dzdx"
  leanDecl := "EEMT.Terrain.hornDzDx"
  inputs := #["z_NW", "z_W", "z_SW", "z_NE", "z_E", "z_SE", "dx_m"]
  outputs := #["p"]
  exact := false
  eval := fun xs => #[Terrain.hornDzDx xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    { name := "plane_p0_1_10m", cls := "anchor", inputs := #[99.5, 99.0, 98.5, 101.5, 101.0, 100.5, 10.0] },
    { name := "quadratic_p0_2_5m", cls := "anchor", inputs := #[46.875, 49.25, 50.875, 49.875, 51.25, 51.875, 5.0] },
    { name := "cubic_x3_2m", cls := "anchor", inputs := #[-8.0, -8.0, -8.0, 8.0, 8.0, 8.0, 2.0] },
    { name := "sdr035_witness_10m", cls := "regression", inputs := #[105.0, 104.0, 100.0, 100.0, 99.0, 97.0, 10.0] },
    { name := "sdr035_witness_mirror_ew", cls := "interior", inputs := #[100.0, 99.0, 97.0, 105.0, 104.0, 100.0, 10.0] },
    { name := "flat_1000m_30m", cls := "anchor", inputs := #[1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 30.0] },
    { name := "steep_alpine_30m", cls := "interior", inputs := #[8800.0, 8650.0, 8300.0, 8500.0, 8100.0, 7600.0, 30.0] },
    { name := "below_sea_level_1m", cls := "interior", inputs := #[-400.0, -410.0, -415.0, -430.0, -440.0, -450.0, 1.0] },
    { name := "cell_min_0_01m", cls := "boundary", inputs := #[105.0, 104.0, 100.0, 100.0, 99.0, 97.0, 0.01] },
    { name := "cell_max_100km", cls := "boundary", inputs := #[8800.0, 8650.0, 8300.0, 8500.0, 8100.0, 7600.0, 100000.0] },
    { name := "z_bounds", cls := "boundary", inputs := #[-500.0, -500.0, -500.0, 9000.0, 9000.0, 9000.0, 1000.0] }
  ]

/-- `terrain.horn_dzdy`. -/
def hornDzDySpec : Spec where
  id := "terrain.horn_dzdy"
  leanDecl := "EEMT.Terrain.hornDzDy"
  inputs := #["z_NW", "z_N", "z_NE", "z_SW", "z_S", "z_SE", "dy_m"]
  outputs := #["q"]
  exact := false
  eval := fun xs => #[Terrain.hornDzDy xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    { name := "plane_q0_05_10m", cls := "anchor", inputs := #[99.5, 100.5, 101.5, 98.5, 99.5, 100.5, 10.0] },
    { name := "quadratic_q_m0_3_5m", cls := "anchor", inputs := #[46.875, 48.125, 49.875, 50.875, 51.125, 51.875, 5.0] },
    { name := "sdr035_witness_10m", cls := "regression", inputs := #[105.0, 103.0, 100.0, 100.0, 98.0, 97.0, 10.0] },
    { name := "flat_1000m_30m", cls := "anchor", inputs := #[1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 30.0] },
    { name := "steep_alpine_30m", cls := "interior", inputs := #[8800.0, 8700.0, 8500.0, 8300.0, 8000.0, 7600.0, 30.0] },
    { name := "below_sea_level_1m", cls := "interior", inputs := #[-400.0, -420.0, -430.0, -415.0, -430.0, -450.0, 1.0] },
    { name := "cell_min_0_01m", cls := "boundary", inputs := #[105.0, 103.0, 100.0, 100.0, 98.0, 97.0, 0.01] },
    { name := "cell_max_100km", cls := "boundary", inputs := #[8800.0, 8700.0, 8500.0, 8300.0, 8000.0, 7600.0, 100000.0] },
    { name := "z_bounds", cls := "boundary", inputs := #[9000.0, 9000.0, 9000.0, -500.0, -500.0, -500.0, 1000.0] }
  ]

/-- `terrain.central_difference_gradient`. -/
def centralDiffSpec : Spec where
  id := "terrain.central_difference_gradient"
  leanDecl := "EEMT.Terrain.centralDiff"
  inputs := #["z_hi", "z_lo", "d_m"]
  outputs := #["gradient"]
  exact := false
  eval := fun xs => #[Terrain.centralDiff xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "plane_p0_1_10m", cls := "anchor", inputs := #[101.0, 99.0, 10.0] },
    { name := "quadratic_p0_2_5m", cls := "anchor", inputs := #[51.25, 49.25, 5.0] },
    { name := "quadratic_q_m0_3_5m", cls := "anchor", inputs := #[48.125, 51.125, 5.0] },
    { name := "sdr035_witness_p_10m", cls := "regression", inputs := #[99.0, 104.0, 10.0] },
    { name := "flat", cls := "anchor", inputs := #[1000.0, 1000.0, 30.0] },
    { name := "steep_30m", cls := "interior", inputs := #[8100.0, 8650.0, 30.0] },
    { name := "cell_min", cls := "boundary", inputs := #[101.0, 100.0, 0.01] },
    { name := "cell_max", cls := "boundary", inputs := #[9000.0, -500.0, 100000.0] }
  ]

/-- `terrain.slope_from_gradient`. -/
def slopeFromGradientSpec : Spec where
  id := "terrain.slope_from_gradient"
  leanDecl := "EEMT.Terrain.slopeFromGradient"
  inputs := #["p", "q"]
  outputs := #["beta_rad", "slope_percent"]
  exact := false
  eval := fun xs => #[Terrain.slopeFromGradient xs[0]! xs[1]!, Terrain.slopePercent xs[0]! xs[1]!]
  cases := #[
    { name := "flat", cls := "anchor", inputs := #[0.0, 0.0] },
    { name := "tiny_1e-12", cls := "guard", inputs := #[1e-12, 0.0] },
    { name := "deg45_east", cls := "anchor", inputs := #[-1.0, 0.0] },
    { name := "deg45_diag", cls := "anchor", inputs := #[0.6, -0.8] },
    { name := "sdr035_witness", cls := "interior", inputs := #[-0.225, 0.2125] },
    { name := "gentle", cls := "interior", inputs := #[0.05, 0.02] },
    { name := "steep", cls := "interior", inputs := #[3.0, -4.0] },
    { name := "grad_min", cls := "boundary", inputs := #[-1000.0, -1000.0] },
    { name := "grad_max", cls := "boundary", inputs := #[1000.0, 1000.0] }
  ]

/-- `terrain.aspect_compass`. -/
def aspectCompassSpec : Spec where
  id := "terrain.aspect_compass"
  leanDecl := "EEMT.Terrain.aspectCompass"
  inputs := #["p", "q"]
  outputs := #["c_rad"]
  exact := false
  eval := fun xs => #[Terrain.aspectCompass xs[0]! xs[1]!]
  cases := #[
    { name := "north_facing", cls := "anchor", inputs := #[0.0, -0.5] },
    { name := "east_facing", cls := "anchor", inputs := #[-0.5, 0.0] },
    { name := "south_facing", cls := "anchor", inputs := #[0.0, 0.5] },
    { name := "west_facing", cls := "anchor", inputs := #[0.5, 0.0] },
    { name := "north_wrap_west_side", cls := "guard", inputs := #[1e-09, -1.0] },
    { name := "north_wrap_east_side", cls := "guard", inputs := #[-1e-09, -1.0] },
    { name := "wrap_rounds_to_2pi", cls := "guard", inputs := #[1e-17, -1.0] },
    { name := "northeast", cls := "interior", inputs := #[-0.3, -0.3] },
    { name := "southwest", cls := "interior", inputs := #[0.2, 0.2] },
    { name := "sdr035_witness", cls := "interior", inputs := #[-0.225, 0.2125] },
    { name := "sdr021_east_regression", cls := "regression", inputs := #[-0.5773502691896257, 0.0] },
    { name := "grad_bounds", cls := "boundary", inputs := #[1000.0, -1000.0] }
  ]

/-- `terrain.aspect_ccw_east`. -/
def aspectCcwEastSpec : Spec where
  id := "terrain.aspect_ccw_east"
  leanDecl := "EEMT.Terrain.aspectCcwEast"
  inputs := #["p", "q"]
  outputs := #["theta_deg"]
  exact := false
  eval := fun xs => #[Terrain.aspectCcwEast xs[0]! xs[1]!]
  cases := #[
    { name := "flat_sentinel", cls := "guard", inputs := #[0.0, 0.0] },
    { name := "tiny_gradient", cls := "guard", inputs := #[1e-12, 0.0] },
    { name := "north_facing_90", cls := "anchor", inputs := #[0.0, -0.5] },
    { name := "west_facing_180", cls := "anchor", inputs := #[0.5, 0.0] },
    { name := "south_facing_270", cls := "anchor", inputs := #[0.0, 0.5] },
    { name := "east_facing_360", cls := "anchor", inputs := #[-0.5, 0.0] },
    { name := "east_rotated_north", cls := "guard", inputs := #[-0.5, -1e-09] },
    { name := "east_rotated_south", cls := "guard", inputs := #[-0.5, 1e-09] },
    { name := "northeast", cls := "interior", inputs := #[-0.3, -0.3] },
    { name := "sdr035_witness", cls := "interior", inputs := #[-0.225, 0.2125] },
    { name := "grad_bounds", cls := "boundary", inputs := #[-1000.0, 1000.0] }
  ]

/-- `terrain.aspect_rsun_grass_internal`. -/
def aspectRsunInternalSpec : Spec where
  id := "terrain.aspect_rsun_grass_internal"
  leanDecl := "EEMT.Terrain.aspectRsunInternal"
  inputs := #["theta_deg"]
  outputs := #["a_int_rad"]
  exact := false
  eval := fun xs => #[Terrain.aspectRsunInternal xs[0]!]
  cases := #[
    { name := "flat_sentinel_0", cls := "guard", inputs := #[0.0] },
    { name := "east_tiny", cls := "guard", inputs := #[1e-09] },
    { name := "below_90", cls := "guard", inputs := #[89.999] },
    { name := "north_90", cls := "guard", inputs := #[90.0] },
    { name := "above_90", cls := "guard", inputs := #[90.001] },
    { name := "west_180", cls := "anchor", inputs := #[180.0] },
    { name := "south_270", cls := "anchor", inputs := #[270.0] },
    { name := "east_360", cls := "boundary", inputs := #[360.0] },
    { name := "interior_45", cls := "interior", inputs := #[45.0] },
    { name := "interior_200", cls := "interior", inputs := #[200.0] }
  ]

/-- `terrain.aspect_kernel_frame`. -/
def normalDotSunSpec : Spec where
  id := "terrain.aspect_kernel_frame"
  leanDecl := "EEMT.Terrain.normalDotSun"
  inputs := #["beta_rad", "aspect_rad", "phi_rad", "delta_rad", "omega_rad"]
  outputs := #["cos_incidence"]
  exact := false
  eval := fun xs => #[Terrain.normalDotSun xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    { name := "flat_noon_equinox_equator", cls := "anchor", inputs := #[0.0, 0.0, 0.0, 0.0, 0.0] },
    { name := "flat_noon_lat32", cls := "anchor", inputs := #[0.0, 0.0, 0.5674065398233565, 0.0, 0.0] },
    { name := "south_30deg_noon_lat32_compass", cls := "interior", inputs := #[0.5235987755982988, 3.141592653589793, 0.5674065398233565, 0.0, 0.0] },
    { name := "east_30deg_0900_day355_compass", cls := "regression", inputs := #[0.5235987755982988, 1.5707963267948966, 0.5674065398233565, -0.4085, -0.7853981633974483] },
    { name := "east_30deg_0900_day355_rsun_argument", cls := "regression", inputs := #[0.5235987755982988, 0.0, 0.5674065398233565, -0.4085, -0.7853981633974483] },
    { name := "north_60deg_dawn", cls := "interior", inputs := #[1.0471975511965976, 0.0, 0.5674065398233565, 0.4, -1.9] },
    { name := "vertical_west_evening", cls := "boundary", inputs := #[1.5707963267948966, 4.71238898038469, -0.5674065398233565, -0.2, 1.2] },
    { name := "domain_corner", cls := "boundary", inputs := #[1.5707963267948966, 6.283185307179586, 1.5707963267948966, 0.41, 3.141592653589793] }
  ]

/-- `terrain.northness`. -/
def northnessSpec : Spec where
  id := "terrain.northness"
  leanDecl := "EEMT.Terrain.northness"
  inputs := #["p", "q"]
  outputs := #["n", "n_from_angles"]
  exact := false
  eval := fun xs => #[Terrain.northness xs[0]! xs[1]!, Terrain.northnessAngles (Terrain.aspectCompass xs[0]! xs[1]!) (Terrain.slopeFromGradient xs[0]! xs[1]!)]
  cases := #[
    { name := "flat", cls := "anchor", inputs := #[0.0, 0.0] },
    { name := "north_facing_45", cls := "anchor", inputs := #[0.0, -1.0] },
    { name := "south_facing_30", cls := "regression", inputs := #[0.0, 0.5773502691896257] },
    { name := "east_facing", cls := "anchor", inputs := #[-0.5, 0.0] },
    { name := "northeast", cls := "interior", inputs := #[-0.3, -0.4] },
    { name := "sdr035_witness", cls := "interior", inputs := #[-0.225, 0.2125] },
    { name := "gentle_north", cls := "interior", inputs := #[0.01, -0.02] },
    { name := "grad_bounds_north", cls := "boundary", inputs := #[1000.0, -1000.0] },
    { name := "grad_bounds_south", cls := "boundary", inputs := #[-1000.0, 1000.0] }
  ]

/-- `terrain.curvature_profile_tangential`. -/
def profileCurvatureSpec : Spec where
  id := "terrain.curvature_profile_tangential"
  leanDecl := "EEMT.Terrain.profileCurvature"
  inputs := #["zx", "zy", "zxx", "zxy", "zyy"]
  outputs := #["kappa_p", "kappa_t"]
  exact := false
  eval := fun xs => #[Terrain.profileCurvature xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!, Terrain.tangentialCurvature xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    { name := "vzj_witness_surface", cls := "regression", inputs := #[0.1, -0.05, 0.0, 0.0, -0.01] },
    { name := "plane", cls := "anchor", inputs := #[0.3, -0.4, 0.0, 0.0, 0.0] },
    { name := "convex_flowline", cls := "anchor", inputs := #[0.0, -0.5, 0.0, 0.0, -0.02] },
    { name := "convex_contour", cls := "anchor", inputs := #[0.0, -0.5, -0.02, 0.0, 0.0] },
    { name := "saddle_mixed", cls := "interior", inputs := #[0.2, 0.1, 0.01, -0.005, -0.03] },
    { name := "gradmin_side", cls := "guard", inputs := #[0.001, 0.0, 0.01, 0.0, 0.01] },
    { name := "bounds", cls := "boundary", inputs := #[100.0, -100.0, 10.0, -10.0, 10.0] }
  ]

/-- `terrain.curvature_plan_contour`. -/
def planCurvatureSpec : Spec where
  id := "terrain.curvature_plan_contour"
  leanDecl := "EEMT.Terrain.planCurvature"
  inputs := #["zx", "zy", "zxx", "zxy", "zyy"]
  outputs := #["kappa_c"]
  exact := false
  eval := fun xs => #[Terrain.planCurvature xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    { name := "vzj_witness_surface", cls := "regression", inputs := #[0.1, -0.05, 0.0, 0.0, -0.01] },
    { name := "plane", cls := "anchor", inputs := #[0.3, -0.4, 0.0, 0.0, 0.0] },
    { name := "convex_flowline", cls := "anchor", inputs := #[0.0, -0.5, 0.0, 0.0, -0.02] },
    { name := "convex_contour", cls := "anchor", inputs := #[0.0, -0.5, -0.02, 0.0, 0.0] },
    { name := "saddle_mixed", cls := "interior", inputs := #[0.2, 0.1, 0.01, -0.005, -0.03] },
    { name := "gradmin_side", cls := "guard", inputs := #[0.001, 0.0, 0.01, 0.0, 0.01] },
    { name := "bounds", cls := "boundary", inputs := #[100.0, -100.0, 10.0, -10.0, 10.0] }
  ]

/-- `terrain.grass_second_derivatives`. -/
def grassDxxSpec : Spec where
  id := "terrain.grass_second_derivatives"
  leanDecl := "EEMT.Terrain.grassDxx"
  inputs := #["c1", "c2", "c3", "c4", "c5", "c6", "c7", "c8", "c9", "H_m", "V_m"]
  outputs := #["dxx", "dyy", "dxy"]
  exact := false
  eval := fun xs => #[Terrain.grassDxx xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]! xs[8]! xs[9]!, Terrain.grassDyy xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]! xs[8]! xs[10]!, Terrain.grassDxy xs[0]! xs[2]! xs[6]! xs[8]! xs[9]! xs[10]!]
  cases := #[
    { name := "quadratic_5m", cls := "anchor", inputs := #[46.875, 48.125, 49.875, 49.25, 50.0, 51.25, 50.875, 51.125, 51.875, 40.0, 40.0] },
    { name := "plane_10m", cls := "anchor", inputs := #[99.5, 100.5, 101.5, 99.0, 100.0, 101.0, 98.5, 99.5, 100.5, 80.0, 80.0] },
    { name := "sdr035_witness_10m", cls := "interior", inputs := #[105.0, 103.0, 100.0, 104.0, 101.0, 99.0, 100.0, 98.0, 97.0, 80.0, 80.0] },
    { name := "steep_30m", cls := "interior", inputs := #[8800.0, 8700.0, 8500.0, 8650.0, 8400.0, 8100.0, 8300.0, 8000.0, 7600.0, 240.0, 240.0] },
    { name := "rect_cells", cls := "interior", inputs := #[10.040999999999999, 10.027, 10.028999999999998, 10.008, 10.0, 10.008, 10.028999999999998, 10.027, 10.040999999999999, 16.0, 24.0] },
    { name := "min_cell", cls := "boundary", inputs := #[105.0, 103.0, 100.0, 104.0, 101.0, 99.0, 100.0, 98.0, 97.0, 0.08, 0.08] },
    { name := "max_cell", cls := "boundary", inputs := #[-400.0, -420.0, -430.0, -410.0, -425.0, -440.0, -415.0, -430.0, -450.0, 800000.0, 800000.0] }
  ]

/-- `horizon.height`. -/
def horizonTanSpec : Spec where
  id := "horizon.height"
  leanDecl := "EEMT.Horizon.horizonTan"
  inputs := #["z0_m", "L1_m", "z1_m", "L2_m", "z2_m", "L3_m", "z3_m"]
  outputs := #["tan_H", "H_rad"]
  exact := false
  eval := fun xs => #[Horizon.horizonTan xs[0]! (pairs xs 1), Horizon.horizonAngle xs[0]! (pairs xs 1)]
  cases := #[
    { name := "all_below_pixel", cls := "anchor", inputs := #[1000.0, 10.0, 990.0, 20.0, 980.0, 30.0, 900.0] },
    { name := "wall_north_10m", cls := "interior", inputs := #[1000.0, 10.0, 1010.0, 20.0, 1010.0, 30.0, 1005.0] },
    { name := "ridge_far_5km", cls := "interior", inputs := #[1500.0, 1000.0, 1450.0, 3000.0, 1600.0, 5000.0, 1900.0] },
    { name := "curvature_matters_50km", cls := "regression", inputs := #[0.0, 10000.0, 5.0, 30000.0, 60.0, 50000.0, 200.0] },
    -- tests/fixtures/grass wall probe: plain 1000 m, wall top 1150 m; the nearest wall cell
    -- spans 65 m to 75 m from the probe (Cases/GrassFixture.lean), so tan H lies between these.
    { name := "grass_wall_band_far", cls := "regression", inputs := #[1000.0, 75.0, 1150.0, 85.0, 1150.0, 95.0, 1150.0] },
    { name := "grass_wall_band_near", cls := "regression", inputs := #[1000.0, 65.0, 1150.0, 75.0, 1150.0, 85.0, 1150.0] },
    -- the same wall seen from the centre row (wall cells from 965 m): the nearest obstacle of
    -- every other probe, in any direction r.sun marches at noon
    { name := "grass_wall_from_centre", cls := "regression", inputs := #[1000.0, 965.0, 1150.0, 975.0, 1150.0, 985.0, 1150.0] },
    { name := "sample_at_pixel_level", cls := "guard", inputs := #[100.0, 10.0, 100.0, 20.0, 99.0, 30.0, 98.0] },
    { name := "one_sample_above", cls := "guard", inputs := #[100.0, 10.0, 99.0, 20.0, 100.5, 30.0, 98.0] },
    { name := "steep_cliff", cls := "interior", inputs := #[500.0, 1.0, 600.0, 2.0, 700.0, 3.0, 800.0] },
    { name := "domain_ends", cls := "boundary", inputs := #[-500.0, 0.01, 9000.0, 500000.0, -500.0, 250000.0, 9000.0] },
    -- SDR-037 A: a remote sample at r.horizon's null value UNDEFZ = -9999 never obstructs
    { name := "undef_remote_sdr037", cls := "guard", inputs := #[100.0, 10.0, -9999.0, 20.0, 101.0, 30.0, 98.0] },
    { name := "undef_remote_all", cls := "guard", inputs := #[-500.0, 10.0, -9999.0, 20.0, -9999.0, 30.0, -9999.0] }
  ]

/-- `horizon.curvature_drop`. -/
def curvatureDropExactSpec : Spec where
  id := "horizon.curvature_drop"
  leanDecl := "EEMT.Horizon.curvatureDropExact"
  inputs := #["L_m"]
  outputs := #["kappa_exact_m", "kappa_approx_m"]
  exact := false
  eval := fun xs => #[Horizon.curvatureDropExact xs[0]!, Horizon.curvatureDropApprox xs[0]!]
  cases := #[
    { name := "zero", cls := "anchor", inputs := #[0.0] },
    { name := "10m", cls := "interior", inputs := #[10.0] },
    { name := "1km", cls := "interior", inputs := #[1000.0] },
    { name := "50km", cls := "regression", inputs := #[50000.0] },
    { name := "500km", cls := "interior", inputs := #[500000.0] },
    { name := "pi_R_half", cls := "interior", inputs := #[10007543.0] },
    { name := "upper", cls := "boundary", inputs := #[20000000.0] }
  ]

/-- `horizon.shadow_line_of_sight`. -/
def shadowLOSSpec : Spec where
  id := "horizon.shadow_line_of_sight"
  leanDecl := "EEMT.Horizon.shadowLOS"
  inputs := #["z0_m", "h_rad", "L1_m", "z1_m", "L2_m", "z2_m", "L3_m", "z3_m"]
  outputs := #["shadow"]
  exact := false
  eval := fun xs => #[Horizon.shadowLOS xs[0]! xs[1]! (pairs xs 2)]
  cases := #[
    { name := "wall_blocks_low_sun", cls := "interior", inputs := #[1000.0, 0.3, 10.0, 1010.0, 20.0, 1010.0, 30.0, 1005.0] },
    { name := "wall_below_high_sun", cls := "interior", inputs := #[1000.0, 1.2, 10.0, 1010.0, 20.0, 1010.0, 30.0, 1005.0] },
    { name := "terrain_below_pixel", cls := "anchor", inputs := #[1000.0, 0.05, 10.0, 999.0, 20.0, 990.0, 30.0, 950.0] },
    { name := "just_above_line", cls := "guard", inputs := #[0.0, 0.1, 100.0, 10.04, 200.0, 0.0, 300.0, 0.0] },
    { name := "just_below_line", cls := "guard", inputs := #[0.0, 0.1, 100.0, 10.02, 200.0, 0.0, 300.0, 0.0] },
    { name := "far_ridge_curvature", cls := "regression", inputs := #[0.0, 0.001, 10000.0, 5.0, 30000.0, 100.0, 50000.0, 250.0] },
    { name := "sun_below_horizon", cls := "boundary", inputs := #[100.0, -0.1, 10.0, 99.5, 20.0, 50.0, 30.0, 50.0] },
    -- domain ends: L = 0.01 m with z1 about 1e-4 m above / below the line of sight
    { name := "min_L_above_line", cls := "guard", inputs := #[100.0, 0.1, 0.01, 100.0011, 200.0, 0.0, 300.0, 0.0] },
    { name := "min_L_below_line", cls := "guard", inputs := #[100.0, 0.1, 0.01, 100.0009, 200.0, 0.0, 300.0, 0.0] },
    -- h = ±1.5707963267948966 (binary64 tan h = ±1.633e16), L = 0.01 and 500000 m, z = -500 and 9000 m
    { name := "sun_at_zenith_limit", cls := "boundary", inputs := #[0.0, 1.5707963267948966, 0.01, 9000.0, 1.0, 9000.0, 500000.0, 9000.0] },
    { name := "sun_at_nadir_limit", cls := "boundary", inputs := #[9000.0, -1.5707963267948966, 0.01, -500.0, 1.0, -500.0, 500000.0, -500.0] },
    { name := "z_top_pixel_lit", cls := "boundary", inputs := #[9000.0, 0.01, 0.01, -500.0, 250000.0, -500.0, 500000.0, 9000.0] },
    { name := "z_bottom_pixel_shadowed", cls := "boundary", inputs := #[-500.0, 0.01, 0.01, -500.0, 1000.0, 9000.0, 500000.0, -500.0] }
  ]

/-- `horizon.shadow_test`. -/
def isShadowedSpec : Spec where
  id := "horizon.shadow_test"
  leanDecl := "EEMT.Horizon.isShadowed"
  inputs := #["H_rad", "h_rad"]
  outputs := #["shadow"]
  exact := false
  eval := fun xs => #[Horizon.isShadowed xs[0]! xs[1]!]
  cases := #[
    { name := "equal_sdr021", cls := "regression", inputs := #[0.2, 0.2] },
    { name := "sun_just_below", cls := "guard", inputs := #[0.2, 0.19999999999999998] },
    { name := "sun_just_above", cls := "guard", inputs := #[0.2, 0.20000000000000004] },
    { name := "flat_horizon_sun_up", cls := "anchor", inputs := #[0.0, 0.5] },
    { name := "high_horizon", cls := "interior", inputs := #[1.0, 0.3] },
    { name := "bounds", cls := "boundary", inputs := #[1.5707963267948966, -1.5707963267948966] }
  ]

/-- `horizon.direction_vector`. -/
def dirAngleSpec : Spec where
  id := "horizon.direction_vector"
  leanDecl := "EEMT.Horizon.dirAngle"
  inputs := #["d", "N", "s_m", "dx_m", "dy_m"]
  outputs := #["c_rad", "u_east", "u_north", "dcol", "drow"]
  exact := false
  eval := fun xs => let c := Horizon.dirAngle xs[0]! xs[1]!; #[c, Horizon.compassDirEast c, Horizon.compassDirNorth c, Horizon.rasterStepCol c xs[2]! xs[3]!, Horizon.rasterStepRow c xs[2]! xs[4]!]
  cases := #[
    { name := "north_d0", cls := "anchor", inputs := #[0.0, 36.0, 10.0, 10.0, 10.0] },
    { name := "east_quarter", cls := "anchor", inputs := #[9.0, 36.0, 10.0, 10.0, 10.0] },
    { name := "south_half", cls := "anchor", inputs := #[18.0, 36.0, 10.0, 10.0, 10.0] },
    { name := "west_three_quarter", cls := "anchor", inputs := #[27.0, 36.0, 10.0, 10.0, 10.0] },
    { name := "rect_cells", cls := "interior", inputs := #[5.0, 36.0, 15.0, 10.0, 20.0] },
    { name := "last_index", cls := "boundary", inputs := #[35.0, 36.0, 10.0, 10.0, 10.0] },
    { name := "n_not_div4", cls := "interior", inputs := #[1.0, 30.0, 10.0, 10.0, 10.0] },
    { name := "one_direction", cls := "boundary", inputs := #[0.0, 1.0, 1.0, 0.01, 100000.0] }
  ]

/-- `horizon.lookup_azimuth_frame`. -/
def lookupAzimuthSpec : Spec where
  id := "horizon.lookup_azimuth_frame"
  leanDecl := "EEMT.Horizon.lookupAzimuth"
  inputs := #["A_S_rad"]
  outputs := #["A_N_rad"]
  exact := false
  eval := fun xs => #[Horizon.lookupAzimuth xs[0]!]
  cases := #[
    { name := "noon_south", cls := "regression", inputs := #[0.0] },
    { name := "morning", cls := "interior", inputs := #[0.9386] },
    { name := "evening", cls := "interior", inputs := #[5.3446] },
    { name := "branch_below_pi", cls := "guard", inputs := #[3.1415926535] },
    { name := "branch_pi", cls := "guard", inputs := #[3.141592653589793] },
    { name := "branch_above_pi", cls := "guard", inputs := #[3.1415926537] },
    { name := "upper", cls := "boundary", inputs := #[6.283185307179586] }
  ]

/-- `horizon.interpolate`. -/
def lerpSpec : Spec where
  id := "horizon.interpolate"
  leanDecl := "EEMT.Horizon.lerp"
  inputs := #["H0_rad", "H1_rad", "t"]
  outputs := #["H_rad", "H_grass_rad"]
  exact := false
  eval := fun xs => #[Horizon.lerp xs[0]! xs[1]! xs[2]!, Horizon.lerpGrass xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "t0", cls := "anchor", inputs := #[0.1, 0.3, 0.0] },
    { name := "t1", cls := "anchor", inputs := #[0.1, 0.3, 1.0] },
    { name := "mid", cls := "interior", inputs := #[0.1, 0.3, 0.5] },
    { name := "decreasing", cls := "interior", inputs := #[0.4, 0.05, 0.25] },
    { name := "equal_ends", cls := "anchor", inputs := #[0.2, 0.2, 0.7] },
    { name := "bounds", cls := "boundary", inputs := #[0.0, 1.5707963267948966, 0.999] }
  ]

/-- `horizon.step_distance`. -/
def stepLengthSpec : Spec where
  id := "horizon.step_distance"
  leanDecl := "EEMT.Horizon.stepLength"
  inputs := #["dist", "dx_m", "dy_m", "k"]
  outputs := #["s_m", "L_k_m"]
  exact := false
  eval := fun xs => let s := Horizon.stepLength xs[0]! xs[1]! xs[2]!; #[s, Horizon.rayDistance xs[3]! s]
  cases := #[
    { name := "square_10m", cls := "anchor", inputs := #[1.0, 10.0, 10.0, 3.0] },
    { name := "rect_cells", cls := "interior", inputs := #[1.0, 10.0, 30.0, 7.0] },
    { name := "dist_min", cls := "boundary", inputs := #[0.5, 30.0, 30.0, 1.0] },
    { name := "dist_max", cls := "boundary", inputs := #[1.5, 1.0, 1.0, 1000000.0] },
    { name := "k0", cls := "boundary", inputs := #[1.0, 5.0, 5.0, 0.0] }
  ]

/-- `horizon.max_search_length`. -/
def maxSearchLengthSpec : Spec where
  id := "horizon.max_search_length"
  leanDecl := "EEMT.Horizon.maxSearchLength"
  inputs := #["z0_m", "zmax_m", "maxdist_m"]
  outputs := #["L_max_m"]
  exact := false
  eval := fun xs => #[Horizon.maxSearchLength xs[0]! xs[1]! xs[2]!]
  cases := #[
    { name := "terrain_limited", cls := "interior", inputs := #[1000.0, 1100.0, 50000.0] },
    { name := "maxdist_limited", cls := "interior", inputs := #[0.0, 3000.0, 100000.0] },
    { name := "branch_below", cls := "guard", inputs := #[0.0, 87.27, 10001.0] },
    { name := "branch_above", cls := "guard", inputs := #[0.0, 87.27, 9999.0] },
    { name := "summit", cls := "anchor", inputs := #[3000.0, 3000.0, 20000.0] },
    { name := "bounds", cls := "boundary", inputs := #[-500.0, 9000.0, 10000000.0] }
  ]

/-- `terrain.horn_dzdx` (legacy oracle, rsun/rsun-core/src/terrain.rs:38-40). -/
def leg_rsunDzDxSpec : Spec where
  id := "terrain.horn_dzdx"
  leanDecl := "EEMT.Legacy.Terrain.rsunDzDx"
  inputs := #["z_NW", "z_W", "z_SW", "z_NE", "z_E", "z_SE", "ew_res_m"]
  outputs := #["dz_dx"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.rsunDzDx xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    { name := "plane_p0_1_10m", cls := "anchor", inputs := #[99.5, 99.0, 98.5, 101.5, 101.0, 100.5, 10.0] },
    { name := "sdr035_witness_10m", cls := "regression", inputs := #[105.0, 104.0, 100.0, 100.0, 99.0, 97.0, 10.0] },
    { name := "flat_1000m_30m", cls := "anchor", inputs := #[1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 30.0] },
    { name := "steep_alpine_30m", cls := "interior", inputs := #[8800.0, 8650.0, 8300.0, 8500.0, 8100.0, 7600.0, 30.0] }
  ]

/-- `terrain.horn_dzdy` (legacy oracle, docs/algorithms/topographic-analysis.md:395-396). -/
def leg_docsDzDySpec : Spec where
  id := "terrain.horn_dzdy"
  leanDecl := "EEMT.Legacy.Terrain.docsDzDy"
  inputs := #["z_NW", "z_N", "z_NE", "z_SW", "z_S", "z_SE", "cell_size_m"]
  outputs := #["dz_dy"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.docsDzDy xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    { name := "plane_q0_05_10m", cls := "anchor", inputs := #[99.5, 100.5, 101.5, 98.5, 99.5, 100.5, 10.0] },
    { name := "sdr035_witness_10m", cls := "regression", inputs := #[105.0, 103.0, 100.0, 100.0, 98.0, 97.0, 10.0] },
    { name := "steep_alpine_30m", cls := "interior", inputs := #[8800.0, 8700.0, 8500.0, 8300.0, 8000.0, 7600.0, 30.0] }
  ]

/-- `terrain.horn_dzdy` (legacy oracle, rsun/rsun-core/src/terrain.rs:42-44). -/
def leg_rsunDzDySpec : Spec where
  id := "terrain.horn_dzdy"
  leanDecl := "EEMT.Legacy.Terrain.rsunDzDy"
  inputs := #["z_NW", "z_N", "z_NE", "z_SW", "z_S", "z_SE", "ns_res_m"]
  outputs := #["dz_dy"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.rsunDzDy xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]!]
  cases := #[
    { name := "plane_q0_05_10m", cls := "anchor", inputs := #[99.5, 100.5, 101.5, 98.5, 99.5, 100.5, 10.0] },
    { name := "sdr035_witness_10m", cls := "regression", inputs := #[105.0, 103.0, 100.0, 100.0, 98.0, 97.0, 10.0] },
    { name := "steep_alpine_30m", cls := "interior", inputs := #[8800.0, 8700.0, 8500.0, 8300.0, 8000.0, 7600.0, 30.0] }
  ]

/-- `terrain.slope_from_gradient` (legacy oracle, rsun/rsun-py/src/lib.rs:111; rsun/rsun-wasm/src/lib.rs:67 (slope_aspect(&dem, 1.0, 1.0))). -/
def leg_slopeUnitCellSpec : Spec where
  id := "terrain.slope_from_gradient"
  leanDecl := "EEMT.Legacy.Terrain.slopeUnitCell"
  inputs := #["z_NW", "z_N", "z_NE", "z_W", "z_E", "z_SW", "z_S", "z_SE"]
  outputs := #["beta_rad"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.slopeUnitCell xs[0]! xs[1]! xs[2]! xs[3]! xs[4]! xs[5]! xs[6]! xs[7]!]
  cases := #[
    { name := "sdr034_witness_10m_cells", cls := "regression", inputs := #[105.0, 103.0, 100.0, 104.0, 99.0, 100.0, 98.0, 97.0] },
    { name := "plane_10m_cells", cls := "regression", inputs := #[99.5, 100.5, 101.5, 99.0, 101.0, 98.5, 99.5, 100.5] },
    { name := "flat", cls := "anchor", inputs := #[1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 1000.0, 1000.0] }
  ]

/-- `terrain.aspect_compass` (legacy oracle, rsun/rsun-core/src/terrain.rs:46-57). -/
def leg_aspectRsunDegSpec : Spec where
  id := "terrain.aspect_compass"
  leanDecl := "EEMT.Legacy.Terrain.aspectRsunDeg"
  inputs := #["p", "q"]
  outputs := #["aspect_deg"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.aspectRsunDeg xs[0]! xs[1]!]
  cases := #[
    { name := "north_facing", cls := "anchor", inputs := #[0.0, -0.5] },
    { name := "east_facing", cls := "anchor", inputs := #[-0.5, 0.0] },
    { name := "south_facing", cls := "anchor", inputs := #[0.0, 0.5] },
    { name := "west_facing", cls := "anchor", inputs := #[0.5, 0.0] },
    { name := "northeast", cls := "interior", inputs := #[-0.3, -0.3] },
    { name := "sdr021_east_regression", cls := "regression", inputs := #[-0.5773502691896257, 0.0] },
    { name := "flat", cls := "guard", inputs := #[0.0, 0.0] }
  ]

/-- `terrain.aspect_compass` (legacy oracle, lean4-verification/EEMTVerify/Topographic/HornSlope.lean:79-80 (removed v4.16.0 project, at 5f83196)). -/
def leg_hornAspectLeanSpec : Spec where
  id := "terrain.aspect_compass"
  leanDecl := "EEMT.Legacy.Terrain.hornAspectLean"
  inputs := #["p", "q"]
  outputs := #["aspect_rad"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.hornAspectLean xs[0]! xs[1]!]
  cases := #[
    { name := "northeast", cls := "regression", inputs := #[-0.3, -0.3] },
    { name := "southwest_same_value", cls := "regression", inputs := #[0.3, 0.3] },
    { name := "east_q0", cls := "guard", inputs := #[-0.5, 0.0] },
    { name := "north", cls := "interior", inputs := #[0.0, -0.5] }
  ]

/-- `terrain.aspect_rsun_grass_internal` (legacy oracle, rsun/rsun-core/src/terrain.rs:46-57 then rsun/rsun-core/src/lib.rs:77-86). -/
def leg_kernelAspectRsunSpec : Spec where
  id := "terrain.aspect_rsun_grass_internal"
  leanDecl := "EEMT.Legacy.Terrain.kernelAspectRsun"
  inputs := #["p", "q"]
  outputs := #["a_kernel_rad"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.kernelAspectRsun xs[0]! xs[1]!]
  cases := #[
    { name := "east_facing_sdr021", cls := "regression", inputs := #[-0.5, 0.0] },
    { name := "south_facing", cls := "regression", inputs := #[0.0, 0.5] },
    { name := "west_facing", cls := "regression", inputs := #[0.5, 0.0] },
    { name := "northeast_agree_45", cls := "anchor", inputs := #[-0.5, -0.5] },
    { name := "flat", cls := "guard", inputs := #[0.0, 0.0] }
  ]

/-- `terrain.northness` (legacy oracle, scripts/seaz_eemt_streaming.py:286; scripts/eemt_smoke_test.py:651,694; pinaleno/scripts/eemt_pinaleno_year.py:109). -/
def leg_northnessPythonSpec : Spec where
  id := "terrain.northness"
  leanDecl := "EEMT.Legacy.Terrain.northnessPython"
  inputs := #["beta_rad", "c_rad"]
  outputs := #["N"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.northnessPython xs[0]! xs[1]!]
  cases := #[
    { name := "flat_gdaldem_sentinel_sdr012", cls := "regression", inputs := #[0.0, 0.0] },
    { name := "north_30deg", cls := "regression", inputs := #[0.5235987755982988, 0.0] },
    { name := "north_45deg_agrees", cls := "anchor", inputs := #[0.7853981633974483, 0.0] },
    { name := "south_30deg", cls := "interior", inputs := #[0.5235987755982988, 3.141592653589793] }
  ]

/-- `terrain.northness` (legacy oracle, eemt/eemt/reemt.sh:207 (r.mapcalc degree trig on radian rasters)). -/
def leg_northnessReemtSpec : Spec where
  id := "terrain.northness"
  leanDecl := "EEMT.Legacy.Terrain.northnessReemt"
  inputs := #["beta_rad", "c_rad"]
  outputs := #["N"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.northnessReemt xs[0]! xs[1]!]
  cases := #[
    { name := "south_30deg_sdr012", cls := "regression", inputs := #[0.5235987755982988, 3.141592653589793] },
    { name := "north_2pi", cls := "interior", inputs := #[0.5235987755982988, 6.283185307179586] },
    { name := "north_1deg_east", cls := "interior", inputs := #[0.5235987755982988, 0.0175] },
    { name := "flat_north", cls := "boundary", inputs := #[0.0, 6.283185307179586] }
  ]

/-- `terrain.curvature_profile_tangential` (legacy oracle, notebooks/02_data_sources/01_elevation_data.ipynb cell 12 line 43). -/
def leg_profileCurvatureNotebookSpec : Spec where
  id := "terrain.curvature_profile_tangential"
  leanDecl := "EEMT.Legacy.Terrain.profileCurvatureNotebook"
  inputs := #["zx", "zy", "zxx", "zxy", "zyy"]
  outputs := #["profile"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.profileCurvatureNotebook xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    { name := "vzj_witness_surface", cls := "regression", inputs := #[0.1, -0.05, 0.0, 0.0, -0.01] },
    { name := "convex_flowline", cls := "anchor", inputs := #[0.0, -0.5, 0.0, 0.0, -0.02] },
    { name := "saddle_mixed", cls := "interior", inputs := #[0.2, 0.1, 0.01, -0.005, -0.03] },
    { name := "flat_guarded", cls := "guard", inputs := #[0.0, 0.0, 0.01, 0.0, 0.01] }
  ]

/-- `terrain.curvature_plan_contour` (legacy oracle, notebooks/02_data_sources/01_elevation_data.ipynb cell 12 line 40). -/
def leg_planCurvatureNotebookSpec : Spec where
  id := "terrain.curvature_plan_contour"
  leanDecl := "EEMT.Legacy.Terrain.planCurvatureNotebook"
  inputs := #["zx", "zy", "zxx", "zxy", "zyy"]
  outputs := #["plan"]
  exact := false
  eval := fun xs => #[Legacy.Terrain.planCurvatureNotebook xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!]
  cases := #[
    { name := "convex_contour", cls := "anchor", inputs := #[0.0, -0.5, -0.02, 0.0, 0.0] },
    { name := "saddle_mixed", cls := "interior", inputs := #[0.2, 0.1, 0.01, -0.005, -0.03] },
    { name := "flat_guarded", cls := "guard", inputs := #[0.0, 0.0, 0.01, 0.0, 0.01] }
  ]

/-- `horizon.height` (legacy oracle, rsun/rsun-core/src/horizon.rs:116-149). -/
def leg_heightRsunSpec : Spec where
  id := "horizon.height"
  leanDecl := "EEMT.Legacy.Horizon.heightRsun"
  inputs := #["z0_m", "L1_m", "z1_m", "L2_m", "z2_m", "L3_m", "z3_m"]
  outputs := #["H_rad"]
  exact := false
  eval := fun xs => #[Legacy.Horizon.heightRsun xs[0]! (pairs xs 1)]
  cases := #[
    { name := "all_below_pixel", cls := "anchor", inputs := #[1000.0, 10.0, 990.0, 20.0, 980.0, 30.0, 900.0] },
    { name := "wall_north_10m", cls := "interior", inputs := #[1000.0, 10.0, 1010.0, 20.0, 1010.0, 30.0, 1005.0] },
    { name := "ridge_far_5km", cls := "interior", inputs := #[1500.0, 1000.0, 1450.0, 3000.0, 1600.0, 5000.0, 1900.0] },
    { name := "curvature_matters_50km", cls := "regression", inputs := #[0.0, 10000.0, 5.0, 30000.0, 60.0, 50000.0, 200.0] }
  ]

/-- `horizon.height` (legacy oracle, docs/algorithms/solar-radiation.md:107). -/
def leg_horizonAngleDocsSpec : Spec where
  id := "horizon.height"
  leanDecl := "EEMT.Legacy.Horizon.horizonAngleDocs"
  inputs := #["z0_m", "L1_m", "z1_m", "L2_m", "z2_m", "L3_m", "z3_m"]
  outputs := #["H_rad"]
  exact := false
  eval := fun xs => #[Legacy.Horizon.horizonAngleDocs xs[0]! (pairs xs 1)]
  cases := #[
    { name := "all_below_pixel", cls := "anchor", inputs := #[1000.0, 10.0, 990.0, 20.0, 980.0, 30.0, 900.0] },
    { name := "wall_north_10m", cls := "interior", inputs := #[1000.0, 10.0, 1010.0, 20.0, 1010.0, 30.0, 1005.0] },
    { name := "one_sample_above", cls := "guard", inputs := #[100.0, 10.0, 99.0, 20.0, 100.5, 30.0, 98.0] }
  ]

/-- `horizon.shadow_test` (legacy oracle, rsun/rsun-core/src/lib.rs:112-117). -/
def leg_isShadowedRsunSpec : Spec where
  id := "horizon.shadow_test"
  leanDecl := "EEMT.Legacy.Horizon.isShadowedRsun"
  inputs := #["H_rad", "h_rad"]
  outputs := #["shadow"]
  exact := false
  eval := fun xs => #[Legacy.Horizon.isShadowedRsun xs[0]! xs[1]!]
  cases := #[
    { name := "equal_sdr021", cls := "regression", inputs := #[0.2, 0.2] },
    { name := "sun_just_above", cls := "guard", inputs := #[0.2, 0.20000000000000004] },
    { name := "flat_horizon_sun_up", cls := "anchor", inputs := #[0.0, 0.5] }
  ]

/-- `horizon.lookup_azimuth_frame` (legacy oracle, rsun/rsun-core/src/lib.rs:108-114). -/
def leg_lookupAzimuthRsunSpec : Spec where
  id := "horizon.lookup_azimuth_frame"
  leanDecl := "EEMT.Legacy.Horizon.lookupAzimuthRsun"
  inputs := #["A_S_rad"]
  outputs := #["lookup_rad"]
  exact := false
  eval := fun xs => #[Legacy.Horizon.lookupAzimuthRsun xs[0]!]
  cases := #[
    { name := "noon_south_sdr021", cls := "regression", inputs := #[0.0] },
    { name := "morning", cls := "interior", inputs := #[0.9386] }
  ]

/-- `horizon.direction_vector` (legacy oracle, rsun/rsun-gpu/src/shaders/horizon.wgsl:43-50). -/
def leg_wgslDirEastSpec : Spec where
  id := "horizon.direction_vector"
  leanDecl := "EEMT.Legacy.Horizon.wgslDirEast"
  inputs := #["a_rad"]
  outputs := #["u_east", "u_north"]
  exact := false
  eval := fun xs => #[Legacy.Horizon.wgslDirEast xs[0]!, Legacy.Horizon.wgslDirNorth xs[0]!]
  cases := #[
    { name := "a0_east_sdr021", cls := "regression", inputs := #[0.0] },
    { name := "a_quarter_south", cls := "regression", inputs := #[1.5707963267948966] },
    { name := "a_half_west", cls := "interior", inputs := #[3.141592653589793] },
    { name := "a_three_quarter_north", cls := "interior", inputs := #[4.71238898038469] }
  ]

def terrainHorizonFamily : Family :=
  { name := "terrain-horizon", specs := #[hornDzDxSpec, hornDzDySpec, centralDiffSpec, slopeFromGradientSpec, aspectCompassSpec, aspectCcwEastSpec, aspectRsunInternalSpec, normalDotSunSpec, northnessSpec, profileCurvatureSpec, planCurvatureSpec, grassDxxSpec, horizonTanSpec, curvatureDropExactSpec, shadowLOSSpec, isShadowedSpec, dirAngleSpec, lookupAzimuthSpec, lerpSpec, stepLengthSpec, maxSearchLengthSpec] }

def terrainHorizonLegacyFamily : Family :=
  { name := "terrain-horizon_legacy", specs := #[leg_rsunDzDxSpec, leg_docsDzDySpec, leg_rsunDzDySpec, leg_slopeUnitCellSpec, leg_aspectRsunDegSpec, leg_hornAspectLeanSpec, leg_kernelAspectRsunSpec, leg_northnessPythonSpec, leg_northnessReemtSpec, leg_profileCurvatureNotebookSpec, leg_planCurvatureNotebookSpec, leg_heightRsunSpec, leg_horizonAngleDocsSpec, leg_isShadowedRsunSpec, leg_lookupAzimuthRsunSpec, leg_wgslDirEastSpec] }

end EEMT.RefVec
