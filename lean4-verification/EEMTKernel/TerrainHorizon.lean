-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Terrain and horizon kernels (families `terrain` and `horizon`)

Registry rows: `equations/registry.toml`, families `terrain` and `horizon` (tiers 1 and 2).
Canonical forms follow the approved decisions SDR-012 A (northness), SDR-021 A (compass frame
named throughout), SDR-034 A (cell sizes are arguments), SDR-035 A (Horn everywhere), SDR-036 A
(curvature sign conventions) and SDR-037 A (r.horizon semantics, curvature drop `L²/(2R)`).

Frames used below (SDR-021 A):

* **gradient** `p = ∂z/∂x` (x east), `q = ∂z/∂y` (y north), as Horn 1981 p. 16;
* **compass** aspect `c`: azimuth of the downslope direction, clockwise from north, radians in
  `[0, 2π)` (0 north, π/2 east, π south, 3π/2 west);
* **GRASS CCW-from-east** aspect `θ` (r.slope.aspect default, the frame r.sun reads): degrees in
  `(0, 360]` (90 north, 180 west, 270 south, 360 east), `0` = flat;
* vectors are `(east, north, up)`.

All names live in `EEMT.Terrain` and `EEMT.Horizon` (other families define e.g. `EEMT.sinDeg`).
`Elem` has no floor, min, max or modulo, so wraps are written with `if`, and the horizon index
(`⌊u⌋ mod N`) is specified over ℝ only (`EEMTVerify.TerrainHorizon.Interpolate`).
-/
namespace EEMT
namespace Terrain
variable {α : Type} [Elem α]

/-! ## Angle units and the r.mapcalc degree-trig model -/

/-- Degrees → radians, `x · (π/180)` (r.sun `deg2rad`, Rust `f64::to_radians`). -/
def degToRad (x : α) : α := x * (Elem.pi / 180.0)

/-- Radians → degrees, `x · (180/π)` (Rust `f64::to_degrees`). -/
def radToDeg (x : α) : α := x * (180.0 / Elem.pi)

/-- r.mapcalc `sin(x)`: the argument is in degrees (S1: executed). -/
def sinDeg (x : α) : α := Elem.sin (degToRad x)

/-- r.mapcalc `cos(x)`: the argument is in degrees (S1: executed). -/
def cosDeg (x : α) : α := Elem.cos (degToRad x)

/-! ## Gradient (Horn 1981) -/

/-- `terrain.horn_dzdx` (SDR-034 A, SDR-035 A): Horn's west-to-east gradient
`p = ((z_NE + 2 z_E + z_SE) - (z_NW + 2 z_W + z_SW)) / (8 Δx)` (Horn 1981 p. 18, primary-read). -/
def hornDzDx (zNW zW zSW zNE zE zSE dx : α) : α :=
  ((zNE + 2.0 * zE + zSE) - (zNW + 2.0 * zW + zSW)) / (8.0 * dx)

/-- `terrain.horn_dzdy`: Horn's south-to-north gradient
`q = ((z_NW + 2 z_N + z_NE) - (z_SW + 2 z_S + z_SE)) / (8 Δy)`. -/
def hornDzDy (zNW zN zNE zSW zS zSE dy : α) : α :=
  ((zNW + 2.0 * zN + zNE) - (zSW + 2.0 * zS + zSE)) / (8.0 * dy)

/-- `terrain.central_difference_gradient`: `(z_hi - z_lo) / (2 d)`; `p_c = centralDiff z_E z_W Δx`,
`q_c = centralDiff z_N z_S Δy` (Horn 1981 p. 18 `p_c`). -/
def centralDiff (zHi zLo d : α) : α := (zHi - zLo) / (2.0 * d)

/-- `terrain.slope_from_gradient`: `β = atan √(p² + q²)` (radians). -/
def slopeFromGradient (p q : α) : α := Elem.atan (Elem.sqrt (p * p + q * q))

/-- Percent slope `100 √(p² + q²)` (GRASS `format=percent`, gdaldem `-p`). -/
def slopePercent (p q : α) : α := 100.0 * Elem.sqrt (p * p + q * q)

/-! ## Aspect -/

/-- Wrap an angle returned by `atan2` (in `(-π, π]`) to `[0, 2π)`: add `2π` when negative. The
inner test maps a Float result that rounds to exactly `2π` (e.g. `-1e-17 + 2π`) to `0`; over ℝ
it never fires. -/
def wrapTwoPi (a : α) : α :=
  if a < 0.0 then (if a + 2.0 * Elem.pi < 2.0 * Elem.pi then a + 2.0 * Elem.pi else 0.0) else a

/-- `terrain.aspect_compass` (SDR-021 A): compass azimuth of the downslope direction
`c = atan2(-p, -q) mod 2π`, radians in `[0, 2π)`. Meaningless on flat cells (callers gate on
slope > 0); at `p = q = 0` the ℝ value is `0` and the Float value is `π` (`atan2(-0, -0) = -π`). -/
def aspectCompass (p q : α) : α := wrapTwoPi (Elem.atan2 (-p) (-q))

/-- `terrain.aspect_ccw_east`: GRASS r.slope.aspect default aspect in degrees, counter-clockwise
from east, `θ = atan2(-q, -p)` in degrees, `θ ≤ 0 ↦ θ + 360`; `0` on flat cells
(`p² + q² = 0`, GRASS `slp_in_perc == 0`). GRASS 8.5.0 r.slope.aspect main.c:875-890. -/
def aspectCcwEast (p q : α) : α :=
  if p * p + q * q ≤ 0.0 then 0.0
  else
    let a := radToDeg (Elem.atan2 (-q) (-p))
    if a ≤ 0.0 then a + 360.0 else a

/-- The GRASS piecewise frame swap `g` (terrain.aspect_frame_conversion, tier 3; r.sun
main.c:1156-1172, r.slope.aspect manual): `0 ↦ 0`, `θ < 90 ↦ 90 - θ`, else `450 - θ` (degrees).
It maps CCW-from-east to clockwise-from-north and back. -/
def aspectSwapFrameGrass (θ : α) : α :=
  if θ ≤ 0.0 then 0.0 else if θ < 90.0 then 90.0 - θ else 450.0 - θ

/-- `terrain.aspect_rsun_grass_internal`: r.sun's internal aspect from its CCW-from-east input
`θ ∈ [0, 360]`: `g θ`, then `0 ↦ UNDEF = 0`, otherwise degrees → radians (r.sun
main.c:1156-1172, :1857-1862). -/
def aspectRsunInternal (θ : α) : α :=
  let a := aspectSwapFrameGrass θ
  if a ≤ 0.0 then 0.0 else degToRad a

/-! ## Surface normal, sun vector, northness (SDR-012 A) -/

/-- East component of the unit normal `n(β, c) = (sin β sin c, sin β cos c, cos β)`. -/
def normalEast (β c : α) : α := Elem.sin β * Elem.sin c

/-- North component of `n(β, c)`. -/
def normalNorth (β c : α) : α := Elem.sin β * Elem.cos c

/-- Up component of `n(β, c)`. -/
def normalUp (β : α) : α := Elem.cos β

/-- East component of the unit sun vector for latitude `φ`, declination `δ`, hour angle `ω`
(radians, astronomical signs): `-cos δ sin ω`. -/
def sunEast (δ ω : α) : α := -(Elem.cos δ * Elem.sin ω)

/-- North component of the sun vector: `sin δ cos φ - cos δ sin φ cos ω`. -/
def sunNorth (φ δ ω : α) : α := Elem.sin δ * Elem.cos φ - Elem.cos δ * Elem.sin φ * Elem.cos ω

/-- Up component of the sun vector (`sin h`): `sin φ sin δ + cos φ cos δ cos ω`. -/
def sunUp (φ δ ω : α) : α := Elem.sin φ * Elem.sin δ + Elem.cos φ * Elem.cos δ * Elem.cos ω

/-- `terrain.aspect_kernel_frame`: `n(β, a) · s(φ, δ, ω)` for a surface of slope `β` whose aspect
argument is `a` (radians). With compass aspect `a = c` and astronomical signs this is the cosine of
incidence of SDR-021 A. -/
def normalDotSun (β a φ δ ω : α) : α :=
  normalEast β a * sunEast δ ω + normalNorth β a * sunNorth φ δ ω + normalUp β * sunUp φ δ ω

/-- `terrain.northness` (SDR-012 A), gradient form: `n = -q / √(1 + p² + q²)`, the north
component of the unit surface normal. No aspect, frame or flat sentinel is needed; `n = 0` on
flat cells. -/
def northness (p q : α) : α := -q / Elem.sqrt (1.0 + p * p + q * q)

/-- `terrain.northness`, documented form (VZJ 2015 p. 8): `cos(c) · sin(β)`. -/
def northnessAngles (c β : α) : α := Elem.cos c * Elem.sin β

/-! ## Curvature (tier 2) -/

/-- `g² = z_x² + z_y²`. -/
def gradSq (zx zy : α) : α := zx * zx + zy * zy

/-- Numerator of the profile curvature, `z_xx z_x² + 2 z_xy z_x z_y + z_yy z_y²`. -/
def profileNumer (zx zy zxx zxy zyy : α) : α :=
  zxx * zx * zx + 2.0 * zxy * zx * zy + zyy * zy * zy

/-- Numerator of the tangential and contour curvatures, `z_xx z_y² - 2 z_xy z_x z_y + z_yy z_x²`. -/
def contourNumer (zx zy zxx zxy zyy : α) : α :=
  zxx * zy * zy - 2.0 * zxy * zx * zy + zyy * zx * zx

/-- `terrain.curvature_profile_tangential`, profile part (convex positive; true derivatives,
x east, y north): `κ_p = -N_p / (g² (1 + g²)^{3/2})`. GRASS sets it to 0 for `g ≤ 0.001`; that
guard is the caller's (not part of the formula). -/
def profileCurvature (zx zy zxx zxy zyy : α) : α :=
  -profileNumer zx zy zxx zxy zyy /
    (gradSq zx zy * ((1.0 + gradSq zx zy) * Elem.sqrt (1.0 + gradSq zx zy)))

/-- `terrain.curvature_profile_tangential`, tangential part: `κ_t = -N_c / (g² (1 + g²)^{1/2})`. -/
def tangentialCurvature (zx zy zxx zxy zyy : α) : α :=
  -contourNumer zx zy zxx zxy zyy / (gradSq zx zy * Elem.sqrt (1.0 + gradSq zx zy))

/-- `terrain.curvature_plan_contour`: `κ_c = -N_c / g³` (`g³ = g² · √(g²)`). -/
def planCurvature (zx zy zxx zxy zyy : α) : α :=
  -contourNumer zx zy zxx zxy zyy / (gradSq zx zy * Elem.sqrt (gradSq zx zy))

/-- GRASS r.slope.aspect `s4 = c1 + c3 + c7 + c9 - 8 c5` (main.c:938-945). Window: c1 NW, c2 N,
c3 NE, c4 W, c5 centre, c6 E, c7 SW, c8 S, c9 SE. -/
def grassS4 (c1 c3 c5 c7 c9 : α) : α := c1 + c3 + c7 + c9 - 8.0 * c5

/-- GRASS `s5 = 4 c4 + 4 c6 - 2 c8 - 2 c2`. -/
def grassS5 (c2 c4 c6 c8 : α) : α := 4.0 * c4 + 4.0 * c6 - 2.0 * c8 - 2.0 * c2

/-- GRASS `s6 = 4 c8 + 4 c2 - 2 c4 - 2 c6`. -/
def grassS6 (c2 c4 c6 c8 : α) : α := 4.0 * c8 + 4.0 * c2 - 2.0 * c4 - 2.0 * c6

/-- GRASS `s3 = c7 - c9 + c3 - c1`. -/
def grassS3 (c1 c3 c7 c9 : α) : α := c7 - c9 + c3 - c1

/-- `terrain.grass_second_derivatives`: `dxx = -(s4 + s5) / ((3/32) H²)` with `H = 8 Δx`
(`= -z_xx` on quadratics). -/
def grassDxx (c1 c2 c3 c4 c5 c6 c7 c8 c9 H : α) : α :=
  -(grassS4 c1 c3 c5 c7 c9 + grassS5 c2 c4 c6 c8) / (0.09375 * (H * H))

/-- `dyy = -(s4 + s6) / ((3/32) V²)` with `V = 8 Δy` (`= -z_yy` on quadratics). -/
def grassDyy (c1 c2 c3 c4 c5 c6 c7 c8 c9 V : α) : α :=
  -(grassS4 c1 c3 c5 c7 c9 + grassS6 c2 c4 c6 c8) / (0.09375 * (V * V))

/-- `dxy = -s3 / ((1/16) H V)` (`= -z_xy` on quadratics). -/
def grassDxy (c1 c3 c7 c9 H V : α) : α :=
  -grassS3 c1 c3 c7 c9 / (0.0625 * (H * V))

end Terrain

namespace Horizon
variable {α : Type} [Elem α]

/-! ## Horizon height, Earth curvature, line of sight (SDR-037 A) -/

/-- `horizon.curvature_drop`, approximate form used by r.horizon: `L² / (2R)`, `R = 6371000 m`. -/
def curvatureDropApprox (L : α) : α := L * L / (2.0 * 6371000.0)

/-- `horizon.curvature_drop`, exact form used by r.sun: `R (1 - cos(L/R))`. -/
def curvatureDropExact (L : α) : α := 6371000.0 * (1.0 - Elem.cos (L / 6371000.0))

/-- Tangent of the elevation angle of one sample at distance `L`: `(z - z₀ - κ(L)) / L`. -/
def sampleTan (κ : α → α) (z0 L z : α) : α := (z - z0 - κ L) / L

/-- Running maximum step: `if t < r then r else t`. -/
def maxStep (t r : α) : α := if t < r then r else t

/-- `tan H = max(0, max_k (z_k - z₀ - κ(L_k))/L_k)` over samples `(L_k, z_k)`, as a left fold
starting at 0 (r.horizon `horizon_height`, main.c:1063-1119). -/
def horizonTanWith (κ : α → α) (z0 : α) (samples : List (α × α)) : α :=
  samples.foldl (fun t s => maxStep t (sampleTan κ z0 s.1 s.2)) 0.0

/-- `horizon.height` (SDR-037 A): `tan H` with the curvature drop `L²/(2R)`. -/
def horizonTan (z0 : α) (samples : List (α × α)) : α :=
  horizonTanWith curvatureDropApprox z0 samples

/-- `horizon.height`: `H = atan(tan H)` (radians). -/
def horizonAngle (z0 : α) (samples : List (α × α)) : α := Elem.atan (horizonTan z0 samples)

/-- One step of the line-of-sight test with curvature drop `κ`: `1` once a sample satisfies
`z₀ + κ(L) + L tan h < z`, otherwise the previous value. -/
def losStep (κ : α → α) (z0 tanh : α) (s : α) (x : α × α) : α :=
  if z0 + κ x.1 + x.1 * tanh < x.2 then 1.0 else s

/-- The line-of-sight shadow test for a curvature drop `κ`; `1` = shadow, `0` = lit. -/
def shadowLOSWith (κ : α → α) (z0 h : α) (samples : List (α × α)) : α :=
  samples.foldl (losStep κ z0 (Elem.tan h)) 0.0

/-- `horizon.shadow_line_of_sight`: r.sun's on-the-fly cast-shadow test at solar altitude `h`
(rsunlib.c:269-311), with the exact curvature drop; `1` = shadow, `0` = lit. -/
def shadowLOS (z0 h : α) (samples : List (α × α)) : α :=
  shadowLOSWith curvatureDropExact z0 h samples

/-- `horizon.shadow_test`: shadow iff the interpolated horizon is above the sun, `H > h`
(rsunlib.c:361); `1` = shadow, `0` = lit. -/
def isShadowed (H h : α) : α := if h < H then 1.0 else 0.0

/-- `horizon.max_search_length`: `min((z_max - z₀)/tan 0.5°, maxdistance)`, `tan 0.5° = 0.008727`
(r.horizon main.c:61, :1219-1224). -/
def maxSearchLength (z0 zmax maxdist : α) : α :=
  if (zmax - z0) / 0.008727 < maxdist then (zmax - z0) / 0.008727 else maxdist

/-! ## Directions, lookup, interpolation, step -/

/-- `horizon.direction_vector`: compass angle of direction index `d` of `N`, `2π d / N`. -/
def dirAngle (d N : α) : α := 2.0 * Elem.pi * d / N

/-- East component of the ground direction at compass angle `c`: `sin c`. -/
def compassDirEast (c : α) : α := Elem.sin c

/-- North component of the ground direction at compass angle `c`: `cos c`. -/
def compassDirNorth (c : α) : α := Elem.cos c

/-- Raster column step for compass angle `c`, step length `s`, cell width `Δx`: `s sin c / Δx`. -/
def rasterStepCol (c s dx : α) : α := s * Elem.sin c / dx

/-- Raster row step (rows increase southward): `-(s cos c) / Δy`. -/
def rasterStepRow (c s dy : α) : α := -(s * Elem.cos c) / dy

/-- `horizon.lookup_azimuth_frame` (SDR-021 A): the compass azimuth at which a 0 = north,
clockwise horizon grid is read, from the azimuth `A_S` of the astronomical-sign formula
(0 = south, increasing towards east): `(π - A_S) mod 2π`. A thin wrapper; the conversion itself
is owned by the solar family (`solar.azimuth_compass_bridge`). -/
def lookupAzimuth (aS : α) : α := Terrain.wrapTwoPi (Elem.pi - aS)

/-- `horizon.interpolate`: linear interpolation `a₀ + t (a₁ - a₀)` (rsun horizon.rs:53). -/
def lerp (a0 a1 t : α) : α := a0 + t * (a1 - a0)

/-- GRASS form of the same interpolation, `(1 - t) a₀ + t a₁` (rsunlib.c:357-360). -/
def lerpGrass (a0 a1 t : α) : α := (1.0 - t) * a0 + t * a1

/-- `horizon.step_distance`: march step `s = dist · ½(Δx + Δy)` (rsun, r.sun, r.horizon). -/
def stepLength (dist dx dy : α) : α := dist * (0.5 * (dx + dy))

/-- `horizon.step_distance`: rsun sample distance `L_k = k s`. -/
def rayDistance (k s : α) : α := k * s

end Horizon
end EEMT
