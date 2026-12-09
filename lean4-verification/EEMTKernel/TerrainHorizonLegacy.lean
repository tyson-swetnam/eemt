-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.TerrainHorizon
/-!
# Legacy forms of the terrain and horizon relations (test oracles only)

Each definition transcribes one legacy code or documentation location (repository master
`1bc6e9d`, the locations listed in the registry row's `legacy` field). They exist so that
`EEMTVerify.TerrainHorizon.*` can state divergence theorems against the canonical kernels and so
that `lake exe refvec` can write characterisation vectors (`terrain-horizon_legacy.json`). The
owner does not want a legacy mode (INTERFACES.md, owner answers 2026-11-15): these are removed
with the legacy code.
-/
namespace EEMT.Legacy
variable {α : Type} [Elem α]

namespace Terrain
open EEMT.Terrain

/-- rsun-core terrain.rs:38-40 `dz_dx`, in the source's order of terms:
`((z(1,1) + 2 z(0,1) + z(-1,1)) - (z(1,-1) + 2 z(0,-1) + z(-1,-1))) / (8 ew_res)` with
`z(dr, dc)`, `dr = +1` one row south, `dc = +1` one column east. -/
def rsunDzDx (zNW zW zSW zNE zE zSE ewRes : α) : α :=
  ((zSE + 2.0 * zE + zNE) - (zSW + 2.0 * zW + zNW)) / (8.0 * ewRes)

/-- rsun-core terrain.rs:42-44 `dz_dy`: `((z(-1,-1) + 2 z(-1,0) + z(-1,1)) - (z(1,-1) + 2 z(1,0) +
z(1,1))) / (8 ns_res)` (north row minus south row). -/
def rsunDzDy (zNW zN zNE zSW zS zSE nsRes : α) : α :=
  ((zNW + 2.0 * zN + zNE) - (zSW + 2.0 * zS + zSE)) / (8.0 * nsRes)

/-- docs/algorithms/topographic-analysis.md:395-396 (method 'horn'): `dz_dy = ((z_SW + 2 z_S + z_SE)
- (z_NW + 2 z_N + z_NE)) / (8 cell_size)`, south row minus north row (`= -q`). -/
def docsDzDy (zNW zN zNE zSW zS zSE cellSize : α) : α :=
  ((zSW + 2.0 * zS + zSE) - (zNW + 2.0 * zN + zNE)) / (8.0 * cellSize)

/-- rsun-core terrain.rs:46-57 aspect in degrees from rsun's `dz_dx = p`, `dz_dy = q`:
`0` when `|slope| < 1e-10`, otherwise `atan2(p, -q)` in degrees, `< 0 ↦ + 360` (SDR-021: the
east/west mirror of the compass aspect). -/
def aspectRsunDeg (p q : α) : α :=
  if Elem.abs (slopeFromGradient p q) < 1.0e-10 then 0.0
  else
    let a := radToDeg (Elem.atan2 p (-q))
    if a < 0.0 then a + 360.0 else a

/-- The aspect rsun's kernels receive (radians): terrain.rs:46-57, then the GRASS frame swap of
lib.rs:77-86 applied to a value that is already clockwise from north (SDR-021). -/
def kernelAspectRsun (p q : α) : α := aspectRsunInternal (aspectRsunDeg p q)

/-- The removed v4.16.0 Lean project, `EEMTVerify/Topographic/HornSlope.lean:79-80` (at
`5f83196`): `hornAspect = arctan(dzdx / (-dzdy))`. -/
def hornAspectLean (p q : α) : α := Elem.atan (p / -q)

/-- rsun-py lib.rs:111 and rsun-wasm lib.rs:67 call `slope_aspect(&dem, 1.0, 1.0)`: Horn slope
with both cell sizes set to 1 (SDR-034). Window: NW N NE / W · E / SW S SE. -/
def slopeUnitCell (zNW zN zNE zW zE zSW zS zSE : α) : α :=
  slopeFromGradient (hornDzDx zNW zW zSW zNE zE zSE 1.0) (hornDzDy zNW zN zNE zSW zS zSE 1.0)

/-- scripts/seaz_eemt_streaming.py:286, scripts/eemt_smoke_test.py:651,694,
pinaleno/scripts/eemt_pinaleno_year.py:109: `N = cos(slope_rad) * cos(aspect_rad)` (SDR-012 B). -/
def northnessPython (β c : α) : α := Elem.cos β * Elem.cos c

/-- eemt/eemt/reemt.sh:207: `r.mapcalc "N = cos(slope_rad)*sin(aspect_rad)"` on radian rasters,
with r.mapcalc's degree trig (SDR-012 C). -/
def northnessReemt (βRad cRad : α) : α := cosDeg βRad * sinDeg cRad

/-- notebooks/02_data_sources/01_elevation_data.ipynb cell 12 line 43, written in true derivatives
(the notebook's row-south `dy`, `dxy` are `-z_y`, `-z_xy`; the numerator is even in both):
`(z_xx z_x² + 2 z_xy z_x z_y + z_yy z_y²) / (g² + 1e-10)^{3/2}`. -/
def profileCurvatureNotebook (zx zy zxx zxy zyy : α) : α :=
  profileNumer zx zy zxx zxy zyy /
    ((gradSq zx zy + 1.0e-10) * Elem.sqrt (gradSq zx zy + 1.0e-10))

/-- The same notebook form without its `1e-10` guard: `N_p / g³`. -/
def profileCurvatureNotebookUnguarded (zx zy zxx zxy zyy : α) : α :=
  profileNumer zx zy zxx zxy zyy / (gradSq zx zy * Elem.sqrt (gradSq zx zy))

/-- notebooks/02_data_sources/01_elevation_data.ipynb cell 12 line 40 ('plan curvature'), in true
derivatives: `(z_xx z_y² - 2 z_xy z_x z_y + z_yy z_x²) / (g² + 1e-10)^{3/2}` (no leading minus). -/
def planCurvatureNotebook (zx zy zxx zxy zyy : α) : α :=
  contourNumer zx zy zxx zxy zyy /
    ((gradSq zx zy + 1.0e-10) * Elem.sqrt (gradSq zx zy + 1.0e-10))

/-- The same notebook plan form without its guard: `N_c / g³`. -/
def planCurvatureNotebookUnguarded (zx zy zxx zxy zyy : α) : α :=
  contourNumer zx zy zxx zxy zyy / (gradSq zx zy * Elem.sqrt (gradSq zx zy))

end Terrain

namespace Horizon
open EEMT.Horizon

/-- rsun-core horizon.rs:116-149 (CUDA horizon.cu:40-66 and WGSL horizon.wgsl:52-84 likewise):
the running maximum of `atan2(z_remote - z_local, distance)` starting at 0, with no curvature
drop (SDR-037 B, the status quo). -/
def heightRsun (z0 : α) (samples : List (α × α)) : α :=
  samples.foldl (fun m s => maxStep m (Elem.atan2 (s.2 - z0) s.1)) 0.0

/-- docs/algorithms/solar-radiation.md:107: `H = max_d arctan((z(d) - z₀)/d)`, with no floor at 0
and no curvature term (the maximum over a non-empty list; `0` for an empty one). -/
def horizonAngleDocs (z0 : α) : List (α × α) → α
  | [] => 0.0
  | s :: rest =>
    rest.foldl (fun m x => maxStep m (Elem.atan ((x.2 - z0) / x.1))) (Elem.atan ((s.2 - z0) / s.1))

/-- rsun-core lib.rs:112-117 (CUDA radiation.cu:293-298): `shadowed = solar_alt <= horizon_alt`
(non-strict; SDR-021 A uses `H > h`). -/
def isShadowedRsun (H h : α) : α := if h ≤ H then 1.0 else 0.0

/-- rsun-core lib.rs:108-114: the horizon grid (0 = north, clockwise) is read at the solar
azimuth `A_S` as returned by solar.rs:73-88 (0 = south), with no conversion. -/
def lookupAzimuthRsun (aS : α) : α := aS

/-- rsun-gpu horizon.wgsl:43-50: `dx = cos(az)` along +column (east), `dy = sin(az)` along +row
(south), so the east component of the march direction is `cos a` ... -/
def wgslDirEast (a : α) : α := Elem.cos a

/-- ... and the north component is `-sin a` (0 = east, clockwise). -/
def wgslDirNorth (a : α) : α := -Elem.sin a

end Horizon
end EEMT.Legacy
