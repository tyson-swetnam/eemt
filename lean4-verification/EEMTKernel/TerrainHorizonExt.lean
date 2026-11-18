-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.TerrainHorizon
/-!
# External-tool forms of the terrain and horizon kernels (cross-implementation statements)

Transcriptions of how GRASS r.slope.aspect (tag 8.5.0, commit 8d6ceba2) and gdaldem (GDAL tag
v3.12.3) write the same relations, from the source locators recorded in the registry rows
`terrain.horn_dzdx`, `terrain.horn_dzdy`, `terrain.slope_from_gradient`, `terrain.aspect_ccw_east`
and `terrain.curvature_profile_tangential` (each primary-read there). They are not canonical
kernels and have no reference vectors; `EEMTVerify.TerrainHorizon.*` proves how they relate to the
canonical kernels. Window cells as in r.slope.aspect main.c:438-454: c1 NW, c2 N, c3 NE, c4 W,
c5 centre, c6 E, c7 SW, c8 S, c9 SE. The horizon section transcribes r.horizon `main.c` and r.sun
`rsunlib.c` of the same GRASS tag (null-cell handling re-read from the tag-8.5.0 files).
-/
namespace EEMT.Terrain
variable {α : Type} [Elem α]

namespace Grass

/-- r.slope.aspect main.c:811: `dx = ((c1 + 2 c4 + c7) - (c3 + 2 c6 + c9)) / H`, `H = 8 ew_res`
(projected CRS, zscale 1): west minus east. -/
def dx (c1 c3 c4 c6 c7 c9 H : α) : α := ((c1 + 2.0 * c4 + c7) - (c3 + 2.0 * c6 + c9)) / H

/-- r.slope.aspect main.c:812: `dy = ((c7 + 2 c8 + c9) - (c1 + 2 c2 + c3)) / V`, `V = 8 ns_res`:
south minus north. -/
def dy (c1 c2 c3 c7 c8 c9 V : α) : α := ((c7 + 2.0 * c8 + c9) - (c1 + 2.0 * c2 + c3)) / V

/-- r.slope.aspect main.c:815-817: slope `atan √(dx² + dy²)` (written in degrees there; radians
here). -/
def slope (dx dy : α) : α := Elem.atan (Elem.sqrt (dx * dx + dy * dy))

/-- r.slope.aspect main.c:875-890, aspect from GRASS's own `dx, dy`: `0` when `dx² + dy² = 0`
(`slp_in_perc == 0`); `90` or `270` when `dx = 0` (`dy > 0` gives 90); otherwise
`atan2(dy, dx)` in degrees, `≤ 0 ↦ + 360`. (`dx = 0` is written with two order tests: `Elem` has
no decidable equality.) -/
def aspect (dx dy : α) : α :=
  if dx * dx + dy * dy ≤ 0.0 then 0.0
  else if dx ≤ 0.0 then
    (if 0.0 ≤ dx then (if 0.0 < dy then 90.0 else 270.0)
     else (let a := Elem.atan2 dy dx * (180.0 / Elem.pi); if a ≤ 0.0 then a + 360.0 else a))
  else (let a := Elem.atan2 dy dx * (180.0 / Elem.pi); if a ≤ 0.0 then a + 360.0 else a)

/-- r.slope.aspect main.c:978-992 profile curvature from GRASS's (negated) derivatives:
`(dxx dx² + 2 dxy dx dy + dyy dy²) / (g² (1 + g²)^{3/2})`. -/
def pcurv (dx dy dxx dxy dyy : α) : α :=
  (dxx * dx * dx + 2.0 * dxy * dx * dy + dyy * dy * dy) /
    ((dx * dx + dy * dy) * ((1.0 + (dx * dx + dy * dy)) * Elem.sqrt (1.0 + (dx * dx + dy * dy))))

/-- r.slope.aspect main.c:978-992 tangential curvature:
`(dxx dy² - 2 dxy dx dy + dyy dx²) / (g² (1 + g²)^{1/2})`. -/
def tcurv (dx dy dxx dxy dyy : α) : α :=
  (dxx * dy * dy - 2.0 * dxy * dx * dy + dyy * dx * dx) /
    ((dx * dx + dy * dy) * Elem.sqrt (1.0 + (dx * dx + dy * dy)))

end Grass

namespace Gdal

/-- gdaldem slope (apps/gdaldem_lib.cpp:1351-1353): `dx = ((c1 + 2 c4 + c7) - (c3 + 2 c6 + c9)) /
ewres` (west minus east; the 1/8 is applied later). -/
def slopeDx (c1 c3 c4 c6 c7 c9 ewres : α) : α :=
  ((c1 + 2.0 * c4 + c7) - (c3 + 2.0 * c6 + c9)) / ewres

/-- gdaldem slope (apps/gdaldem_lib.cpp:1355-1357): `dy = ((c7 + 2 c8 + c9) - (c1 + 2 c2 + c3)) /
nsres` (south minus north; `nsres` is the signed geotransform entry). -/
def slopeDy (c1 c2 c3 c7 c8 c9 nsres : α) : α :=
  ((c7 + 2.0 * c8 + c9) - (c1 + 2.0 * c2 + c3)) / nsres

/-- gdaldem slope (apps/gdaldem_lib.cpp:1359-1364): `atan(√(dx² + dy²) / 8)` (degrees there;
radians here). -/
def slope (dx dy : α) : α := Elem.atan (Elem.sqrt (dx * dx + dy * dy) / 8.0)

/-- gdaldem aspect (apps/gdaldem_lib.cpp:1421-1450, `GDALAspectAlg`, Horn): `dx = (c3 + 2 c6 + c9) -
(c1 + 2 c4 + c7)`, east minus west, NOT divided by the cell size ... -/
def aspectDx (c1 c3 c4 c6 c7 c9 : α) : α := (c3 + 2.0 * c6 + c9) - (c1 + 2.0 * c4 + c7)

/-- ... `dy = (c7 + 2 c8 + c9) - (c1 + 2 c2 + c3)`, south minus north. -/
def aspectDy (c1 c2 c3 c7 c8 c9 : α) : α := (c7 + 2.0 * c8 + c9) - (c1 + 2.0 * c2 + c3)

/-- gdaldem azimuth mode: `a > 90 ↦ 450 - a`, otherwise `90 - a` (degrees). -/
def aspectAzimuthOfDeg (a : α) : α := if 90.0 < a then 450.0 - a else 90.0 - a

/-- gdaldem's final step `aspect == 360 ↦ 0` (equality written as two order tests). -/
def wrap360 (b : α) : α := if 360.0 ≤ b then (if b ≤ 360.0 then 0.0 else b) else b

/-- gdaldem aspect in azimuth mode (degrees) from its own `dx, dy`: `atan2(dy, -dx)` in degrees,
then the azimuth conversion and `360 ↦ 0`. Flat windows (`dx = dy = 0`) get nodata in gdaldem
(0 with `-zero_for_flat`); that branch is not modelled. -/
def aspectAzimuth (dx dy : α) : α := wrap360 (aspectAzimuthOfDeg (radToDeg (Elem.atan2 dy (-dx))))

end Gdal
end EEMT.Terrain

namespace EEMT.Horizon.Grass
variable {α : Type} [Elem α]

/-- r.horizon `horizon_height` (main.c:1063-1119), one step of the sequential update for a sample
`(L, z)`: `if z₀ + κ(L) + L·T < z then T := (z - z₀ - κ(L)) / L`. -/
def horizonStep (κ : α → α) (z0 : α) (T : α) (s : α × α) : α :=
  if z0 + κ s.1 + s.1 * T < s.2 then (s.2 - z0 - κ s.1) / s.1 else T

/-- r.horizon's `tanh0`: the sequential update from `T = 0` over the samples along the ray. -/
def horizonTanSeq (κ : α → α) (z0 : α) (samples : List (α × α)) : α :=
  samples.foldl (horizonStep κ z0) 0.0

/-- r.horizon raster mode for one direction, on elevations as r.horizon stores them: a null cell
is `UNDEFZ = -9999` (main.c:55, :670-673). An undefined origin keeps the `0` the output array is
filled with (main.c:1156; the cell is skipped at :1226, and `horizon_height` itself returns 0 for
it at :1082-1085); otherwise `tanh0` is the sequential update over the samples as read, null
samples included as `-9999`. `z == UNDEFZ` is written as two order tests (`Elem` has no decidable
equality). -/
def horizonTanRaster (κ : α → α) (z0 : α) (samples : List (α × α)) : α :=
  if z0 ≤ -9999.0 then (if -9999.0 ≤ z0 then 0.0 else horizonTanSeq κ z0 samples)
  else horizonTanSeq κ z0 samples

/-- r.sun's on-the-fly shadow march (rsunlib.c:269-311 `searching`, driven by the loop of
`lumcline2` at :379-387) over samples `(L, z)` as r.sun stores them (null = `UNDEFZ = -9999`,
rsunglobals.h:35), without the region-edge and `z_max` exits: a sample with
`z₀ + κ(L) + L tan h < z` ends the march in shadow (`1`); after an undefined sample the next call
returns at once (`zp == UNDEFZ`, :276-277) and the march ends lit (`0`). -/
def rSunShadowMarch (κ : α → α) (z0 tanh : α) : List (α × α) → α
  | [] => 0.0
  | x :: rest =>
    if z0 + κ x.1 + x.1 * tanh < x.2 then 1.0
    else if x.2 ≤ -9999.0 then (if -9999.0 ≤ x.2 then 0.0 else rSunShadowMarch κ z0 tanh rest)
    else rSunShadowMarch κ z0 tanh rest

/-- r.sun's shadow test at solar altitude `h` (`tanSolarAltitude = tan h`, rsunlib.c:264). -/
def rSunShadowLOS (κ : α → α) (z0 h : α) (samples : List (α × α)) : α :=
  rSunShadowMarch κ z0 (Elem.tan h) samples

/-- r.horizon march direction for an angle `t` counter-clockwise from east (main.c:1181-1184,
:1213-1216 `inputAngle = angle + π/2`, :766-768 `delt_lon ∝ sin(inputAngle)`): east component
`cos t` ... -/
def dirEast (t : α) : α := Elem.cos t

/-- ... and north component `sin t` (`delt_lat ∝ -cos(inputAngle)`). -/
def dirNorth (t : α) : α := Elem.sin t

end EEMT.Horizon.Grass
