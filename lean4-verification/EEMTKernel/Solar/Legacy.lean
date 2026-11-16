-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Solar.Geometry
/-!
# Legacy solar forms (test oracles only)

Each definition transcribes one legacy code or documentation location as it exists today, so that
its difference from the canonical kernel (`EEMTKernel.Solar.Geometry`) can be stated as a
divergence theorem (`EEMTVerify.Solar.Legacy`) and pinned by reference vectors
(`equations/refvec/solar_legacy.json`). The owner's instruction (2026-11-15) is to implement the
canonical forms; these exist only as oracles until the legacy code is removed.
-/
namespace EEMT.Solar.Legacy
variable {α : Type} [Elem α]

/-- rsun `declination` (rsun/rsun-core/src/solar.rs:16-19): the r.sun form with the argument
clamped to `[-1, 1]` before `asin` (`asin_safe`, solar.rs:107-109). Over ℝ the clamp is the
identity (`EEMT.Solar.Legacy.rsun_declination_eq`). -/
def Rsun.declination (day : α) : α :=
  Elem.asin (clampUnit (0.3978 * Elem.sin (declinationArg (dayAngle day))))

/-- rsun `solar_position` azimuth (rsun/rsun-core/src/solar.rs:83-92): the r.sun formula fed
with ASTRONOMICAL latitude and declination, so `L_y` is the south component and the result is
measured from South toward East (SDR-021: canonical option A is the compass azimuth). -/
def Rsun.solarAzimuth (φ δ T : α) : α := azimuthFromVector (sunDirX δ T) (sunDirY φ δ T)

/-- GRASS `sunAzimuthAngle` (OSGeo/grass@8.5.0 raster/r.sun/rsunlib.c:239-242):
`A < π/2 ⇒ π/2 - A`, else `5π/2 - A`; returns `2π` (not `0`) at `A = π/2` (SDR-021 A / SDR-026 A
use the mod-2π form). -/
def Grass.sunAzimuthAngle (A : α) : α :=
  if A < 0.5 * Elem.pi then 0.5 * Elem.pi - A else 2.5 * Elem.pi - A

/-- GRASS r.sun mode-1 time angle in degrees (OSGeo/grass@8.5.0 raster/r.sun/main.c:785-794):
`tim = (timo - 12) * 15; if (tim < 0) tim += 360;`. -/
def Grass.timeAngleDeg (t : α) : α :=
  if (t - 12.0) * 15.0 < 0.0 then (t - 12.0) * 15.0 + 360.0 else (t - 12.0) * 15.0

/-- GRASS r.sun mode-1 time angle in radians (main.c:792: `tim = M_PI * tim / 180`). It equals
the canonical `hourAngle t` for `t ≥ 12` and `hourAngle t + 2π` before noon. -/
def Grass.timeAngleMode1 (t : α) : α := Elem.pi * Grass.timeAngleDeg t / 180.0

/-- Declination pseudo-code of docs/algorithms/solar-radiation.md:146: the degree argument
`360/365 (284 + n)` passed to a RADIAN sine, result read as degrees (SDR-020). -/
def Docs.declinationCooperRadians (n : α) : α := 23.45 * Elem.sin (360.0 / 365.0 * (284.0 + n))

/-- rsun `sunrise_sunset` normal branch in degrees (solar.rs:47-51):
`((90 - p°)/15 + 6, (p° - 90)/15 + 18)` with `p° = acos(pom) · 180/π`. -/
def Rsun.sunriseSunsetDeg (pom : α) : α × α :=
  ((90.0 - Elem.acos pom * (180.0 / Elem.pi)) / 15.0 + 6.0,
   (Elem.acos pom * (180.0 / Elem.pi) - 90.0) / 15.0 + 18.0)

/-- rsun `sunrise_sunset` branches on `pom = -C₃₃/C₃₁` (solar.rs:46-53). -/
def Rsun.sunriseSunsetPom (pom : α) : α × α :=
  if Elem.abs pom ≤ 1.0 then Rsun.sunriseSunsetDeg pom
  else if pom < 0.0 then (0.0, 24.0) else (12.0, 12.0)

/-- rsun `sunrise_sunset` (rsun/rsun-core/src/solar.rs:29-53), including its own rule for
`|C₃₁| < 1e-4` (`C₃₃ > 0 ⇒ (0, 24)`, else `(12, 12)`), which lies outside the canonical domain
of SDR-027 A. -/
def Rsun.sunriseSunset (φ δ : α) : α × α :=
  if Elem.abs (lumC31 φ δ) < 0.0001 then
    (if 0.0 < lumC33 φ δ then (0.0, 24.0) else (12.0, 12.0))
  else Rsun.sunriseSunsetPom (sunriseArg φ δ)

end EEMT.Solar.Legacy
