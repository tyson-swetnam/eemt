-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Solar sign conventions

Two conventions for the latitude `φ` and the solar declination `δ` (both in radians) are in use,
and kernels state which one they take:

* **astronomical** (`AstroAngles`): `φ > 0` in the northern hemisphere, `δ > 0` in the northern
  summer (June). This is what rsun (`rsun-core/src/solar.rs`, `radiation.rs`) and the papers use.
* **GRASS-internal** (`GrassAngles`): GRASS r.sun negates both. `raster/r.sun/main.c`
  (OSGeo/grass@8.5.0) computes `decl = asin(0.3978 * sin(...)); decl = -decl;` (com_declin,
  main.c:2125-2126) and `sinlat = sin(-latitude); coslat = cos(-latitude);` (main.c:1935-1936).
  A GRASS-internal declination is therefore negative in June.

`AstroAngles.toGrass` and `GrassAngles.toAstro` negate both angles. The product
`sin φ · sin δ` is the same in both conventions; terms odd in one of them (for example GRASS
`lum_Ly`, rsunlib.c:195) change sign, which is why a kernel must name its convention.
Theorems about the conversion are in `EEMTVerify.Solar.Conventions`.
-/
namespace EEMT

/-- Latitude and declination in the astronomical convention (radians). -/
structure AstroAngles (α : Type) where
  lat : α
  decl : α

/-- Latitude and declination as GRASS r.sun holds them internally: both negated (radians). -/
structure GrassAngles (α : Type) where
  lat : α
  decl : α

variable {α : Type} [Elem α]

/-- Astronomical → GRASS-internal: negate latitude and declination. -/
def AstroAngles.toGrass (a : AstroAngles α) : GrassAngles α := ⟨-a.lat, -a.decl⟩

/-- GRASS-internal → astronomical: negate latitude and declination. -/
def GrassAngles.toAstro (g : GrassAngles α) : AstroAngles α := ⟨-g.lat, -g.decl⟩

/-- `sin φ · sin δ` in the astronomical convention. -/
def AstroAngles.sinLatSinDecl (a : AstroAngles α) : α := Elem.sin a.lat * Elem.sin a.decl

/-- `sin φ_g · sin δ_g` in the GRASS-internal convention. -/
def GrassAngles.sinLatSinDecl (g : GrassAngles α) : α := Elem.sin g.lat * Elem.sin g.decl

end EEMT
