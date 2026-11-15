-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
import EEMTKernel.Solar.Conventions
/-!
# Solar geometry kernels (family `solar`)

Registry rows: `equations/registry.toml`, family `solar`, tiers 1 and 2. Every kernel is generic
over `Elem`, uses decimal literals only and is composed from sub-kernels of at most about ten
operations. Angles are radians unless a name says otherwise; latitude `φ` and declination `δ` are
in the **astronomical** convention (`AstroAngles`: `φ > 0` north, `δ > 0` in June) unless a
kernel says it takes the GRASS-internal convention.

Sources (verification labels as in the registry rows): Hofierka & Šúri 2002 (primary-read),
OSGeo/grass@8.5.0 `raster/r.sun/{main.c,rsunlib.c}` (primary-read), FAO-56 ch. 3
(primary-read), NOAA GML solar equations sheet and pveducation.org (secondary-read).

Approved decisions used here: SDR-019 A (I₀ = 1367 is a parameter), SDR-020 A (r.sun/ESRA
declination and distance factor), SDR-021 A and SDR-026 A (compass azimuth, `0 = North`,
clockwise; East-origin angle `(π/2 - A_N) mod 2π`), SDR-027 A (clamp form of sunrise/sunset),
SDR-028 A (astronomical day length, clamp form).
-/
namespace EEMT.Solar
variable {α : Type} [Elem α]

/-! ## Day angle, declination, distance factor -/

/-- `solar.day_angle`: `j' = 2π j / 365.25` (Hofierka & Šúri 2002 Eq. 3; rsunlib.c:129). -/
def dayAngle (j : α) : α := 2.0 * Elem.pi * j / 365.25

/-- Inner argument of the r.sun declination: `j' - 1.4 + 0.0355 sin(j' - 0.0489)`. -/
def declinationArg (jp : α) : α := jp - 1.4 + 0.0355 * Elem.sin (jp - 0.0489)

/-- `solar.declination` (SDR-020 A): `δ = asin(0.3978 sin(declinationArg j'))`, astronomical
sign (positive in June). Hofierka & Šúri 2002 Eq. 15. GRASS stores `-δ` (main.c:2126). -/
def declination (jp : α) : α := Elem.asin (0.3978 * Elem.sin (declinationArg jp))

/-- GRASS-internal declination, transcribed from `com_declin` (OSGeo/grass@8.5.0
raster/r.sun/main.c:2117-2130): `decl = asin(0.3978 sin(...)); decl = -decl;`. Negative in June;
it is the declination of `GrassAngles` (`EEMTKernel.Solar.Conventions`). -/
def comDeclin (jp : α) : α := -(Elem.asin (0.3978 * Elem.sin (declinationArg jp)))

/-- `solar.eccentricity_factor` (SDR-020 A): `ε = 1 + 0.03344 cos(j' - 0.048869)`
(Hofierka & Šúri 2002 Eq. 2; rsunlib.c:130). -/
def eccentricityFactor (jp : α) : α := 1.0 + 0.03344 * Elem.cos (jp - 0.048869)

/-- `solar.extraterrestrial_normal_irradiance` (SDR-019 A): `G₀ = I₀ ε(j')`, `I₀` in W m⁻²
(r.sun default 1367). -/
def extraterrestrialNormal (I0 jp : α) : α := I0 * eccentricityFactor jp

/-! ## Hour angle and the direction coefficients -/

/-- `solar.hour_angle`: `T = (π/12)(t - 12)`, `t` local solar time in hours
(Hofierka & Šúri 2002 p. 5; rsun `hour_to_time_angle`). -/
def hourAngle (t : α) : α := Elem.pi / 12.0 * (t - 12.0)

/-- The five day-constant coefficients of Hofierka & Šúri 2002 Eq. 14 (r.sun `lum_C*`). -/
structure LumC (α : Type) where
  c11 : α
  c13 : α
  c22 : α
  c31 : α
  c33 : α

/-- `C₁₁ = sin φ cos δ`. -/
def lumC11 (φ δ : α) : α := Elem.sin φ * Elem.cos δ
/-- `C₁₃ = -cos φ sin δ`. -/
def lumC13 (φ δ : α) : α := -(Elem.cos φ * Elem.sin δ)
/-- `C₂₂ = cos δ`. -/
def lumC22 (δ : α) : α := Elem.cos δ
/-- `C₃₁ = cos φ cos δ`. -/
def lumC31 (φ δ : α) : α := Elem.cos φ * Elem.cos δ
/-- `C₃₃ = sin φ sin δ`. -/
def lumC33 (φ δ : α) : α := Elem.sin φ * Elem.sin δ

/-- `solar.lum_constants`: all five coefficients. -/
def lumConstants (φ δ : α) : LumC α :=
  ⟨lumC11 φ δ, lumC13 φ δ, lumC22 δ, lumC31 φ δ, lumC33 φ δ⟩

/-! ## Altitude, sun vector, azimuth -/

/-- `solar.sin_altitude`: `sin h₀ = C₃₁ cos T + C₃₃` (Hofierka & Šúri 2002 Eq. 13). -/
def sinSolarAltitude (φ δ T : α) : α := lumC31 φ δ * Elem.cos T + lumC33 φ δ

/-- `solar.altitude`: `h₀ = asin(sin h₀)` (rsunlib.c:219-220). -/
def solarAltitude (φ δ T : α) : α := Elem.asin (sinSolarAltitude φ δ T)

/-- `L_x = -C₂₂ sin T`: east component of the sun vector (both conventions). -/
def sunDirX (δ T : α) : α := -(lumC22 δ * Elem.sin T)

/-- `L_y = C₁₁ cos T + C₁₃`: with astronomical signs the SOUTH component; with GRASS-internal
signs (negated φ and δ) the NORTH component (`solar.sun_vector_horizontal`). -/
def sunDirY (φ δ T : α) : α := lumC11 φ δ * Elem.cos T + lumC13 φ δ

/-- `solar.sun_vector_horizontal`: `(L_x, L_y)`. -/
def sunVectorHorizontal (φ δ T : α) : α × α := (sunDirX δ T, sunDirY φ δ T)

/-- North component of the sun vector for astronomical (geographic) signs:
`cos φ sin δ - sin φ cos δ cos T` (SDR-021 A). -/
def sunDirNorth (φ δ T : α) : α := -(sunDirY φ δ T)

/-- `acos(L_y / √(L_x² + L_y²))`. -/
def azimuthAcos (lx ly : α) : α := Elem.acos (ly / Elem.sqrt (lx * lx + ly * ly))

/-- `solar.azimuth`: r.sun `solarAzimuth` from a horizontal vector (rsunlib.c:223-237): the
angle from the `+L_y` axis toward the `+L_x` axis, in `[0, 2π)`. The code guard
`√(L_x² + L_y²) ≤ 1e-4 ⇒ 0` is outside the kernel's domain and not modelled. -/
def azimuthFromVector (lx ly : α) : α :=
  if lx < 0.0 then 2.0 * Elem.pi - azimuthAcos lx ly else azimuthAcos lx ly

/-- Canonical compass solar azimuth (SDR-021 A): `0 = North`, clockwise, from geographic
latitude and declination. -/
def solarAzimuth (φ δ T : α) : α := azimuthFromVector (sunDirX δ T) (sunDirNorth φ δ T)

/-- `solar.sun_azimuth_angle` (SDR-021 A, SDR-026 A): East-origin counter-clockwise angle
`s = (π/2 - A_N) mod 2π` for a compass azimuth `A_N ∈ [0, 2π)`. GRASS (rsunlib.c:239-242) uses
`<` here and returns `2π` at `A_N = π/2`; see `Legacy.Grass.sunAzimuthAngle`. -/
def sunAzimuthAngle (A : α) : α :=
  if A ≤ Elem.pi / 2.0 then Elem.pi / 2.0 - A else 2.5 * Elem.pi - A

/-- `solar.zenith`: `Z = π/2 - h₀`. -/
def zenith (h0 : α) : α := Elem.pi / 2.0 - h0

/-! ## Sunrise, sunset, day length (SDR-027 A, SDR-028 A) -/

/-- `clamp(x, -1, 1)`. -/
def clampUnit (x : α) : α := if x < -1.0 then -1.0 else if 1.0 < x then 1.0 else x

/-- Sunrise argument `-C₃₃ / C₃₁` (`= -tan φ tan δ` when `cos φ cos δ ≠ 0`). -/
def sunriseArg (φ δ : α) : α := -(lumC33 φ δ / lumC31 φ δ)

/-- `solar.sunrise_hour_angle` (SDR-027 A): `ω_s = acos(clamp(-C₃₃/C₃₁, -1, 1))`. -/
def sunriseHourAngle (φ δ : α) : α := Elem.acos (clampUnit (sunriseArg φ δ))

/-- Sunrise, local solar time: `t_r = 12 - (12/π) ω_s`. -/
def sunriseHour (φ δ : α) : α := 12.0 - 12.0 / Elem.pi * sunriseHourAngle φ δ

/-- Sunset, local solar time: `t_s = 12 + (12/π) ω_s`. -/
def sunsetHour (φ δ : α) : α := 12.0 + 12.0 / Elem.pi * sunriseHourAngle φ δ

/-- `solar.sunrise_sunset_times` (SDR-027 A): `(t_r, t_s)`. -/
def sunriseSunset (φ δ : α) : α × α := (sunriseHour φ δ, sunsetHour φ δ)

/-- `solar.day_length` (SDR-028 A): `N = (24/π) ω_s` hours (FAO-56 Eq. 34, clamp form). -/
def dayLength (φ δ : α) : α := 24.0 / Elem.pi * sunriseHourAngle φ δ

/-! ## Alternative and documented forms (tier 2) -/

/-- NOAA/Spencer fractional year at noon, non-leap: `Γ = 2π (d - 1) / 365`. -/
def spencerGamma (d : α) : α := 2.0 * Elem.pi * (d - 1.0) / 365.0

/-- First harmonic of the Spencer declination series (with the constant term). -/
def spencerDecl1 (g : α) : α := 0.006918 - 0.399912 * Elem.cos g + 0.070257 * Elem.sin g

/-- Second and third harmonics of the Spencer declination series. -/
def spencerDecl23 (g : α) : α :=
  -(0.006758 * Elem.cos (2.0 * g)) + 0.000907 * Elem.sin (2.0 * g)
    - 0.002697 * Elem.cos (3.0 * g) + 0.00148 * Elem.sin (3.0 * g)

/-- `solar.declination_spencer` (tier 2; SDR-020 alternative B): Spencer/NOAA series at day `d`. -/
def declinationSpencer (d : α) : α := spencerDecl1 (spencerGamma d) + spencerDecl23 (spencerGamma d)

/-- `sin` of an angle in degrees. -/
def sinDeg (x : α) : α := Elem.sin (x * Elem.pi / 180.0)

/-- `solar.declination_cooper` (tier 2; SDR-020 alternative C): `23.45° sin(360°(284 + n)/365)`,
result in DEGREES (sine argument in degrees). -/
def declinationCooper (n : α) : α := 23.45 * sinDeg (360.0 / 365.0 * (284.0 + n))

/-- `solar.eccentricity_spencer` (tier 2): Spencer distance-factor series at `Γ`. -/
def eccentricitySpencer (g : α) : α :=
  1.000110 + 0.034221 * Elem.cos g + 0.001280 * Elem.sin g + 0.000719 * Elem.cos (2.0 * g)
    + 0.000077 * Elem.sin (2.0 * g)

/-- `solar.distance_ratio` (tier 2): `S_c (r₀/r)²`. -/
def inverseSquareIrradiance (Sc r0 r : α) : α := Sc * ((r0 / r) * (r0 / r))

/-- Wrap an angle in `(-π, π]` to `[0, 2π)`. -/
def wrapTwoPi (a : α) : α := if a < 0.0 then a + 2.0 * Elem.pi else a

/-- Raw notebook azimuth `atan2(sin T, cos T sin φ - tan δ cos φ)` (South origin, West
positive). -/
def azimuthAtan2Raw (φ δ T : α) : α :=
  Elem.atan2 (Elem.sin T) (Elem.cos T * Elem.sin φ - Elem.tan δ * Elem.cos φ)

/-- `solar.azimuth_atan2` (tier 2; SDR-026): the teaching notebook's azimuth, wrapped to
`[0, 2π)` (notebooks/01_background/02_solar_topography.ipynb cell 4). -/
def azimuthAtan2 (φ δ T : α) : α := wrapTwoPi (azimuthAtan2Raw φ δ T)

/-- `solar.local_solar_time_simple` (tier 2): `t_solar = t_clock + λ/15 - z` (no equation of
time). -/
def localSolarTimeSimple (tc lam z : α) : α := tc + lam / 15.0 - z

/-- r.sun civil-time conversion of an hour angle (`solar.civil_time_angle`, tier 3; used for the
E property of `solar.local_solar_time_simple`): `T_solar = T_civil - (π/12)(E + z - λ/15)`. -/
def civilToSolarHourAngle (Tc E z lam : α) : α := Tc - Elem.pi / 12.0 * (E + z - lam / 15.0)

/-- The notebook's 26 sample hours `6, 6.5, …, 18.5` (cell 6, `np.arange(6, 19, 0.5)`). -/
def nbSampleHours : List α :=
  [6.0, 6.5, 7.0, 7.5, 8.0, 8.5, 9.0, 9.5, 10.0, 10.5, 11.0, 11.5, 12.0, 12.5, 13.0, 13.5,
   14.0, 14.5, 15.0, 15.5, 16.0, 16.5, 17.0, 17.5, 18.0, 18.5]

/-- Half an hour if the sun is above the horizon at solar time `t`, else 0. -/
def nbSampleStep (φ δ acc t : α) : α :=
  if 0.0 < sinSolarAltitude φ δ (hourAngle t) then acc + 0.5 else acc

/-- `solar.day_length_nb_sampled` (tier 2; SDR-028): the notebook's sampled daylight duration
`0.5 · #{t ∈ {6, …, 18.5} : h₀(t) > 0}` hours. -/
def dayLengthNbSampled (φ δ : α) : α := nbSampleHours.foldl (nbSampleStep φ δ) 0.0

end EEMT.Solar
