-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
/-!
# Bridges for the `solar` kernels

For every kernel `foo` of `EEMTKernel.Solar.Geometry`: `foo_real'` is the kernel at `ℝ` with the
kernel's decimal literals and Mathlib functions (`rfl`), and `foo_real` the same with Mathlib
numerals or with sub-kernels unfolded. Bridges say how the generic definition unfolds; they are
not properties and are excluded from theorem counts (`@[eemt_bridge]`). Every property theorem in
`EEMTVerify.Solar.*` starts by rewriting with these.
-/
namespace EEMT.Solar
open Real

/-! ## Day angle, declination, distance factor -/

@[eemt_bridge] theorem dayAngle_real' (j : ℝ) : dayAngle j = 2.0 * π * j / 365.25 := rfl
@[eemt_bridge] theorem dayAngle_real (j : ℝ) : dayAngle j = 2 * π * j / 365.25 := by
  rw [dayAngle_real']; norm_num

@[eemt_bridge] theorem declinationArg_real (x : ℝ) :
    declinationArg x = x - 1.4 + 0.0355 * Real.sin (x - 0.0489) := rfl

@[eemt_bridge] theorem declination_real' (x : ℝ) :
    declination x = arcsin (0.3978 * Real.sin (declinationArg x)) := rfl
@[eemt_bridge] theorem declination_real (x : ℝ) :
    declination x = arcsin (0.3978 * Real.sin (x - 1.4 + 0.0355 * Real.sin (x - 0.0489))) := rfl

@[eemt_bridge] theorem comDeclin_real' (x : ℝ) :
    comDeclin x = -arcsin (0.3978 * Real.sin (declinationArg x)) := rfl
@[eemt_bridge] theorem comDeclin_real (x : ℝ) :
    comDeclin x = -arcsin (0.3978 * Real.sin (x - 1.4 + 0.0355 * Real.sin (x - 0.0489))) := rfl

@[eemt_bridge] theorem eccentricityFactor_real' (x : ℝ) :
    eccentricityFactor x = 1.0 + 0.03344 * Real.cos (x - 0.048869) := rfl
@[eemt_bridge] theorem eccentricityFactor_real (x : ℝ) :
    eccentricityFactor x = 1 + 0.03344 * Real.cos (x - 0.048869) := by
  rw [eccentricityFactor_real']; norm_num

@[eemt_bridge] theorem extraterrestrialNormal_real' (I0 x : ℝ) :
    extraterrestrialNormal I0 x = I0 * eccentricityFactor x := rfl
@[eemt_bridge] theorem extraterrestrialNormal_real (I0 x : ℝ) :
    extraterrestrialNormal I0 x = I0 * (1 + 0.03344 * Real.cos (x - 0.048869)) := by
  rw [extraterrestrialNormal_real', eccentricityFactor_real]

/-! ## Hour angle, coefficients, altitude, sun vector -/

@[eemt_bridge] theorem hourAngle_real' (t : ℝ) : hourAngle t = π / 12.0 * (t - 12.0) := rfl
@[eemt_bridge] theorem hourAngle_real (t : ℝ) : hourAngle t = π / 12 * (t - 12) := by
  rw [hourAngle_real']; norm_num

@[eemt_bridge] theorem lumC11_real (φ δ : ℝ) : lumC11 φ δ = Real.sin φ * Real.cos δ := rfl
@[eemt_bridge] theorem lumC13_real (φ δ : ℝ) : lumC13 φ δ = -(Real.cos φ * Real.sin δ) := rfl
@[eemt_bridge] theorem lumC22_real (δ : ℝ) : lumC22 δ = Real.cos δ := rfl
@[eemt_bridge] theorem lumC31_real (φ δ : ℝ) : lumC31 φ δ = Real.cos φ * Real.cos δ := rfl
@[eemt_bridge] theorem lumC33_real (φ δ : ℝ) : lumC33 φ δ = Real.sin φ * Real.sin δ := rfl

@[eemt_bridge] theorem lumConstants_real' (φ δ : ℝ) :
    lumConstants φ δ = ⟨lumC11 φ δ, lumC13 φ δ, lumC22 δ, lumC31 φ δ, lumC33 φ δ⟩ := rfl
@[eemt_bridge] theorem lumConstants_real (φ δ : ℝ) :
    lumConstants φ δ = ⟨Real.sin φ * Real.cos δ, -(Real.cos φ * Real.sin δ), Real.cos δ,
      Real.cos φ * Real.cos δ, Real.sin φ * Real.sin δ⟩ := rfl

@[eemt_bridge] theorem sinSolarAltitude_real' (φ δ T : ℝ) :
    sinSolarAltitude φ δ T = lumC31 φ δ * Real.cos T + lumC33 φ δ := rfl
@[eemt_bridge] theorem sinSolarAltitude_real (φ δ T : ℝ) :
    sinSolarAltitude φ δ T =
      Real.cos φ * Real.cos δ * Real.cos T + Real.sin φ * Real.sin δ := rfl

@[eemt_bridge] theorem solarAltitude_real' (φ δ T : ℝ) :
    solarAltitude φ δ T = arcsin (sinSolarAltitude φ δ T) := rfl
@[eemt_bridge] theorem solarAltitude_real (φ δ T : ℝ) :
    solarAltitude φ δ T =
      arcsin (Real.cos φ * Real.cos δ * Real.cos T + Real.sin φ * Real.sin δ) := rfl

@[eemt_bridge] theorem sunDirX_real (δ T : ℝ) : sunDirX δ T = -(Real.cos δ * Real.sin T) := rfl
@[eemt_bridge] theorem sunDirY_real' (φ δ T : ℝ) :
    sunDirY φ δ T = lumC11 φ δ * Real.cos T + lumC13 φ δ := rfl
@[eemt_bridge] theorem sunDirY_real (φ δ T : ℝ) :
    sunDirY φ δ T = Real.sin φ * Real.cos δ * Real.cos T - Real.cos φ * Real.sin δ := by
  rw [sunDirY_real', lumC11_real, lumC13_real]; ring
@[eemt_bridge] theorem sunDirNorth_real (φ δ T : ℝ) :
    sunDirNorth φ δ T = Real.cos φ * Real.sin δ - Real.sin φ * Real.cos δ * Real.cos T := by
  show -(sunDirY φ δ T) = _
  rw [sunDirY_real]; ring

@[eemt_bridge] theorem sunVectorHorizontal_real' (φ δ T : ℝ) :
    sunVectorHorizontal φ δ T = (sunDirX δ T, sunDirY φ δ T) := rfl
@[eemt_bridge] theorem sunVectorHorizontal_real (φ δ T : ℝ) :
    sunVectorHorizontal φ δ T = (-(Real.cos δ * Real.sin T),
      Real.sin φ * Real.cos δ * Real.cos T - Real.cos φ * Real.sin δ) := by
  rw [sunVectorHorizontal_real', sunDirX_real, sunDirY_real]


@[eemt_bridge] theorem zenith_real' (h : ℝ) : zenith h = π / 2.0 - h := rfl
@[eemt_bridge] theorem zenith_real (h : ℝ) : zenith h = π / 2 - h := by
  rw [zenith_real']; norm_num

/-! ## Azimuth -/

@[eemt_bridge] theorem azimuthAcos_real (lx ly : ℝ) :
    azimuthAcos lx ly = arccos (ly / √(lx * lx + ly * ly)) := rfl

@[eemt_bridge] theorem azimuthFromVector_real' (lx ly : ℝ) :
    azimuthFromVector lx ly =
      if lx < 0.0 then 2.0 * π - azimuthAcos lx ly else azimuthAcos lx ly := rfl
@[eemt_bridge] theorem azimuthFromVector_real (lx ly : ℝ) :
    azimuthFromVector lx ly =
      if lx < 0 then 2 * π - arccos (ly / √(lx ^ 2 + ly ^ 2))
      else arccos (ly / √(lx ^ 2 + ly ^ 2)) := by
  rw [azimuthFromVector_real', azimuthAcos_real]; norm_num [sq]

@[eemt_bridge] theorem solarAzimuth_real' (φ δ T : ℝ) :
    solarAzimuth φ δ T = azimuthFromVector (sunDirX δ T) (sunDirNorth φ δ T) := rfl

@[eemt_bridge] theorem sunAzimuthAngle_real' (A : ℝ) :
    sunAzimuthAngle A = if A ≤ π / 2.0 then π / 2.0 - A else 2.5 * π - A := rfl
@[eemt_bridge] theorem sunAzimuthAngle_real (A : ℝ) :
    sunAzimuthAngle A = if A ≤ π / 2 then π / 2 - A else 5 / 2 * π - A := by
  rw [sunAzimuthAngle_real']; norm_num

/-! ## Sunrise, sunset, day length -/

@[eemt_bridge] theorem clampUnit_real' (x : ℝ) :
    clampUnit x = if x < -1.0 then -1.0 else if 1.0 < x then 1.0 else x := rfl
@[eemt_bridge] theorem clampUnit_real (x : ℝ) :
    clampUnit x = if x < -1 then -1 else if 1 < x then 1 else x := by
  rw [clampUnit_real']; norm_num

@[eemt_bridge] theorem sunriseArg_real (φ δ : ℝ) :
    sunriseArg φ δ = -(Real.sin φ * Real.sin δ / (Real.cos φ * Real.cos δ)) := rfl

@[eemt_bridge] theorem sunriseHourAngle_real' (φ δ : ℝ) :
    sunriseHourAngle φ δ = arccos (clampUnit (sunriseArg φ δ)) := rfl
@[eemt_bridge] theorem sunriseHourAngle_real (φ δ : ℝ) :
    sunriseHourAngle φ δ = arccos (clampUnit
      (-(Real.sin φ * Real.sin δ / (Real.cos φ * Real.cos δ)))) := rfl

@[eemt_bridge] theorem sunriseHour_real' (φ δ : ℝ) :
    sunriseHour φ δ = 12.0 - 12.0 / π * sunriseHourAngle φ δ := rfl
@[eemt_bridge] theorem sunriseHour_real (φ δ : ℝ) :
    sunriseHour φ δ = 12 - 12 / π * sunriseHourAngle φ δ := by
  rw [sunriseHour_real']; norm_num
@[eemt_bridge] theorem sunsetHour_real' (φ δ : ℝ) :
    sunsetHour φ δ = 12.0 + 12.0 / π * sunriseHourAngle φ δ := rfl
@[eemt_bridge] theorem sunsetHour_real (φ δ : ℝ) :
    sunsetHour φ δ = 12 + 12 / π * sunriseHourAngle φ δ := by
  rw [sunsetHour_real']; norm_num

@[eemt_bridge] theorem sunriseSunset_real' (φ δ : ℝ) :
    sunriseSunset φ δ = (sunriseHour φ δ, sunsetHour φ δ) := rfl
@[eemt_bridge] theorem sunriseSunset_real (φ δ : ℝ) :
    sunriseSunset φ δ =
      (12 - 12 / π * sunriseHourAngle φ δ, 12 + 12 / π * sunriseHourAngle φ δ) := by
  rw [sunriseSunset_real', sunriseHour_real, sunsetHour_real]

@[eemt_bridge] theorem dayLength_real' (φ δ : ℝ) :
    dayLength φ δ = 24.0 / π * sunriseHourAngle φ δ := rfl
@[eemt_bridge] theorem dayLength_real (φ δ : ℝ) :
    dayLength φ δ = 24 / π * sunriseHourAngle φ δ := by
  rw [dayLength_real']; norm_num

/-! ## Tier-2 forms -/

@[eemt_bridge] theorem spencerGamma_real' (d : ℝ) :
    spencerGamma d = 2.0 * π * (d - 1.0) / 365.0 := rfl
@[eemt_bridge] theorem spencerGamma_real (d : ℝ) : spencerGamma d = 2 * π * (d - 1) / 365 := by
  rw [spencerGamma_real']; norm_num

@[eemt_bridge] theorem spencerDecl1_real (g : ℝ) :
    spencerDecl1 g = 0.006918 - 0.399912 * Real.cos g + 0.070257 * Real.sin g := rfl
@[eemt_bridge] theorem spencerDecl23_real' (g : ℝ) :
    spencerDecl23 g = -(0.006758 * Real.cos (2.0 * g)) + 0.000907 * Real.sin (2.0 * g)
      - 0.002697 * Real.cos (3.0 * g) + 0.00148 * Real.sin (3.0 * g) := rfl
@[eemt_bridge] theorem spencerDecl23_real (g : ℝ) :
    spencerDecl23 g = -(0.006758 * Real.cos (2 * g)) + 0.000907 * Real.sin (2 * g)
      - 0.002697 * Real.cos (3 * g) + 0.00148 * Real.sin (3 * g) := by
  rw [spencerDecl23_real']; norm_num

@[eemt_bridge] theorem declinationSpencer_real' (d : ℝ) :
    declinationSpencer d = spencerDecl1 (spencerGamma d) + spencerDecl23 (spencerGamma d) := rfl
@[eemt_bridge] theorem declinationSpencer_real (d : ℝ) :
    declinationSpencer d =
      let g := 2 * π * (d - 1) / 365
      0.006918 - 0.399912 * Real.cos g + 0.070257 * Real.sin g - 0.006758 * Real.cos (2 * g)
        + 0.000907 * Real.sin (2 * g) - 0.002697 * Real.cos (3 * g)
        + 0.00148 * Real.sin (3 * g) := by
  rw [declinationSpencer_real', spencerDecl1_real, spencerDecl23_real, spencerGamma_real]; ring

@[eemt_bridge] theorem sinDeg_real' (x : ℝ) : sinDeg x = Real.sin (x * π / 180.0) := rfl
@[eemt_bridge] theorem sinDeg_real (x : ℝ) : sinDeg x = Real.sin (x * π / 180) := by
  rw [sinDeg_real']; norm_num

@[eemt_bridge] theorem declinationCooper_real' (n : ℝ) :
    declinationCooper n = 23.45 * sinDeg (360.0 / 365.0 * (284.0 + n)) := rfl
@[eemt_bridge] theorem declinationCooper_real (n : ℝ) :
    declinationCooper n = 23.45 * Real.sin (2 * π * (284 + n) / 365) := by
  have h : (360.0 / 365.0 * (284.0 + n) : ℝ) * π / 180 = 2 * π * (284 + n) / 365 := by
    norm_num; ring
  rw [declinationCooper_real', sinDeg_real, h]

@[eemt_bridge] theorem eccentricitySpencer_real' (g : ℝ) :
    eccentricitySpencer g = 1.000110 + 0.034221 * Real.cos g + 0.001280 * Real.sin g
      + 0.000719 * Real.cos (2.0 * g) + 0.000077 * Real.sin (2.0 * g) := rfl
@[eemt_bridge] theorem eccentricitySpencer_real (g : ℝ) :
    eccentricitySpencer g = 1.000110 + 0.034221 * Real.cos g + 0.001280 * Real.sin g
      + 0.000719 * Real.cos (2 * g) + 0.000077 * Real.sin (2 * g) := by
  rw [eccentricitySpencer_real']; norm_num

@[eemt_bridge] theorem inverseSquareIrradiance_real' (Sc r0 r : ℝ) :
    inverseSquareIrradiance Sc r0 r = Sc * ((r0 / r) * (r0 / r)) := rfl
@[eemt_bridge] theorem inverseSquareIrradiance_real (Sc r0 r : ℝ) :
    inverseSquareIrradiance Sc r0 r = Sc * (r0 / r) ^ 2 := by
  rw [inverseSquareIrradiance_real']; ring

@[eemt_bridge] theorem wrapTwoPi_real' (a : ℝ) :
    wrapTwoPi a = if a < 0.0 then a + 2.0 * π else a := rfl
@[eemt_bridge] theorem wrapTwoPi_real (a : ℝ) : wrapTwoPi a = if a < 0 then a + 2 * π else a := by
  rw [wrapTwoPi_real']; norm_num

@[eemt_bridge] theorem azimuthAtan2Raw_real (φ δ T : ℝ) :
    azimuthAtan2Raw φ δ T =
      atan2R (Real.sin T) (Real.cos T * Real.sin φ - Real.tan δ * Real.cos φ) := rfl

@[eemt_bridge] theorem azimuthAtan2_real' (φ δ T : ℝ) :
    azimuthAtan2 φ δ T = wrapTwoPi (azimuthAtan2Raw φ δ T) := rfl
@[eemt_bridge] theorem azimuthAtan2_real (φ δ T : ℝ) :
    azimuthAtan2 φ δ T =
      let a := atan2R (Real.sin T) (Real.cos T * Real.sin φ - Real.tan δ * Real.cos φ)
      if a < 0 then a + 2 * π else a := by
  rw [azimuthAtan2_real', wrapTwoPi_real, azimuthAtan2Raw_real]

@[eemt_bridge] theorem localSolarTimeSimple_real' (tc lam z : ℝ) :
    localSolarTimeSimple tc lam z = tc + lam / 15.0 - z := rfl
@[eemt_bridge] theorem localSolarTimeSimple_real (tc lam z : ℝ) :
    localSolarTimeSimple tc lam z = tc + lam / 15 - z := by
  rw [localSolarTimeSimple_real']; norm_num

@[eemt_bridge] theorem civilToSolarHourAngle_real' (Tc E z lam : ℝ) :
    civilToSolarHourAngle Tc E z lam = Tc - π / 12.0 * (E + z - lam / 15.0) := rfl
@[eemt_bridge] theorem civilToSolarHourAngle_real (Tc E z lam : ℝ) :
    civilToSolarHourAngle Tc E z lam = Tc - π / 12 * (E + z - lam / 15) := by
  rw [civilToSolarHourAngle_real']; norm_num

@[eemt_bridge] theorem nbSampleStep_real' (φ δ acc t : ℝ) :
    nbSampleStep φ δ acc t =
      if 0.0 < sinSolarAltitude φ δ (hourAngle t) then acc + 0.5 else acc := rfl
@[eemt_bridge] theorem nbSampleStep_real (φ δ acc t : ℝ) :
    nbSampleStep φ δ acc t =
      if 0 < sinSolarAltitude φ δ (hourAngle t) then acc + 1 / 2 else acc := by
  rw [nbSampleStep_real']; norm_num

@[eemt_bridge] theorem dayLengthNbSampled_real' (φ δ : ℝ) :
    dayLengthNbSampled φ δ = (nbSampleHours : List ℝ).foldl (nbSampleStep φ δ) 0.0 := rfl
@[eemt_bridge] theorem dayLengthNbSampled_real (φ δ : ℝ) :
    dayLengthNbSampled φ δ = (nbSampleHours : List ℝ).foldl (nbSampleStep φ δ) 0 := by
  rw [dayLengthNbSampled_real']; norm_num

end EEMT.Solar

namespace EEMT

/-! ## The sign-convention map (`solar.sign_convention_grass`, kernel `EEMT.AstroAngles.toGrass`) -/

@[eemt_bridge] theorem AstroAngles.toGrass_real' (a : AstroAngles ℝ) :
    a.toGrass = ⟨-a.lat, -a.decl⟩ := rfl
@[eemt_bridge] theorem AstroAngles.toGrass_real (φ δ : ℝ) :
    (AstroAngles.toGrass ⟨φ, δ⟩ : GrassAngles ℝ) = ⟨-φ, -δ⟩ := rfl

end EEMT

namespace EEMT.Solar.Legacy
open Real

/-! ## Legacy kernels (`EEMTKernel.Solar.Legacy`) -/

@[eemt_bridge] theorem Rsun.declination_real' (d : ℝ) :
    Rsun.declination d = arcsin (clampUnit (0.3978 * Real.sin (declinationArg (dayAngle d)))) :=
  rfl
@[eemt_bridge] theorem Rsun.solarAzimuth_real' (φ δ T : ℝ) :
    Rsun.solarAzimuth φ δ T = azimuthFromVector (sunDirX δ T) (sunDirY φ δ T) := rfl
@[eemt_bridge] theorem Grass.sunAzimuthAngle_real' (A : ℝ) :
    Grass.sunAzimuthAngle A = if A < 0.5 * π then 0.5 * π - A else 2.5 * π - A := rfl
@[eemt_bridge] theorem Grass.sunAzimuthAngle_real (A : ℝ) :
    Grass.sunAzimuthAngle A = if A < π / 2 then π / 2 - A else 5 / 2 * π - A := by
  rw [Grass.sunAzimuthAngle_real']
  have h1 : (0.5 : ℝ) * π = π / 2 := by ring
  have h2 : (2.5 : ℝ) * π = 5 / 2 * π := by norm_num
  rw [h1, h2]
@[eemt_bridge] theorem Grass.timeAngleDeg_real' (t : ℝ) :
    Grass.timeAngleDeg t =
      if (t - 12.0) * 15.0 < 0.0 then (t - 12.0) * 15.0 + 360.0 else (t - 12.0) * 15.0 := rfl
@[eemt_bridge] theorem Grass.timeAngleDeg_real (t : ℝ) :
    Grass.timeAngleDeg t = if (t - 12) * 15 < 0 then (t - 12) * 15 + 360 else (t - 12) * 15 := by
  rw [Grass.timeAngleDeg_real']; norm_num
@[eemt_bridge] theorem Grass.timeAngleMode1_real' (t : ℝ) :
    Grass.timeAngleMode1 t = π * Grass.timeAngleDeg t / 180.0 := rfl
@[eemt_bridge] theorem Grass.timeAngleMode1_real (t : ℝ) :
    Grass.timeAngleMode1 t = π * Grass.timeAngleDeg t / 180 := by
  rw [Grass.timeAngleMode1_real']; norm_num
@[eemt_bridge] theorem Docs.declinationCooperRadians_real' (n : ℝ) :
    Docs.declinationCooperRadians n = 23.45 * Real.sin (360.0 / 365.0 * (284.0 + n)) := rfl
@[eemt_bridge] theorem Docs.declinationCooperRadians_real (n : ℝ) :
    Docs.declinationCooperRadians n = 23.45 * Real.sin (360 / 365 * (284 + n)) := by
  rw [Docs.declinationCooperRadians_real']; norm_num
@[eemt_bridge] theorem Rsun.sunriseSunsetDeg_real' (pom : ℝ) :
    Rsun.sunriseSunsetDeg pom = ((90.0 - arccos pom * (180.0 / π)) / 15.0 + 6.0,
      (arccos pom * (180.0 / π) - 90.0) / 15.0 + 18.0) := rfl
@[eemt_bridge] theorem Rsun.sunriseSunsetDeg_real (pom : ℝ) :
    Rsun.sunriseSunsetDeg pom = ((90 - arccos pom * (180 / π)) / 15 + 6,
      (arccos pom * (180 / π) - 90) / 15 + 18) := by
  rw [Rsun.sunriseSunsetDeg_real']; norm_num
@[eemt_bridge] theorem Rsun.sunriseSunsetPom_real' (pom : ℝ) :
    Rsun.sunriseSunsetPom pom = if |pom| ≤ 1.0 then Rsun.sunriseSunsetDeg pom
      else if pom < 0.0 then (0.0, 24.0) else (12.0, 12.0) := rfl
@[eemt_bridge] theorem Rsun.sunriseSunsetPom_real (pom : ℝ) :
    Rsun.sunriseSunsetPom pom = if |pom| ≤ 1 then Rsun.sunriseSunsetDeg pom
      else if pom < 0 then (0, 24) else (12, 12) := by
  rw [Rsun.sunriseSunsetPom_real']; norm_num
@[eemt_bridge] theorem Rsun.sunriseSunset_real' (φ δ : ℝ) :
    Rsun.sunriseSunset φ δ = if |lumC31 φ δ| < 0.0001 then
      (if 0.0 < lumC33 φ δ then (0.0, 24.0) else (12.0, 12.0))
      else Rsun.sunriseSunsetPom (sunriseArg φ δ) := rfl
@[eemt_bridge] theorem Rsun.sunriseSunset_real (φ δ : ℝ) :
    Rsun.sunriseSunset φ δ = if |lumC31 φ δ| < 0.0001 then
      (if 0 < lumC33 φ δ then (0, 24) else (12, 12))
      else Rsun.sunriseSunsetPom (sunriseArg φ δ) := by
  rw [Rsun.sunriseSunset_real']; norm_num

end EEMT.Solar.Legacy
