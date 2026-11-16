-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Radiation kernels (family `radiation`)

Registry rows: `equations/registry.toml`, family `radiation`. The clear-sky model is the ESRA
model as printed by Hofierka & Suri 2002 (H&S, Proc. Open source GIS - GRASS users conference,
Trento) and as implemented by GRASS r.sun 8.5.0 (`raster/r.sun/rsunlib.c`, `main.c`). Each kernel
keeps the expression tree of `rsun/rsun-core/src/radiation.rs` (the GRASS port) where one exists,
so that its Float evaluation is the value a faithful port computes.

Angles are radians. Irradiances are W m⁻². Azimuths and aspects are compass angles (0 = North,
clockwise; SDR-021 A, SDR-026 A) unless a kernel says otherwise.
-/
namespace EEMT.Radiation
variable {α : Type} [Elem α]

/-! ## Beam: refraction, air mass, Rayleigh, transmittance -/

/-- `radiation.refraction_correction` (H&S Eq. 6; rsunlib.c:440-442): refraction correction of
the solar altitude `h` (rad), `0.061359 (0.1594 + 1.123 h + 0.065656 h²) / (1 + 28.9344 h +
277.3971 h²)` in Horner form. -/
def refractionCorrection (h : α) : α :=
  0.061359 * (0.1594 + h * (1.123 + 0.065656 * h)) / (1.0 + h * (28.9344 + 277.3971 * h))

/-- `radiation.refracted_altitude` (rsunlib.c:443): `h + Δh`. -/
def refractedAltitude (h : α) : α := h + refractionCorrection h

/-- `radiation.pressure_correction` (H&S Eq. 7; rsunlib.c:439): `p/p₀ = exp(-z/8434.5)`, `z` in m. -/
def pressureCorrection (z : α) : α := Elem.exp (-z / 8434.5)

/-- `radiation.optical_air_mass` (Kasten & Young 1989 via H&S Eq. 5; rsunlib.c:444-446):
`m = (p/p₀) / (sin h_ref + 0.50572 (h_ref·180/π + 6.07995)^(-1.6364))`. -/
def opticalAirMass (h z : α) : α :=
  pressureCorrection z / (Elem.sin (refractedAltitude h) +
    0.50572 * Elem.rpow (refractedAltitude h * (180.0 / Elem.pi) + 6.07995) (-1.6364))

/-- Rayleigh optical thickness, branch `m ≤ 20` (H&S Eq. 8; rsunlib.c:448-453). -/
def rayleighLow (m : α) : α :=
  1.0 / (6.6296 + m * (1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013))))

/-- Rayleigh optical thickness, branch `m > 20` (H&S Eq. 9; rsunlib.c:454-458). -/
def rayleighHigh (m : α) : α := 1.0 / (10.4 + 0.718 * m)

/-- `radiation.rayleigh_optical_thickness` (Kasten 1996 via H&S Eq. 8-9): two branches, split at
`m = 20` exactly as GRASS and rsun (`m ≤ 20` takes the polynomial). Discontinuous at 20. -/
def rayleigh (m : α) : α := if m ≤ 20.0 then rayleighLow m else rayleighHigh m

/-- `radiation.beam_transmittance` (H&S Eq. 4; rsunlib.c:447,461):
`τ_b = exp(-0.8662 T_LK m δ_R(m))`, association as rsun: `(-δ_R · m) · (0.8662 T_LK)`. -/
def beamTransmittance (linke m : α) : α := Elem.exp (-(rayleigh m) * m * (0.8662 * linke))

/-- `radiation.beam_normal` (H&S Eq. 4): `B_0c = G_0 τ_b`. -/
def beamNormal (g0 tau : α) : α := g0 * tau

/-- `radiation.beam_horizontal` (H&S Eq. 10): `B_hc = B_0c sin h_0`. -/
def beamHorizontal (b0c h : α) : α := b0c * Elem.sin h

/-- `radiation.beam_tilted` (H&S Eq. 11-12; rsun `brad`, radiation.rs:29-31,67):
`B_ic = B_hc s₀ / sin h₀` when `s₀ > 0` and `h₀ > 0`, else 0 (`s₀ = sin δ_exp`). -/
def beamTilted (bhc s0 h : α) : α :=
  if s0 ≤ 0.0 then 0.0 else if h ≤ 0.0 then 0.0 else bhc * s0 / Elem.sin h

/-! ## Diffuse on the horizontal -/

/-- `radiation.diffuse_transmission` (H&S Eq. 22): `Tn = -0.015843 + 0.030543 T + 0.0003797 T²`. -/
def diffuseTransmission (linke : α) : α := -0.015843 + linke * (0.030543 + 0.0003797 * linke)

/-- `radiation.diffuse_coeff_a1_raw` (H&S Eq. 24): `A₁' = 0.26463 - 0.061581 T + 0.0031408 T²`. -/
def diffuseA1Raw (linke : α) : α := 0.26463 + linke * (-0.061581 + 0.0031408 * linke)

/-- `radiation.diffuse_coeff_a1` (H&S Eq. 24; rsunlib.c:535-538): `A₁ = 0.0022/Tn` when
`A₁' Tn < 0.0022`, else `A₁'`. -/
def diffuseA1 (linke : α) : α :=
  if diffuseA1Raw linke * diffuseTransmission linke < 0.0022 then 0.0022 / diffuseTransmission linke
  else diffuseA1Raw linke

/-- `radiation.diffuse_coeff_a2` (H&S Eq. 24): `A₂ = 2.04020 + 0.018945 T - 0.011161 T²`. -/
def diffuseA2 (linke : α) : α := 2.04020 + linke * (0.018945 - 0.011161 * linke)

/-- `radiation.diffuse_coeff_a3` (H&S Eq. 24): `A₃ = -1.3025 + 0.039231 T + 0.0085079 T²`. -/
def diffuseA3 (linke : α) : α := -1.3025 + linke * (0.039231 + 0.0085079 * linke)

/-- `radiation.diffuse_altitude_function` (H&S Eq. 23): `F_d = A₁ + A₂ sin h₀ + A₃ sin² h₀`. -/
def diffuseAltitudeFn (linke h : α) : α :=
  diffuseA1 linke + diffuseA2 linke * Elem.sin h + diffuseA3 linke * Elem.sin h * Elem.sin h

/-- `radiation.diffuse_horizontal` (H&S Eq. 21; rsunlib.c:544): `D_hc = G₀ Tn F_d`, association
as rsun: `(G₀ F_d) Tn`. -/
def diffuseHorizontal (g0 linke h : α) : α :=
  g0 * diffuseAltitudeFn linke h * diffuseTransmission linke

/-- `radiation.global_horizontal` (rsunlib.c:545): `G_hc = B_hc + D_hc` (SDR-031 A: the caller
passes `B_hc = 0` on self-shaded or cast-shadowed samples). -/
def globalHorizontal (bhc dhc : α) : α := bhc + dhc

/-- `radiation.beam_clearness` (rsunlib.c:547): `K_b = B_hc / (G₀ sin h₀)`. -/
def beamClearness (bhc g0 h : α) : α := bhc / (g0 * Elem.sin h)

/-! ## Diffuse and reflected on an inclined surface (Muneer model, H&S Eq. 25-36) -/

/-- `radiation.sky_view_fraction`: `r_i = (1 + cos γ)/2`. -/
def skyViewFraction (γ : α) : α := (1.0 + Elem.cos γ) / 2.0

/-- `radiation.ground_view_fraction`: `r_g = (1 - cos γ)/2`. -/
def groundViewFraction (γ : α) : α := (1.0 - Elem.cos γ) / 2.0

/-- `radiation.diffuse_slope_function` (H&S Eq. 29, bracketed factor): `f = sin γ - γ cos γ - π sin²(γ/2)`. -/
def diffuseSlopeFn (γ : α) : α :=
  Elem.sin γ - γ * Elem.cos γ - Elem.pi * Elem.sin (0.5 * γ) * Elem.sin (0.5 * γ)

/-- `radiation.diffuse_n_term`, sunlit spelling (rsunlib.c:562): `0.00263 - K_b (0.712 + 0.6883 K_b)`. -/
def diffuseNSunlit (kb : α) : α := 0.00263 - kb * (0.712 + 0.6883 * kb)

/-- `radiation.diffuse_n_term`, low-sun spelling (rsunlib.c:567): `0.00263 - 0.712 K_b - 0.6883 K_b²`. -/
def diffuseNLowSun (kb : α) : α := 0.00263 - 0.712 * kb - 0.6883 * kb * kb

/-- `radiation.diffuse_n_term`, shadowed surfaces (rsunlib.c:560): `N = 0.252271`. -/
def diffuseNShadow : α := 0.252271

/-- `radiation.diffuse_sky_function` (H&S Eq. 29): `F = r_i + f N`, association as rsun:
`N f + r_i`. -/
def diffuseSkyFn (γ n : α) : α := n * diffuseSlopeFn γ + skyViewFraction γ

/-- `radiation.sun_surface_azimuth_difference` (rsunlib.c:549-555): `A₀ - A_N` wrapped to
`[-π, π]`. -/
def sunSurfaceAzimuthDiff (a0 an : α) : α :=
  if Elem.pi < a0 - an then a0 - an - 2.0 * Elem.pi
  else if a0 - an < -Elem.pi then a0 - an + 2.0 * Elem.pi else a0 - an

/-- `radiation.diffuse_tilted_sunlit` (H&S Eq. 25; rsunlib.c:561-565,571), `h₀ ≥ 0.1`:
`D_ic = D_hc (F (1 - K_b) + K_b s₀ / sin h₀)`. -/
def diffuseTiltedSunlit (dhc γ kb s0 h : α) : α :=
  dhc * (diffuseSkyFn γ (diffuseNSunlit kb) * (1.0 - kb) + kb * s0 / Elem.sin h)

/-- `radiation.diffuse_tilted_low_sun` (H&S Eq. 26; rsunlib.c:566-571), `h₀ < 0.1`:
`D_ic = D_hc (F (1 - K_b) + K_b sin γ cos A_LN / (0.1 - 0.008 h₀))`. -/
def diffuseTiltedLowSun (dhc γ kb aln h : α) : α :=
  dhc * (diffuseSkyFn γ (diffuseNLowSun kb) * (1.0 - kb) +
    kb * Elem.sin γ * Elem.cos aln / (0.1 - 0.008 * h))

/-- `radiation.diffuse_tilted_shadow` (H&S Eq. 28-30; rsunlib.c:559-560,571):
`D_ic = D_hc (r_i + 0.252271 f)`. -/
def diffuseTiltedShadow (dhc γ : α) : α :=
  dhc * (skyViewFraction γ + diffuseSlopeFn γ * 0.252271)

/-- `radiation.reflected_tilted` (H&S Eq. 34-36; rsunlib.c:573): `R_i = ρ_g G_h (1 - cos γ)/2`
(SDR-031 A: `G_h` carries the gated beam). -/
def reflectedTilted (rho ghc γ : α) : α := rho * ghc * (1.0 - Elem.cos γ) / 2.0

/-- `radiation.global_tilted` (main.c:2002-2004): `G_ic = B_ic + D_ic + R_i`. -/
def globalTilted (b d r : α) : α := b + d + r

/-! ## Incidence (Jenco transform and the canonical compass-frame form, SDR-021 A) -/

/-- `radiation.jenco_equivalent_latitude`: `sin φ' = sin φ cos γ + cos φ sin γ cos A_N`
(astronomical latitude, compass aspect). -/
def jencoSinLat (φ γ an : α) : α := Elem.sin φ * Elem.cos γ + Elem.cos φ * Elem.sin γ * Elem.cos an

/-- `radiation.jenco_pq`, `p = sin γ sin A_N` (East component of the rotated normal). -/
def jencoP (γ an : α) : α := Elem.sin γ * Elem.sin an

/-- `radiation.jenco_pq`, `q = cos φ cos γ - sin φ sin γ cos A_N`. -/
def jencoQ (φ γ an : α) : α := Elem.cos φ * Elem.cos γ - Elem.sin φ * Elem.sin γ * Elem.cos an

/-- `radiation.jenco_pq`: the pair `(p, q)`. -/
def jencoPQ (φ γ an : α) : α × α := (jencoP γ an, jencoQ φ γ an)

/-- `radiation.jenco_relative_longitude`: `λ' = atan2(p, q)`. -/
def jencoLambda (p q : α) : α := Elem.atan2 p q

/-- `radiation.jenco_relative_longitude_grass` (main.c:1945-1957): `arctan(p/q)` with the
12-hour shift (`shouldBeBestAM = 0 < A_N ≤ π`, `isBestAM = p/q > 0`); `q = 0` gives `π/2`. -/
def jencoLambdaGrass (p q an : α) : α :=
  if q < 0.0 ∨ 0.0 < q then
    (if 0.0 < an ∧ an ≤ Elem.pi then
      (if 0.0 < p / q then Elem.atan (p / q) else Elem.atan (p / q) - Elem.pi)
    else
      (if 0.0 < p / q then Elem.atan (p / q) - Elem.pi else Elem.atan (p / q)))
  else (if 0.0 < an ∧ an ≤ Elem.pi then Elem.pi / 2.0 else Elem.pi / 2.0 - Elem.pi)

/-- `radiation.cos_incidence` (SDR-021 A): `sin δ_exp = sin φ' sin δ + cos δ (q cos T - p sin T)`,
the dot product of the compass-frame surface normal and the sun vector; no inverse trig, no
branch. `φ` latitude, `δ` declination (astronomical signs), `T` hour angle, `γ` slope, `A_N`
compass aspect. -/
def cosIncidence (φ δ T γ an : α) : α :=
  jencoSinLat φ γ an * Elem.sin δ +
    Elem.cos δ * (jencoQ φ γ an * Elem.cos T - jencoP γ an * Elem.sin T)

/-- `radiation.cos_incidence_jenco` (H&S Eq. 16-18 form): `cos φ' cos δ cos(T + λ') + sin φ' sin δ`. -/
def cosIncidenceJenco (δ T φl lam : α) : α :=
  Elem.cos φl * Elem.cos δ * Elem.cos (T + lam) + Elem.sin φl * Elem.sin δ

/-- `radiation.cos_incidence_horizon_form` (documented form):
`cos θ_i = cos β cos Z + sin β sin Z cos(φ_s - φ_n)`. -/
def cosIncidenceHorizon (β Z φs φn : α) : α :=
  Elem.cos β * Elem.cos Z + Elem.sin β * Elem.sin Z * Elem.cos (φs - φn)

/-- `radiation.incidence_angle_output` (main.c:1970-1981), lit branch `s > 0`:
`θ = (180/π) asin s` in degrees (the caller writes NULL when `s ≤ 0`). -/
def incidenceAngleDeg (s : α) : α := 180.0 / Elem.pi * Elem.asin s

/-! ## Horizontal-surface branch -/

/-- `radiation.horizontal_branch_predicate`, canonical (SDR-021 A: "flat flagged by slope = 0,
not by" the aspect): 1 when the slope is 0, else 0. -/
def flatSlope (γ : α) : α := if γ < 0.0 ∨ 0.0 < γ then 0.0 else 1.0

/-- The GRASS predicate (main.c:1856-1861; rsunlib.c:462,546), for comparison: 1 when the
aspect cell is 0 (UNDEF) or the slope is 0, else 0. GRASS is the reference r.sun, not legacy
code of this repository; the rsun predicate is `Legacy.rsunFlat`. -/
def grassFlat (acell γ : α) : α :=
  if acell < 0.0 ∨ 0.0 < acell then flatSlope γ else 1.0

/-- GRASS beam with the horizontal branch: 0 unless `s₀ > 0` and `h₀ > 0`; then `B_hc` on a
"flat" cell, `B_hc s₀ / sin h₀` otherwise (rsunlib.c:462-465). -/
def grassBeam (acell γ bhc s0 h : α) : α :=
  if s0 ≤ 0.0 ∨ h ≤ 0.0 then 0.0
  else if 0.5 < grassFlat acell γ then bhc else bhc * s0 / Elem.sin h

/-- GRASS reflected term with the horizontal branch: 0 on a "flat" cell (rsunlib.c:546-547). -/
def grassReflected (acell γ rho ghc : α) : α :=
  if 0.5 < grassFlat acell γ then 0.0 else reflectedTilted rho ghc γ

/-! ## Documented and notebook forms -/

/-- `radiation.slope_flat_ratio`: `I_slope / I_flat`. -/
def slopeFlatRatio (islope iflat : α) : α := islope / iflat

/-- `radiation.linke_turbidity_definition` (recalled): `T_L = δ_atm / δ_clean`. -/
def linkeTurbidity (datm dclean : α) : α := datm / dclean

/-- Default Linke turbidity factor, 1.9 (SDR-069 A). -/
def defaultLinke : α := 1.9

/-- `radiation.nb_slope_radiation_factor` in the compass frame (SDR-026 A): with solar altitude `h`,
slope `β`, compass aspect `a` and compass solar azimuth `A_N`,
`max(0, sin h cos β + cos h sin β cos(A_N - a)) / sin h` for `h > 0`, else 0. -/
def nbSlopeFactor (h β a an : α) : α :=
  if 0.0 < h then
    (if Elem.sin h * Elem.cos β + Elem.cos h * Elem.sin β * Elem.cos (an - a) < 0.0 then 0.0
     else (Elem.sin h * Elem.cos β + Elem.cos h * Elem.sin β * Elem.cos (an - a)) / Elem.sin h)
  else 0.0

/-- `radiation.doc_reflected_terrain` (documented, docs/algorithms/solar-radiation.md:89; no
source): `I_refl = ρ (I_direct + I_diffuse) F_terrain`. Not the r.sun term
(`reflectedTilted`, which takes the horizontal global irradiance). -/
def docReflectedTerrain (rho idir idiff fterr : α) : α := rho * (idir + idiff) * fterr

/-- `radiation.doc_diffuse_sky_view` (documented, docs/algorithms/solar-radiation.md:69-83; not the
r.sun model, SDR-032 A): `I_diffuse = I₀ τ_d F_sky`. The sky-view factor
`F_sky = (1/2π) ∫ cos² H(φ) dφ` is an input here; its integral definition over ℝ is
`EEMT.Radiation.skyViewFactor` (EEMTVerify). -/
def docDiffuseSkyView (i0 taud fsky : α) : α := i0 * taud * fsky

/-- `radiation.linke_turbidity_estimate` (documented, unsourced; SDR-024 A removes it or labels
it illustrative): base 2 / 3 / 4 by `|φ|` in degrees, `- 0.5 z_km`, seasonal factor
`1 + 0.3 sin(2π (month - 3)/12)`, clipped to `[1, 8]`. -/
def linkeEstimateRaw (latDeg zkm month : α) : α :=
  ((if 60.0 < Elem.abs latDeg then 2.0 else if 35.0 < Elem.abs latDeg then 3.0 else 4.0)
    - 0.5 * zkm) * (1.0 + 0.3 * Elem.sin (2.0 * Elem.pi * (month - 3.0) / 12.0))

/-- `radiation.linke_turbidity_estimate`: `linkeEstimateRaw` clipped to `[1, 8]`. -/
def linkeEstimate (latDeg zkm month : α) : α :=
  if linkeEstimateRaw latDeg zkm month < 1.0 then 1.0
  else if 8.0 < linkeEstimateRaw latDeg zkm month then 8.0 else linkeEstimateRaw latDeg zkm month

/-- `radiation.qc_annual_range` (a QC convention, docs/algorithms/solar-radiation.md:317-332, not a
model equation): 1 when `1000 < H < 9000` MJ m⁻² yr⁻¹, else 0. -/
def qcAnnualInRange (h : α) : α := if 1000.0 < h ∧ h < 9000.0 then 1.0 else 0.0

end EEMT.Radiation
