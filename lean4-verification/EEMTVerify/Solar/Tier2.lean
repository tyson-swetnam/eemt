-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Orbit
import EEMTVerify.Solar.Azimuth
import EEMTVerify.Solar.Sunrise
/-!
# Tier-2 solar forms: documented or notebook formulas that no pipeline runs

Rows `solar.declination_spencer`, `solar.declination_cooper`, `solar.eccentricity_spencer`,
`solar.distance_ratio`, `solar.zenith`, `solar.azimuth_atan2`, `solar.local_solar_time_simple`,
`solar.day_length_nb_sampled` (SDR-019, SDR-020, SDR-026, SDR-028, SDR-029; all approved A).

The SDR-020 divergence of the docs pseudo-code (degrees passed to a radian sine,
docs/algorithms/solar-radiation.md:146) is `docs_declinationCooper_divergence`.
-/
namespace EEMT.Solar
open Real

/-! ## `solar.declination_spencer` -/

/-- B: `|δ_S| ≤ 0.488929`, the sum of the absolute coefficients. -/
theorem declinationSpencer_abs_le (d : ℝ) : |declinationSpencer d| ≤ 0.488929 := by
  rw [declinationSpencer_real', spencerDecl1_real, spencerDecl23_real]
  have := neg_one_le_cos (spencerGamma d); have := cos_le_one (spencerGamma d)
  have := neg_one_le_sin (spencerGamma d); have := sin_le_one (spencerGamma d)
  have := neg_one_le_cos (2 * spencerGamma d); have := cos_le_one (2 * spencerGamma d)
  have := neg_one_le_sin (2 * spencerGamma d); have := sin_le_one (2 * spencerGamma d)
  have := neg_one_le_cos (3 * spencerGamma d); have := cos_le_one (3 * spencerGamma d)
  have := neg_one_le_sin (3 * spencerGamma d); have := sin_le_one (3 * spencerGamma d)
  rw [abs_le]
  constructor <;> linarith

/-- At `d = 92.25` the fractional year is `π/2` and the series is exactly `0.082453`. -/
theorem declinationSpencer_9225 : declinationSpencer (92.25 : ℝ) = 0.082453 := by
  have hg : spencerGamma (92.25 : ℝ) = π / 2 := by rw [spencerGamma_real]; ring
  rw [declinationSpencer_real', spencerDecl1_real, spencerDecl23_real, hg,
    show 2 * (π / 2) = π by ring, show 3 * (π / 2) = π / 2 + π by ring, cos_add_pi, sin_add_pi,
    cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi]
  norm_num

/-- The r.sun declination at `j = 92.25` exceeds `0.0874` rad. -/
theorem declination_9225_gt : 0.0874 < declination (dayAngle (92.25 : ℝ)) := by
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hj : dayAngle (92.25 : ℝ) = 738 / 1461 * π := by rw [dayAngle_real]; ring
  have e := declinationArg_real (dayAngle (92.25 : ℝ))
  have hsin1 : 0.999 ≤ Real.sin (dayAngle (92.25 : ℝ) - 0.0489) := by
    rw [← cos_pi_div_two_sub]
    have hc := one_sub_sq_div_two_le_cos (x := π / 2 - (dayAngle (92.25 : ℝ) - 0.0489))
    have hy0 : 0 ≤ π / 2 - (dayAngle (92.25 : ℝ) - 0.0489) := by linarith
    have hy1 : π / 2 - (dayAngle (92.25 : ℝ) - 0.0489) ≤ 0.04 := by linarith
    nlinarith [mul_le_mul hy1 hy1 hy0 (by norm_num : (0 : ℝ) ≤ 0.04)]
  have hs1 := sin_le_one (dayAngle (92.25 : ℝ) - 0.0489)
  have hin0 : 0.222 ≤ declinationArg (dayAngle (92.25 : ℝ)) := by rw [e]; linarith
  have hin1 : declinationArg (dayAngle (92.25 : ℝ)) ≤ 0.23 := by rw [e]; linarith
  have hsin2 : 0.2199 ≤ Real.sin (declinationArg (dayAngle (92.25 : ℝ))) := by
    have h := Real.sin_ge_sub_cube (x := declinationArg (dayAngle (92.25 : ℝ))) (by linarith)
    have h3 := pow_le_pow_left₀ (by linarith) hin1 3
    norm_num at h3
    linarith
  have hle := sin_le_one (declinationArg (dayAngle (92.25 : ℝ)))
  rw [declination_real']
  calc (0.0874 : ℝ) < 0.3978 * Real.sin (declinationArg (dayAngle (92.25 : ℝ))) := by linarith
    _ ≤ arcsin (0.3978 * Real.sin (declinationArg (dayAngle (92.25 : ℝ)))) :=
        le_arcsin_self (by linarith) (by linarith)

/-- X (restated witness): the Spencer series is a different function from the r.sun
declination: at `d = 92.25` (`Γ = π/2`) it is `0.082453` rad while the r.sun form exceeds
`0.0874` rad. -/
theorem declinationSpencer_lt_rsun : declinationSpencer (92.25 : ℝ) < declination (dayAngle 92.25) := by
  rw [declinationSpencer_9225]
  linarith [declination_9225_gt]

/-! ## `solar.declination_cooper` -/

/-- B: `|δ_C| ≤ 23.45` degrees. -/
theorem declinationCooper_abs_le (n : ℝ) : |declinationCooper n| ≤ 23.45 := by
  rw [declinationCooper_real, abs_le]
  have := neg_one_le_sin (2 * π * (284 + n) / 365)
  have := sin_le_one (2 * π * (284 + n) / 365)
  constructor <;> linarith

/-- E: the two printed forms agree, `sin(2π(284 + n)/365) = sin(2π(n - 81)/365)`. -/
theorem declinationCooper_alt_form (n : ℝ) :
    declinationCooper n = 23.45 * Real.sin (2 * π * (n - 81) / 365) := by
  rw [declinationCooper_real, show 2 * π * (284 + n) / 365 = 2 * π * (n - 81) / 365 + 2 * π by
    ring, sin_add_two_pi]

/-- L: zero on the form's equinox day 81. -/
theorem declinationCooper_81 : declinationCooper (81 : ℝ) = 0 := by
  rw [declinationCooper_real, show (2 : ℝ) * π * (284 + 81) / 365 = 2 * π by ring, sin_two_pi,
    mul_zero]

/-- X (SDR-020 divergence): the docs pseudo-code feeds the degree argument to a radian sine; on
day 81 it gives `23.45 sin(360 rad) > 0` where the formula gives 0. -/
@[eemt_divergence] theorem docs_declinationCooper_divergence :
    0 < Legacy.Docs.declinationCooperRadians (81 : ℝ) ∧ declinationCooper (81 : ℝ) = 0 := by
  refine ⟨?_, declinationCooper_81⟩
  rw [Legacy.Docs.declinationCooperRadians_real,
    show (360 : ℝ) / 365 * (284 + 81) = (360 - 114 * π) + ((57 : ℕ) : ℝ) * (2 * π) by
      push_cast; ring, sin_add_nat_mul_two_pi]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-! ## `solar.eccentricity_spencer` -/

/-- B: `0.963813 ≤ E₀ ≤ 1.036407` (constant term ∓ the sum of the absolute coefficients). -/
theorem eccentricitySpencer_bounds (g : ℝ) :
    0.963813 ≤ eccentricitySpencer g ∧ eccentricitySpencer g ≤ 1.036407 := by
  rw [eccentricitySpencer_real]
  have := neg_one_le_cos g; have := cos_le_one g
  have := neg_one_le_sin g; have := sin_le_one g
  have := neg_one_le_cos (2 * g); have := cos_le_one (2 * g)
  have := neg_one_le_sin (2 * g); have := sin_le_one (2 * g)
  constructor <;> linarith

/-! ## `solar.distance_ratio` -/

/-- W: for `r ≠ 0` the kernel times `r²` is `S_c r₀²` (a true division). -/
theorem inverseSquareIrradiance_mul_sq {r : ℝ} (hr : r ≠ 0) (Sc r0 : ℝ) :
    inverseSquareIrradiance Sc r0 r * r ^ 2 = Sc * r0 ^ 2 := by
  rw [inverseSquareIrradiance_real']
  field_simp

/-- The inverse-square law as a quantity: an irradiance times the square of a length ratio. -/
noncomputable def inverseSquareQ (Sc : Units.Qty Units.Dim.energyFlux)
    (r0 r : Units.Qty Units.Dim.length) : Units.Qty Units.Dim.energyFlux :=
  Units.Qty.cast (Sc * ((r0 / r) * (r0 / r)))

/-- U: `(W m⁻²) · (m/m)² → W m⁻²`. -/
@[eemt_unit_bridge] theorem inverseSquareIrradiance_units (Sc r0 r : ℝ) :
    (inverseSquareQ (Units.Qty.of Sc Units.wPerM2) (Units.Qty.of r0 Units.meter)
        (Units.Qty.of r Units.meter)).valIn Units.wPerM2 = inverseSquareIrradiance Sc r0 r := by
  simp only [inverseSquareQ, Units.Qty.cast, Units.Qty.valIn, Units.Qty.mul_si, Units.Qty.div_si,
    Units.Qty.of_si, Units.wPerM2, Units.watt, Units.meter, Units.Unit.div_factor,
    Units.Unit.mul_factor, inverseSquareIrradiance_real']
  ring

/-- E: first-order link to `solar.eccentricity_factor`: with `e = 0.01672` (`r₀/r = (1 + e c) /
(1 - e²)` on a Kepler orbit) the inverse-square factor is within `0.001` of `1 + 0.03344 c` for
`|c| ≤ 1`. -/
theorem inverseSquare_first_order {c : ℝ} (hc : |c| ≤ 1) :
    |inverseSquareIrradiance 1 1 ((1 - 0.01672 ^ 2) / (1 + 0.01672 * c)) - (1 + 0.03344 * c)| ≤
      0.001 := by
  have hc' := abs_le.mp hc
  have hD : (0 : ℝ) < (1 - 0.01672 ^ 2) ^ 2 := by norm_num
  have hval : inverseSquareIrradiance 1 1 ((1 - 0.01672 ^ 2) / (1 + 0.01672 * c)) =
      (1 + 0.01672 * c) ^ 2 / (1 - 0.01672 ^ 2) ^ 2 := by
    rw [inverseSquareIrradiance_real', one_div_div]; ring
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  rw [hval, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hD]; nlinarith [sq_nonneg c]
  · rw [sub_le_iff_le_add, div_le_iff₀ hD]; nlinarith [sq_nonneg c]

/-! ## `solar.zenith` -/

/-- B: `0 ≤ Z ≤ π` for `h₀ ∈ [-π/2, π/2]`. -/
theorem zenith_mem_Icc {h : ℝ} (h1 : -(π / 2) ≤ h) (h2 : h ≤ π / 2) :
    0 ≤ zenith h ∧ zenith h ≤ π := by
  rw [zenith_real]; constructor <;> linarith

/-- E: `cos Z = sin h₀`, and composed with the altitude kernel `cos Z = sin h₀(φ, δ, T)`. -/
theorem cos_zenith (h φ δ T : ℝ) :
    cos (zenith h) = sin h ∧ cos (zenith (solarAltitude φ δ T)) = sinSolarAltitude φ δ T := by
  rw [zenith_real, zenith_real, cos_pi_div_two_sub, cos_pi_div_two_sub, sin_solarAltitude]
  exact ⟨rfl, rfl⟩

/-! ## `solar.azimuth_atan2` -/

/-- The notebook's `atan2` arguments are the horizontal sun vector scaled by `1/cos δ`. -/
@[eemt_helper] theorem azimuthAtan2_args {φ δ : ℝ} (hc : 0 < cos δ) (T : ℝ) :
    -sunDirX δ T = cos δ * sin T ∧
      sunDirY φ δ T = cos δ * (cos T * sin φ - tan δ * cos φ) := by
  rw [sunDirX_real, sunDirY_real, tan_eq_sin_div_cos]
  constructor
  · ring
  · field_simp

/-- W (restated): `tan` and `atan2` are total over ℝ, so the domain condition is stated as: for
`cos δ > 0` the `atan2` argument pair is `(0, 0)` exactly when the horizontal sun vector is zero
(sun at the zenith or nadir). -/
theorem azimuthAtan2_args_zero_iff {φ δ : ℝ} (hc : 0 < cos δ) (T : ℝ) :
    (sin T = 0 ∧ cos T * sin φ - tan δ * cos φ = 0) ↔
      (sunDirX δ T = 0 ∧ sunDirY φ δ T = 0) := by
  have h := azimuthAtan2_args (φ := φ) hc T
  have hne := hc.ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : -sunDirX δ T = 0 := by rw [h.1, h1, mul_zero]
      linarith
    · rw [h.2, h2, mul_zero]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : cos δ * sin T = 0 := by rw [← h.1, h1, neg_zero]
      rcases mul_eq_zero.mp this with h3 | h3
      · exact absurd h3 hne
      · exact h3
    · have : cos δ * (cos T * sin φ - tan δ * cos φ) = 0 := by rw [← h.2, h2]
      rcases mul_eq_zero.mp this with h3 | h3
      · exact absurd h3 hne
      · exact h3

/-- E: for `cos δ > 0` the notebook azimuth is `atan2(-L_x, L_y)`: the same direction as the
horizontal sun vector (positive scaling does not change the argument of a complex number). -/
theorem azimuthAtan2Raw_eq {φ δ : ℝ} (hc : 0 < cos δ) (T : ℝ) :
    azimuthAtan2Raw φ δ T = atan2R (-sunDirX δ T) (sunDirY φ δ T) := by
  have h := azimuthAtan2_args (φ := φ) hc T
  rw [azimuthAtan2Raw_real, atan2R, atan2R]
  have e : (⟨sunDirY φ δ T, -sunDirX δ T⟩ : ℂ) =
      (cos δ : ℂ) * ⟨cos T * sin φ - tan δ * cos φ, sin T⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact h.2
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact h.1
  rw [e, Complex.arg_real_mul _ hc]

/-- X: the notebook azimuth plus `π` has the cosine and sine of the canonical compass azimuth,
i.e. `A_N ≡ A_nb + π (mod 2π)` (SDR-026). -/
theorem azimuthAtan2_add_pi {φ δ T : ℝ} (hc : 0 < cos δ)
    (h : 0 < sunDirX δ T ^ 2 + sunDirY φ δ T ^ 2) :
    cos (azimuthAtan2 φ δ T + π) = cos (solarAzimuth φ δ T) ∧
      sin (azimuthAtan2 φ δ T + π) = sin (solarAzimuth φ δ T) := by
  have hz : (⟨sunDirY φ δ T, -sunDirX δ T⟩ : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    have : sunDirX δ T = 0 := by linarith
    rw [this, h1] at h; norm_num at h
  have hn : ‖(⟨sunDirY φ δ T, -sunDirX δ T⟩ : ℂ)‖ = √(sunDirX δ T ^ 2 + (-sunDirY φ δ T) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; congr 1; ring
  have hw : ∀ a : ℝ, cos (wrapTwoPi a) = cos a ∧ sin (wrapTwoPi a) = sin a := by
    intro a
    rw [wrapTwoPi_real]
    split_ifs
    · exact ⟨cos_add_two_pi a, sin_add_two_pi a⟩
    · exact ⟨rfl, rfl⟩
  have hA := azimuthFromVector_cos_sin (lx := sunDirX δ T) (ly := -sunDirY φ δ T)
    (by rw [neg_sq]; exact h)
  rw [azimuthAtan2_real', cos_add_pi, sin_add_pi, (hw _).1, (hw _).2, azimuthAtan2Raw_eq hc,
    solarAzimuth_real', show sunDirNorth φ δ T = -sunDirY φ δ T from rfl, hA.1, hA.2, atan2R,
    Complex.cos_arg hz, Complex.sin_arg, hn]
  simp only
  constructor
  · rw [neg_div]
  · rw [neg_div, neg_neg]

/-- X (witness): at noon with `cos δ > 0` and `sin(φ - δ) > 0` the notebook azimuth is `0`
while the compass azimuth is `π`. -/
theorem azimuthAtan2_noon {φ δ : ℝ} (hc : 0 < cos δ) (hs : 0 < sin (φ - δ)) :
    azimuthAtan2 φ δ 0 = 0 ∧ solarAzimuth φ δ 0 = π := by
  refine ⟨?_, (solarAzimuth_noon hs).1⟩
  have hpos : 0 < cos 0 * sin φ - tan δ * cos φ := by
    rw [cos_zero, one_mul, tan_eq_sin_div_cos]
    have : sin φ - sin δ / cos δ * cos φ = sin (φ - δ) / cos δ := by
      rw [sin_sub]; field_simp
    rw [this]; exact div_pos hs hc
  rw [azimuthAtan2_real', azimuthAtan2Raw_real, sin_zero, atan2R_zero_of_pos hpos, wrapTwoPi_real]
  split_ifs with h
  · exfalso; linarith
  · rfl

/-! ## `solar.local_solar_time_simple` -/

/-- L: on the zone meridian (`λ = 15 z`) solar time equals clock time. -/
theorem localSolarTimeSimple_zone_meridian (tc z : ℝ) :
    localSolarTimeSimple tc (15 * z) z = tc := by
  rw [localSolarTimeSimple_real]; ring

/-- Local solar time as a quantity: clock time plus the longitude turned into time at 15° per
hour, minus the zone offset. -/
noncomputable def localSolarTimeQ (tc : Units.Qty Units.Dim.time) (lam : Units.Qty Units.Dim.one)
    (z : Units.Qty Units.Dim.time) : Units.Qty Units.Dim.time :=
  tc + Units.Solar.angleToHours lam - z

/-- U: degrees of longitude / (15 degrees per hour) → hours. -/
@[eemt_unit_bridge] theorem localSolarTimeSimple_units (tc lam z : ℝ) :
    (localSolarTimeQ (Units.Qty.of tc Units.hour) (Units.Qty.of lam Units.Solar.degree)
        (Units.Qty.of z Units.hour)).valIn Units.hour = localSolarTimeSimple tc lam z := by
  have := pi_pos.ne'
  simp only [localSolarTimeQ, Units.Solar.angleToHours, Units.Qty.cast, Units.Qty.valIn,
    Units.Qty.add_si, Units.Qty.sub_si, Units.Qty.div_si, Units.Qty.of_si,
    Units.Solar.earthRotation_si, Units.Solar.degree, Units.hour, localSolarTimeSimple_real]
  field_simp
  ring

/-- E: it is the r.sun civil-time conversion (`solar.civil_time_angle`) with `E = 0`, after hours
are turned into hour angles. -/
theorem localSolarTimeSimple_civil (tc lam z : ℝ) :
    hourAngle (localSolarTimeSimple tc lam z) = civilToSolarHourAngle (hourAngle tc) 0 z lam := by
  rw [hourAngle_real, hourAngle_real, localSolarTimeSimple_real, civilToSolarHourAngle_real]
  ring

/-! ## `solar.day_length_nb_sampled` -/

@[eemt_helper] theorem nbFold_bounds (φ δ : ℝ) :
    ∀ (l : List ℝ) (acc : ℝ), acc ≤ l.foldl (nbSampleStep φ δ) acc ∧
      l.foldl (nbSampleStep φ δ) acc ≤ acc + l.length / 2
  | [], acc => by simp
  | t :: l, acc => by
      simp only [List.foldl_cons, List.length_cons]
      have ih := nbFold_bounds φ δ l (nbSampleStep φ δ acc t)
      have hs : acc ≤ nbSampleStep φ δ acc t ∧ nbSampleStep φ δ acc t ≤ acc + 1 / 2 := by
        rw [nbSampleStep_real]; split_ifs <;> constructor <;> linarith
      push_cast
      constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]

/-- B: `0 ≤ N_nb ≤ 13` (26 samples of half an hour). -/
theorem dayLengthNbSampled_mem_Icc (φ δ : ℝ) :
    0 ≤ dayLengthNbSampled φ δ ∧ dayLengthNbSampled φ δ ≤ 13 := by
  have hl : (nbSampleHours : List ℝ).length = 26 := rfl
  have h := nbFold_bounds φ δ nbSampleHours 0
  rw [hl] at h
  rw [dayLengthNbSampled_real]
  constructor <;> linarith [h.1, h.2]

/-- `N ≥ 16 h` at latitude 60° (`π/3`) with `δ = 0.4` rad. -/
theorem dayLength_60_04 : 16 ≤ dayLength (π / 3) 0.4 := by
  have hp := pi_pos
  have hs : 0.389 ≤ sin (0.4 : ℝ) := by
    have := Real.sin_ge_sub_cube (x := (0.4 : ℝ)) (by norm_num); norm_num at this; linarith
  have hc0 : 0 < cos (0.4 : ℝ) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hc1 := cos_le_one (0.4 : ℝ)
  have h3 : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have harg : sunriseArg (π / 3) 0.4 ≤ -1 / 2 := by
    rw [sunriseArg_real, sin_pi_div_three, cos_pi_div_three, neg_le,
      le_div_iff₀ (mul_pos (by norm_num) hc0)]
    nlinarith [mul_le_mul h3.le hs (by norm_num) (Real.sqrt_nonneg 3)]
  have hcl : clampUnit (sunriseArg (π / 3) 0.4) ≤ -1 / 2 := by
    have := clampUnit_mono harg
    rwa [clampUnit_of_mem (x := (-1 / 2 : ℝ)) (by norm_num) (by norm_num)] at this
  have hac : 2 * π / 3 ≤ arccos (clampUnit (sunriseArg (π / 3) 0.4)) := by
    have h := antitone_arccos hcl
    have e : arccos (-1 / 2 : ℝ) = 2 * π / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, arccos_neg, ← cos_pi_div_three,
        arccos_cos (by positivity) (by linarith)]
      ring
    rwa [e] at h
  rw [dayLength_real, sunriseHourAngle_real']
  have h := mul_le_mul_of_nonneg_left hac (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 24) hp))
  have e2 : 24 / π * (2 * π / 3) = 16 := by field_simp; ring
  linarith

/-- X (SDR-028 divergence): the notebook's sampled duration is not the day length; at 60° N
with `δ = 0.4` rad it is at most 13 h while `N ≥ 16 h`. -/
@[eemt_divergence] theorem dayLengthNbSampled_lt_dayLength :
    dayLengthNbSampled (π / 3) 0.4 < dayLength (π / 3) 0.4 := by
  linarith [(dayLengthNbSampled_mem_Icc (π / 3) 0.4).2, dayLength_60_04]

end EEMT.Solar
