-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Common
/-!
# Beam irradiance: refraction, elevation correction, air mass, Rayleigh thickness, transmittance

Kernels in `EEMTKernel.Radiation` (Hofierka & Suri 2002 Eq. 4-12; GRASS 8.5.0 `rsunlib.c`
`brad`). Statements are about the formulas over ℝ; they say nothing about whether the ESRA model
describes the atmosphere, nor about Float rounding.
-/
namespace EEMT.Radiation
open Real Filter Topology

/-! ## Refraction correction (`radiation.refraction_correction`) -/

@[eemt_bridge] theorem refractionCorrection_real' (h : ℝ) :
    refractionCorrection h =
      0.061359 * (0.1594 + h * (1.123 + 0.065656 * h)) / (1.0 + h * (28.9344 + 277.3971 * h)) :=
  rfl

@[eemt_bridge] theorem refractionCorrection_real (h : ℝ) :
    refractionCorrection h =
      0.061359 * (0.1594 + h * (1.123 + 0.065656 * h)) / (1 + h * (28.9344 + 277.3971 * h)) := by
  rw [refractionCorrection_real']; norm_num

/-- The denominator `1 + 28.9344 h + 277.3971 h²` is positive for every real `h` (negative
discriminant). A polynomial fact that does not mention the kernel: a helper of
`refractionCorrection_mul_denom`. -/
@[eemt_helper] theorem refraction_denom_pos (h : ℝ) : 0 < 1 + h * (28.9344 + 277.3971 * h) := by
  nlinarith [sq_nonneg (h + 28.9344 / (2 * 277.3971))]

/-- W: the kernel is a true quotient for every real `h`: its denominator is positive and the
kernel times the denominator is the numerator. -/
theorem refractionCorrection_mul_denom (h : ℝ) :
    0 < 1 + h * (28.9344 + 277.3971 * h) ∧
      refractionCorrection h * (1 + h * (28.9344 + 277.3971 * h)) =
        0.061359 * (0.1594 + h * (1.123 + 0.065656 * h)) := by
  refine ⟨refraction_denom_pos h, ?_⟩
  rw [refractionCorrection_real, div_mul_cancel₀ _ (refraction_denom_pos h).ne']

/-- B: for `h ≥ 0`, `0 < Δ(h) ≤ Δ(0) = 0.0097806246`. -/
theorem refractionCorrection_bounds {h : ℝ} (hh : 0 ≤ h) :
    0 < refractionCorrection h ∧ refractionCorrection h ≤ 0.0097806246 := by
  have hD := refraction_denom_pos h
  rw [refractionCorrection_real]
  constructor
  · apply div_pos _ hD
    nlinarith [mul_nonneg hh hh]
  · rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg hh hh]

/-- L: `Δ(0) = 0.061359 · 0.1594 = 0.0097806246` rad (33.6 arcmin, horizontal refraction). -/
theorem refractionCorrection_zero : refractionCorrection (0 : ℝ) = 0.0097806246 := by
  rw [refractionCorrection_real]; norm_num

/-- The cross-multiplied difference `N(a) D(b) - N(b) D(a)` factors as `0.061359 (b - a) K(a, b)`
with `K` positive for `a, b ≥ 0` (the cubic terms cancel). -/
@[eemt_helper] theorem refraction_cross (a b : ℝ) :
    0.061359 * (0.1594 + a * (1.123 + 0.065656 * a)) * (1 + b * (28.9344 + 277.3971 * b)) -
      0.061359 * (0.1594 + b * (1.123 + 0.065656 * b)) * (1 + a * (28.9344 + 277.3971 * a)) =
    0.061359 * (b - a) * ((0.1594 * 28.9344 - 1.123) + (0.1594 * 277.3971 - 0.065656) * (a + b) +
      (1.123 * 277.3971 - 0.065656 * 28.9344) * (a * b)) := by
  ring

@[eemt_helper] theorem refraction_K_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < (0.1594 * 28.9344 - 1.123) + (0.1594 * 277.3971 - 0.065656) * (a + b) +
      (1.123 * 277.3971 - 0.065656 * 28.9344) * (a * b) := by
  have h1 : (0 : ℝ) < 0.1594 * 28.9344 - 1.123 := by norm_num
  have h2 : (0 : ℝ) < 0.1594 * 277.3971 - 0.065656 := by norm_num
  have h3 : (0 : ℝ) < 1.123 * 277.3971 - 0.065656 * 28.9344 := by norm_num
  have hab := mul_nonneg ha hb
  nlinarith [mul_nonneg h2.le (add_nonneg ha hb), mul_nonneg h3.le hab]

/-- M: `Δ` is strictly decreasing on `[0, ∞)`. -/
theorem refractionCorrection_strictAntiOn :
    StrictAntiOn (refractionCorrection : ℝ → ℝ) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [refractionCorrection_real, refractionCorrection_real,
    div_lt_div_iff₀ (refraction_denom_pos b) (refraction_denom_pos a)]
  have key := refraction_cross a b
  have hK := refraction_K_pos ha hb
  have hpos : 0 < 0.061359 * (b - a) * ((0.1594 * 28.9344 - 1.123) +
      (0.1594 * 277.3971 - 0.065656) * (a + b) + (1.123 * 277.3971 - 0.065656 * 28.9344) * (a * b)) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.2 hab)) hK
  linarith

/-- The radian reading of the correction, and its degree reading (`180/π` times). -/
noncomputable def refractionCorrectionQ (h : EEMT.Units.Qty EEMT.Units.Dim.one) :
    EEMT.Units.Qty EEMT.Units.Dim.one :=
  EEMT.Units.Qty.of (refractionCorrection (h.valIn Units.radian)) Units.radian

/-- U: an angle in radians in, an angle in radians out (dimensionless); in degrees the output is
`180/π` times the kernel value. -/
@[eemt_unit_bridge] theorem refractionCorrection_units (h : ℝ) :
    (refractionCorrectionQ (EEMT.Units.Qty.of h Units.radian)).valIn Units.radian =
        refractionCorrection h ∧
      (refractionCorrectionQ (EEMT.Units.Qty.of h Units.radian)).valIn Units.degree =
        refractionCorrection h * (180 / π) := by
  refine ⟨by simp [refractionCorrectionQ], ?_⟩
  simp only [refractionCorrectionQ, EEMT.Units.Qty.valIn, EEMT.Units.Qty.of_si, Units.radian,
    Units.degree]
  field_simp

/-! ## Refracted altitude (`radiation.refracted_altitude`) -/

@[eemt_bridge] theorem refractedAltitude_real' (h : ℝ) :
    refractedAltitude h = h + refractionCorrection h := rfl

@[eemt_bridge] theorem refractedAltitude_real (h : ℝ) :
    refractedAltitude h =
      h + 0.061359 * (0.1594 + h * (1.123 + 0.065656 * h)) / (1 + h * (28.9344 + 277.3971 * h)) := by
  rw [refractedAltitude_real', refractionCorrection_real]

/-- B: for `h ∈ [0, π/2]`: `h < h_ref ≤ h + 0.0097806246`, so `0 < h_ref < π` and
`sin h_ref > 0`. -/
theorem refractedAltitude_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ π / 2) :
    h < refractedAltitude h ∧ refractedAltitude h ≤ h + 0.0097806246 ∧
      0 < refractedAltitude h ∧ refractedAltitude h < π ∧ 0 < Real.sin (refractedAltitude h) := by
  obtain ⟨hp, hle⟩ := refractionCorrection_bounds h0
  have hpi := Real.pi_gt_three
  rw [refractedAltitude_real']
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- M: `h ↦ h_ref` is strictly increasing on `[0, ∞)` (`|Δ'| ≤ 0.2141 < 1`). -/
theorem refractedAltitude_strictMonoOn :
    StrictMonoOn (refractedAltitude : ℝ → ℝ) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have hDa := refraction_denom_pos a
  have hDb := refraction_denom_pos b
  have hK := refraction_K_pos ha hb
  have key := refraction_cross a b
  have hab0 := mul_nonneg ha hb
  -- `0.061359 K < D(a) D(b)`: every coefficient of the difference is positive
  have hlt : 0 < (1 + a * (28.9344 + 277.3971 * a)) * (1 + b * (28.9344 + 277.3971 * b)) -
      0.061359 * ((0.1594 * 28.9344 - 1.123) + (0.1594 * 277.3971 - 0.065656) * (a + b) +
        (1.123 * 277.3971 - 0.065656 * 28.9344) * (a * b)) := by
    nlinarith [mul_nonneg ha ha, mul_nonneg hb hb, mul_nonneg (mul_nonneg ha ha) hb,
      mul_nonneg ha (mul_nonneg hb hb), mul_nonneg (mul_nonneg ha ha) (mul_nonneg hb hb)]
  have hq : 0.061359 * (0.1594 + a * (1.123 + 0.065656 * a)) / (1 + a * (28.9344 + 277.3971 * a)) -
      0.061359 * (0.1594 + b * (1.123 + 0.065656 * b)) / (1 + b * (28.9344 + 277.3971 * b)) < b - a := by
    rw [div_sub_div _ _ hDa.ne' hDb.ne', div_lt_iff₀ (mul_pos hDa hDb)]
    nlinarith [mul_pos (sub_pos.2 hab) hlt]
  rw [refractedAltitude_real, refractedAltitude_real]
  linarith

/-! ## Elevation (pressure) correction (`radiation.pressure_correction`) -/

@[eemt_bridge] theorem pressureCorrection_real' (z : ℝ) :
    pressureCorrection z = Real.exp (-z / 8434.5) := rfl

@[eemt_bridge] theorem pressureCorrection_real (z : ℝ) :
    pressureCorrection z = Real.exp (-(z / 8434.5)) := by
  rw [pressureCorrection_real', neg_div]

/-- B: `p/p₀ > 0` for every `z`; `p/p₀ ≤ 1` for `z ≥ 0`. -/
theorem pressureCorrection_bounds (z : ℝ) :
    0 < pressureCorrection z ∧ (0 ≤ z → pressureCorrection z ≤ 1) := by
  rw [pressureCorrection_real]
  refine ⟨Real.exp_pos _, fun hz => ?_⟩
  rw [Real.exp_le_one_iff]
  have : 0 ≤ z / 8434.5 := div_nonneg hz (by norm_num)
  linarith

/-- M: strictly decreasing in the elevation on ℝ. -/
theorem pressureCorrection_strictAnti : StrictAnti (pressureCorrection : ℝ → ℝ) := by
  intro a b hab
  simp only [pressureCorrection_real]
  rw [Real.exp_lt_exp]
  have : a / 8434.5 < b / 8434.5 := div_lt_div_of_pos_right hab (by norm_num)
  linarith

/-- L: `p/p₀ = 1` at sea level. -/
theorem pressureCorrection_zero : pressureCorrection (0 : ℝ) = 1 := by
  rw [pressureCorrection_real]; simp

/-- The atmospheric scale height, 8434.5 m. -/
noncomputable def scaleHeight : EEMT.Units.Qty EEMT.Units.Dim.length :=
  EEMT.Units.Qty.of 8434.5 EEMT.Units.meter

/-- U: the exponent is the dimensionless ratio of the elevation to the scale height; reading the
elevation in kilometres gives the same value. -/
@[eemt_unit_bridge] theorem pressureCorrection_units (z : ℝ) :
    pressureCorrection z =
        Real.exp (-((EEMT.Units.Qty.of z EEMT.Units.meter / scaleHeight :
          EEMT.Units.Qty (EEMT.Units.Dim.length - EEMT.Units.Dim.length)).si)) ∧
      pressureCorrection z =
        Real.exp (-((EEMT.Units.Qty.of (z / 1000) Units.kilometer / scaleHeight :
          EEMT.Units.Qty (EEMT.Units.Dim.length - EEMT.Units.Dim.length)).si)) := by
  simp only [pressureCorrection_real, scaleHeight, EEMT.Units.Qty.div_si, EEMT.Units.Qty.of_si,
    EEMT.Units.meter, Units.kilometer]
  constructor <;> congr 2 <;> ring

/-! ## Optical air mass (`radiation.optical_air_mass`) -/

@[eemt_bridge] theorem opticalAirMass_real' (h z : ℝ) :
    opticalAirMass h z = pressureCorrection z / (Real.sin (refractedAltitude h) +
      0.50572 * (refractedAltitude h * (180.0 / π) + 6.07995) ^ (-1.6364 : ℝ)) := rfl

@[eemt_bridge] theorem opticalAirMass_real (h z : ℝ) :
    opticalAirMass h z = Real.exp (-(z / 8434.5)) / (Real.sin (refractedAltitude h) +
      0.50572 * (refractedAltitude h * (180 / π) + 6.07995) ^ (-1.6364 : ℝ)) := by
  rw [opticalAirMass_real', pressureCorrection_real]; norm_num

/-- W: for `h ∈ [0, π/2]` and every `z`, `sin h_ref > 0` and the base of the power is positive, so
the denominator is positive. -/
theorem opticalAirMass_wd {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ π / 2) :
    0 < Real.sin (refractedAltitude h) ∧ 0 < refractedAltitude h * (180 / π) + 6.07995 ∧
      0 < Real.sin (refractedAltitude h) +
        0.50572 * (refractedAltitude h * (180 / π) + 6.07995) ^ (-1.6364 : ℝ) := by
  obtain ⟨-, -, hpos, -, hsin⟩ := refractedAltitude_bounds h0 h1
  have hbase : 0 < refractedAltitude h * (180 / π) + 6.07995 := by
    have : 0 < refractedAltitude h * (180 / π) := mul_pos hpos (by positivity)
    linarith
  refine ⟨hsin, hbase, ?_⟩
  have := Real.rpow_pos_of_pos hbase (-1.6364)
  nlinarith

/-- B: for `h ∈ [0, π/2]`: `0 < m(h, z) < (p/p₀) / sin h_ref`. -/
theorem opticalAirMass_bounds {h : ℝ} (z : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ π / 2) :
    0 < opticalAirMass h z ∧ opticalAirMass h z < pressureCorrection z / Real.sin (refractedAltitude h) := by
  obtain ⟨hsin, hbase, hden⟩ := opticalAirMass_wd h0 h1
  have hp := (pressureCorrection_bounds z).1
  rw [opticalAirMass_real, ← pressureCorrection_real]
  refine ⟨div_pos hp hden, ?_⟩
  apply div_lt_div_of_pos_left hp hsin
  have := Real.rpow_pos_of_pos hbase (-1.6364)
  nlinarith

/-- M: for fixed `h ∈ [0, π/2]`, the air mass is strictly decreasing in the elevation. -/
theorem opticalAirMass_strictAnti_z {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ π / 2) :
    StrictAnti (fun z : ℝ => opticalAirMass h z) := by
  intro a b hab
  obtain ⟨-, -, hden⟩ := opticalAirMass_wd h0 h1
  have hz := pressureCorrection_strictAnti hab
  rw [pressureCorrection_real, pressureCorrection_real] at hz
  simp only [opticalAirMass_real]
  exact div_lt_div_of_pos_right hz hden

/-! ## Rayleigh optical thickness (`radiation.rayleigh_optical_thickness`) -/

@[eemt_bridge] theorem rayleigh_real' (m : ℝ) :
    rayleigh m = if m ≤ 20.0 then
        1.0 / (6.6296 + m * (1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013))))
      else 1.0 / (10.4 + 0.718 * m) := rfl

@[eemt_bridge] theorem rayleigh_real (m : ℝ) :
    rayleigh m = if m ≤ 20 then
        1 / (6.6296 + m * (1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013))))
      else 1 / (10.4 + 0.718 * m) := by
  rw [rayleigh_real']; norm_num

/-- The polynomial branch's denominator. -/
@[eemt_helper] theorem rayleigh_poly_ge {m : ℝ} (hm : 0 ≤ m) (h20 : m ≤ 20) :
    6.6296 ≤ 6.6296 + m * (1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013))) := by
  have hg : 0 ≤ 1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013)) := by
    nlinarith [mul_nonneg (mul_nonneg hm hm) (sub_nonneg.2 h20), sq_nonneg (m - 15.41)]
  nlinarith [mul_nonneg hm hg]

/-- W: each branch of the kernel is a true reciprocal of its denominator: on `[0, 20]`
`δ_R(m) · D_low(m) = 1` (with `D_low ≥ 6.6296`, `rayleigh_poly_ge`), and for `m > 20`
`δ_R(m) · (10.4 + 0.718 m) = 1`. -/
theorem rayleigh_wd {m : ℝ} (hm : 0 ≤ m) :
    (m ≤ 20 → rayleigh m * (6.6296 + m * (1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013)))) = 1) ∧
      (20 < m → rayleigh m * (10.4 + 0.718 * m) = 1) := by
  refine ⟨fun h20 => ?_, fun h20 => ?_⟩
  · have hp := rayleigh_poly_ge hm h20
    have hne : 6.6296 + m * (1.7513 + m * (-0.1202 + m * (0.0065 - m * 0.00013))) ≠ 0 := by
      linarith
    rw [rayleigh_real, ite_eq_left h20, one_div, inv_mul_cancel₀ hne]
  · have hn : ¬ m ≤ 20 := not_le.2 h20
    have hne : 10.4 + 0.718 * m ≠ 0 := by linarith
    rw [rayleigh_real, ite_eq_right hn, one_div, inv_mul_cancel₀ hne]

/-- B: for `m ≥ 0`, `0 < δ_R(m) ≤ 1/6.6296`. -/
theorem rayleigh_bounds {m : ℝ} (hm : 0 ≤ m) : 0 < rayleigh m ∧ rayleigh m ≤ 1 / 6.6296 := by
  rw [rayleigh_real]
  split_ifs with h
  · have hp := rayleigh_poly_ge hm h
    refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) hp
  · have h' : 20 < m := lt_of_not_ge h
    refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem rayleigh_pos {m : ℝ} (hm : 0 ≤ m) : 0 < rayleigh m := (rayleigh_bounds hm).1

/-- The secant of the polynomial denominator on `[0, 20]` is positive. -/
@[eemt_helper] theorem rayleigh_poly_secant_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha20 : a ≤ 20) (hb20 : b ≤ 20) :
    0 < 1.7513 - 0.1202 * (a + b) + 0.0065 * (a * a + a * b + b * b) -
      0.00013 * ((a + b) * (a * a + b * b)) := by
  nlinarith [mul_nonneg ha hb, mul_nonneg (sub_nonneg.2 ha20) (sub_nonneg.2 hb20),
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 ha20), mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hb20),
    mul_nonneg (mul_nonneg ha ha) (sub_nonneg.2 ha20), mul_nonneg (mul_nonneg hb hb) (sub_nonneg.2 hb20),
    sq_nonneg (a - b), sq_nonneg (a + b - 18), sq_nonneg (a - 9), sq_nonneg (b - 9)]

/-- M: `δ_R` is strictly decreasing on `[0, 20]` (polynomial branch). -/
theorem rayleigh_strictAntiOn_low : StrictAntiOn (rayleigh : ℝ → ℝ) (Set.Icc 0 20) := by
  intro a ⟨ha, ha20⟩ b ⟨hb, hb20⟩ hab
  rw [rayleigh_real, rayleigh_real, ite_eq_left ha20, ite_eq_left hb20]
  have hpa := rayleigh_poly_ge ha ha20
  have hpb := rayleigh_poly_ge hb hb20
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hs := rayleigh_poly_secant_pos ha hb ha20 hb20
  have key : (6.6296 + b * (1.7513 + b * (-0.1202 + b * (0.0065 - b * 0.00013)))) -
      (6.6296 + a * (1.7513 + a * (-0.1202 + a * (0.0065 - a * 0.00013)))) =
      (b - a) * (1.7513 - 0.1202 * (a + b) + 0.0065 * (a * a + a * b + b * b) -
        0.00013 * ((a + b) * (a * a + b * b))) := by ring
  nlinarith [mul_pos (sub_pos.2 hab) hs]

/-- M: `δ_R` is strictly decreasing on `(20, ∞)` (linear branch). -/
theorem rayleigh_strictAntiOn_high : StrictAntiOn (rayleigh : ℝ → ℝ) (Set.Ioi 20) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  rw [rayleigh_real, rayleigh_real, ite_eq_right (not_le.2 ha), ite_eq_right (not_le.2 hb)]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Value at the branch point (polynomial branch). -/
theorem rayleigh_at_20 : rayleigh (20 : ℝ) = 1 / 24.7756 := by
  rw [rayleigh_real]; norm_num

/-- `m δ_R(m)` on the polynomial branch: `b P(a) - a P(b) = (b - a)(6.6296 + a b R(a, b))`. -/
@[eemt_helper] theorem rayleigh_mmul_secant_pos (a b : ℝ) (hab : 0 ≤ a * b) :
    0 < 6.6296 + a * b * (0.1202 - 0.0065 * (a + b) + 0.00013 * (a * a + a * b + b * b)) := by
  have hR : 0 < 0.1202 - 0.0065 * (a + b) + 0.00013 * (a * a + a * b + b * b) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 33.3333)]
  nlinarith [mul_nonneg hab hR.le]

/-- M: `m ↦ m δ_R(m)` is strictly increasing on `[0, ∞)`, across the branch point included
(0.8072458 at 20, 0.8077544 just above). -/
theorem rayleigh_mul_strictMonoOn : StrictMonoOn (fun m : ℝ => m * rayleigh m) (Set.Ici 0) := by
  -- polynomial branch
  have low : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 20 → a * rayleigh a < b * rayleigh b := by
    intro a b ha hab hb20
    have hb : 0 ≤ b := by linarith
    rw [rayleigh_real, rayleigh_real, ite_eq_left (by linarith), ite_eq_left hb20]
    have hpa := rayleigh_poly_ge ha (by linarith)
    have hpb := rayleigh_poly_ge hb hb20
    rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hs := rayleigh_mmul_secant_pos a b (mul_nonneg ha hb)
    have key : b * (6.6296 + a * (1.7513 + a * (-0.1202 + a * (0.0065 - a * 0.00013)))) -
        a * (6.6296 + b * (1.7513 + b * (-0.1202 + b * (0.0065 - b * 0.00013)))) =
        (b - a) * (6.6296 + a * b * (0.1202 - 0.0065 * (a + b) + 0.00013 * (a * a + a * b + b * b))) := by
      ring
    nlinarith [mul_pos (sub_pos.2 hab) hs]
  -- linear branch: m / (10.4 + 0.718 m) is increasing
  have high : ∀ a b : ℝ, 20 < a → a < b → a * rayleigh a < b * rayleigh b := by
    intro a b ha hab
    rw [rayleigh_real, rayleigh_real, ite_eq_right (not_le.2 ha), ite_eq_right (not_le.2 (by linarith : 20 < b))]
    rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  by_cases hb20 : b ≤ 20
  · exact low a b ha hab hb20
  · have hb' : 20 < b := lt_of_not_ge hb20
    by_cases ha20 : a ≤ 20
    · -- a δ(a) ≤ 20 δ(20) = 20/24.7756 < 20/24.76 < b δ(b)
      have h1 : a * rayleigh a ≤ 20 * rayleigh 20 := by
        rcases eq_or_lt_of_le ha20 with h | h
        · rw [h]
        · exact (low a 20 ha h le_rfl).le
      have h2 : 20 * rayleigh (20 : ℝ) < b * rayleigh b := by
        rw [rayleigh_at_20, rayleigh_real, ite_eq_right (not_le.2 hb')]
        simp only [mul_one_div]
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      linarith
    · exact high a b (lt_of_not_ge ha20) hab

/-- `δ_R` is not continuous at the branch point `m = 20`. -/
theorem rayleigh_not_continuousAt_20 : ¬ ContinuousAt (rayleigh : ℝ → ℝ) 20 := by
  intro h
  have h1 : Tendsto (rayleigh : ℝ → ℝ) (𝓝[>] 20) (𝓝 (rayleigh (20 : ℝ))) :=
    h.tendsto.mono_left nhdsWithin_le_nhds
  have hc : ContinuousAt (fun m : ℝ => 1 / (10.4 + 0.718 * m)) 20 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
  have h2 : Tendsto (fun m : ℝ => 1 / (10.4 + 0.718 * m)) (𝓝[>] 20)
      (𝓝 (1 / (10.4 + 0.718 * 20))) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (rayleigh : ℝ → ℝ) (𝓝[>] 20) (𝓝 (1 / (10.4 + 0.718 * 20))) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    rw [rayleigh_real, ite_eq_right (not_le.2 hm)]
  have := tendsto_nhds_unique h1 h3
  rw [rayleigh_at_20] at this
  norm_num at this

/-- L: the exact jump at `m = 20`: `1/24.76 - 1/24.7756`, positive and below `2.6e-5`. -/
theorem rayleigh_jump_20 :
    0 < 1 / (10.4 + 0.718 * (20 : ℝ)) - rayleigh 20 ∧
      1 / (10.4 + 0.718 * (20 : ℝ)) - rayleigh 20 < 2.6e-5 := by
  rw [rayleigh_at_20]; constructor <;> norm_num

/-! ## Beam transmittance (`radiation.beam_transmittance`) -/

@[eemt_bridge] theorem beamTransmittance_real' (linke m : ℝ) :
    beamTransmittance linke m = Real.exp (-(rayleigh m) * m * (0.8662 * linke)) := rfl

@[eemt_bridge] theorem beamTransmittance_real (linke m : ℝ) :
    beamTransmittance linke m = Real.exp (-(0.8662 * linke * (m * rayleigh m))) := by
  rw [beamTransmittance_real']; congr 1; ring

/-- B: for `T_LK ≥ 0`, `m ≥ 0`: `0 < τ_b ≤ 1`; strictly below 1 when both are positive. -/
theorem beamTransmittance_bounds {linke m : ℝ} (hl : 0 ≤ linke) (hm : 0 ≤ m) :
    0 < beamTransmittance linke m ∧ beamTransmittance linke m ≤ 1 ∧
      (0 < linke → 0 < m → beamTransmittance linke m < 1) := by
  have hr := rayleigh_pos hm
  rw [beamTransmittance_real]
  refine ⟨Real.exp_pos _, ?_, fun hl' hm' => ?_⟩
  · rw [Real.exp_le_one_iff]
    have : 0 ≤ 0.8662 * linke * (m * rayleigh m) := by positivity
    linarith
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    have : 0 < 0.8662 * linke * (m * rayleigh m) := by positivity
    linarith

/-- M: for `m > 0`, `T_LK ↦ τ_b` is strictly decreasing. -/
theorem beamTransmittance_strictAnti_linke {m : ℝ} (hm : 0 < m) :
    StrictAnti (fun linke : ℝ => beamTransmittance linke m) := by
  intro a b hab
  have hr := rayleigh_pos hm.le
  simp only [beamTransmittance_real]
  rw [Real.exp_lt_exp]
  have : 0 < m * rayleigh m := mul_pos hm hr
  nlinarith

/-- M: for `T_LK > 0`, `m ↦ τ_b` is strictly decreasing on `[0, ∞)` (through the strict increase
of `m δ_R(m)`, across `m = 20` included). -/
theorem beamTransmittance_strictAntiOn_m {linke : ℝ} (hl : 0 < linke) :
    StrictAntiOn (fun m : ℝ => beamTransmittance linke m) (Set.Ici 0) := by
  intro a ha b hb hab
  have := rayleigh_mul_strictMonoOn ha hb hab
  simp only [beamTransmittance_real]
  rw [Real.exp_lt_exp]
  nlinarith

/-- L: `τ_b = 1` when `T_LK = 0` or `m = 0`. -/
theorem beamTransmittance_one (linke m : ℝ) :
    beamTransmittance 0 m = 1 ∧ beamTransmittance linke 0 = 1 := by
  simp [beamTransmittance_real]

/-! ## Beam normal, horizontal and tilted (`radiation.beam_normal`, `beam_horizontal`,
`beam_tilted`) -/

@[eemt_bridge] theorem beamNormal_real' (g0 tau : ℝ) : beamNormal g0 tau = g0 * tau := rfl
@[eemt_bridge] theorem beamNormal_real (g0 linke m : ℝ) :
    beamNormal g0 (beamTransmittance linke m) = g0 * Real.exp (-(0.8662 * linke * (m * rayleigh m))) := by
  rw [beamNormal_real', beamTransmittance_real]

/-- B: for `G₀ > 0`, `T_LK ≥ 0`, `m ≥ 0`: `0 < B₀c ≤ G₀`. -/
theorem beamNormal_bounds {g0 linke m : ℝ} (hg : 0 < g0) (hl : 0 ≤ linke) (hm : 0 ≤ m) :
    0 < beamNormal g0 (beamTransmittance linke m) ∧ beamNormal g0 (beamTransmittance linke m) ≤ g0 := by
  obtain ⟨h0, h1, -⟩ := beamTransmittance_bounds hl hm
  rw [beamNormal_real']
  exact ⟨mul_pos hg h0, by nlinarith⟩

/-- `B₀c` as an irradiance: a W m⁻² quantity scaled by a dimensionless transmittance. -/
noncomputable def beamNormalQ (g0 : EEMT.Units.Qty EEMT.Units.Dim.energyFlux) (tau : ℝ) :
    EEMT.Units.Qty EEMT.Units.Dim.energyFlux := tau • g0

/-- U: `[W m⁻²] · [1] = [W m⁻²]`. -/
@[eemt_unit_bridge] theorem beamNormal_units (g0 tau : ℝ) :
    (beamNormalQ (EEMT.Units.Qty.of g0 EEMT.Units.wPerM2) tau).valIn EEMT.Units.wPerM2 =
      beamNormal g0 tau := by
  have := EEMT.Units.wPerM2.pos.ne'
  simp only [beamNormalQ, EEMT.Units.Qty.valIn, EEMT.Units.Qty.smul_si, EEMT.Units.Qty.of_si,
    beamNormal_real']
  field_simp

@[eemt_bridge] theorem beamHorizontal_real' (b0c h : ℝ) : beamHorizontal b0c h = b0c * Real.sin h := rfl
@[eemt_bridge] theorem beamHorizontal_real (g0 tau h : ℝ) :
    beamHorizontal (beamNormal g0 tau) h = g0 * tau * Real.sin h := rfl

/-- B: for `h ∈ [0, π/2]` and `0 ≤ B₀c ≤ G₀`: `0 ≤ B_hc ≤ G₀ sin h₀ ≤ G₀`. -/
theorem beamHorizontal_bounds {b0c g0 h : ℝ} (hb : 0 ≤ b0c) (hbg : b0c ≤ g0) (h0 : 0 ≤ h)
    (h1 : h ≤ π / 2) :
    0 ≤ beamHorizontal b0c h ∧ beamHorizontal b0c h ≤ g0 * Real.sin h ∧ g0 * Real.sin h ≤ g0 := by
  have hs0 : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs1 := Real.sin_le_one h
  rw [beamHorizontal_real']
  exact ⟨mul_nonneg hb hs0, mul_le_mul_of_nonneg_right hbg hs0, by nlinarith⟩

/-- L: `B_hc = 0` at `h₀ = 0`; `B_hc = B₀c` at `h₀ = π/2`. -/
theorem beamHorizontal_limits (b0c : ℝ) :
    beamHorizontal b0c 0 = 0 ∧ beamHorizontal b0c (π / 2) = b0c := by
  simp [beamHorizontal_real']

/-- `B_hc` as an irradiance. -/
noncomputable def beamHorizontalQ (b0c : EEMT.Units.Qty EEMT.Units.Dim.energyFlux) (h : ℝ) :
    EEMT.Units.Qty EEMT.Units.Dim.energyFlux := Real.sin h • b0c

/-- U: `[W m⁻²] · [1] = [W m⁻²]`. -/
@[eemt_unit_bridge] theorem beamHorizontal_units (b0c h : ℝ) :
    (beamHorizontalQ (EEMT.Units.Qty.of b0c EEMT.Units.wPerM2) h).valIn EEMT.Units.wPerM2 =
      beamHorizontal b0c h := by
  have := EEMT.Units.wPerM2.pos.ne'
  simp only [beamHorizontalQ, EEMT.Units.Qty.valIn, EEMT.Units.Qty.smul_si, EEMT.Units.Qty.of_si,
    beamHorizontal_real']
  field_simp

@[eemt_bridge] theorem beamTilted_real' (bhc s0 h : ℝ) :
    beamTilted bhc s0 h = if s0 ≤ 0.0 then 0.0 else if h ≤ 0.0 then 0.0 else bhc * s0 / Real.sin h :=
  rfl

@[eemt_bridge] theorem beamTilted_real (bhc s0 h : ℝ) :
    beamTilted bhc s0 h = if s0 ≤ 0 then 0 else if h ≤ 0 then 0 else bhc * s0 / Real.sin h := by
  rw [beamTilted_real']; norm_num

/-- The documented form (docs/algorithms/solar-radiation.md:53, H&S Eq. 11):
`I_direct = I₀ τ_b cos θ_i`, with `I₀ := G₀` and `cos θ_i := sin δ_exp`. -/
def docBeamDirect (g0 tau cosInc : ℝ) : ℝ := g0 * tau * cosInc

/-- E: for `0 < h₀ < π` and `s₀ > 0`, the implemented chain `(G₀ τ sin h₀) s₀ / sin h₀`
(H&S Eq. 12) equals the documented `G₀ τ s₀` (Eq. 11). -/
theorem beamTilted_eq_doc {g0 tau s0 h : ℝ} (hs : 0 < s0) (h0 : 0 < h) (hpi : h < π) :
    beamTilted (beamHorizontal (beamNormal g0 tau) h) s0 h = docBeamDirect g0 tau s0 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [beamTilted_real, ite_eq_right (not_le.2 hs), ite_eq_right (not_le.2 h0), beamHorizontal_real, docBeamDirect]
  field_simp

/-- B: for `G₀ > 0`, `T_LK ≥ 0`, `m ≥ 0`, `0 ≤ s₀ ≤ 1` and `0 < h₀ < π`:
`0 ≤ B_ic ≤ B₀c ≤ G₀`. -/
theorem beamTilted_bounds {g0 linke m s0 h : ℝ} (hg : 0 < g0) (hl : 0 ≤ linke) (hm : 0 ≤ m)
    (hs0 : 0 ≤ s0) (hs1 : s0 ≤ 1) (h0 : 0 < h) (hpi : h < π) :
    0 ≤ beamTilted (beamHorizontal (beamNormal g0 (beamTransmittance linke m)) h) s0 h ∧
      beamTilted (beamHorizontal (beamNormal g0 (beamTransmittance linke m)) h) s0 h ≤
        beamNormal g0 (beamTransmittance linke m) ∧
      beamNormal g0 (beamTransmittance linke m) ≤ g0 := by
  obtain ⟨hb0, hbg⟩ := beamNormal_bounds hg hl hm
  rcases eq_or_lt_of_le hs0 with h | h
  · subst h
    rw [beamTilted_real, ite_eq_left le_rfl]
    exact ⟨le_rfl, hb0.le, hbg⟩
  · rw [beamTilted_eq_doc h h0 hpi, docBeamDirect]
    rw [beamNormal_real'] at hb0 hbg ⊢
    exact ⟨mul_nonneg hb0.le hs0, by nlinarith, hbg⟩

/-- L: `B_ic = 0` when `s₀ ≤ 0` or `h₀ ≤ 0`; on a horizontal surface (`s₀ = sin h₀`,
`0 < h₀ < π`) `B_ic = B_hc`. -/
theorem beamTilted_limits (bhc s0 h : ℝ) :
    (s0 ≤ 0 → beamTilted bhc s0 h = 0) ∧ (h ≤ 0 → beamTilted bhc s0 h = 0) ∧
      (0 < h → h < π → beamTilted bhc (Real.sin h) h = bhc) := by
  refine ⟨fun hs => by rw [beamTilted_real, ite_eq_left hs], fun hh => ?_, fun h0 hpi => ?_⟩
  · rw [beamTilted_real]; split_ifs <;> rfl
  · have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    rw [beamTilted_real, ite_eq_right (not_le.2 hsin), ite_eq_right (not_le.2 h0)]
    field_simp

/-- M: for `G₀ > 0`, `m > 0`, `0 < s₀`, `0 < h₀ < π`: `B_ic` is strictly decreasing in `T_LK`;
and strictly increasing in `s₀ > 0` for `T_LK ≥ 0`. -/
theorem beamTilted_mono {g0 m h : ℝ} (hg : 0 < g0) (hm : 0 < m) (h0 : 0 < h) (hpi : h < π) :
    (∀ s0, 0 < s0 →
      StrictAnti (fun linke => beamTilted (beamHorizontal (beamNormal g0 (beamTransmittance linke m)) h) s0 h)) ∧
    (∀ linke, 0 ≤ linke →
      StrictMonoOn (fun s0 => beamTilted (beamHorizontal (beamNormal g0 (beamTransmittance linke m)) h) s0 h)
        (Set.Ioi 0)) := by
  refine ⟨fun s0 hs a b hab => ?_, fun linke hl a ha b hb hab => ?_⟩
  · simp only [beamTilted_eq_doc hs h0 hpi, docBeamDirect]
    have := beamTransmittance_strictAnti_linke hm hab
    have := mul_pos hg hs
    nlinarith
  · simp only [Set.mem_Ioi] at ha hb
    simp only [beamTilted_eq_doc ha h0 hpi, beamTilted_eq_doc hb h0 hpi, docBeamDirect]
    have ht := (beamTransmittance_bounds hl hm.le).1
    have := mul_pos hg ht
    nlinarith

end EEMT.Radiation
