-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Tilted
/-!
# Documented horizon sky-view diffuse form (`radiation.doc_diffuse_sky_view`, SDR-032 A)

docs/algorithms/solar-radiation.md:69-83 prints `I_diffuse = I₀ τ_d F_sky` with
`F_sky = (1/2π) ∫₀^{2π} cos² H(φ) dφ`, `H(φ)` the horizon elevation angle in azimuth `φ`. It is not
the r.sun (ESRA) diffuse model (`diffuseTiltedSunlit` and its branches), which never reduces diffuse
irradiance for an obstructed horizon; SDR-032 A replaces the passage by the registry equations.

The kernel `docDiffuseSkyView` (EEMTKernel) takes `F_sky` as an input; the integral is defined here
over ℝ (it has no Float counterpart, so it carries no vectors).
-/
namespace EEMT.Radiation
open Real MeasureTheory intervalIntegral

@[eemt_bridge] theorem docDiffuseSkyView_real' (i0 taud fsky : ℝ) :
    docDiffuseSkyView i0 taud fsky = i0 * taud * fsky := rfl

@[eemt_bridge] theorem docDiffuseSkyView_real (i0 taud fsky : ℝ) :
    docDiffuseSkyView i0 taud fsky = fsky * (i0 * taud) := by
  rw [docDiffuseSkyView_real']; ring

/-- The documented sky-view factor `F_sky = (1/2π) ∫₀^{2π} cos² H(φ) dφ`. -/
noncomputable def skyViewFactor (H : ℝ → ℝ) : ℝ :=
  1 / (2 * π) * ∫ φ in (0 : ℝ)..(2 * π), Real.cos (H φ) ^ 2

/-- `cos² ∘ H` is interval integrable over `[0, 2π]` for a measurable horizon function. -/
@[eemt_helper] theorem skyView_intervalIntegrable {H : ℝ → ℝ} (hH : Measurable H) :
    IntervalIntegrable (fun φ => Real.cos (H φ) ^ 2) volume 0 (2 * π) := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    ((Real.measurable_cos.comp hH).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with φ
  simp only [norm_pow, Real.norm_eq_abs, sq_abs, norm_one]
  exact Real.cos_sq_le_one _

/-- B: for every measurable horizon function `H`, `0 ≤ F_sky ≤ 1` (the registry states it for
values in `[0, π/2]`; the bound holds for every real-valued `H`). -/
theorem skyViewFactor_bounds {H : ℝ → ℝ} (hH : Measurable H) :
    0 ≤ skyViewFactor H ∧ skyViewFactor H ≤ 1 := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hi := skyView_intervalIntegrable hH
  have hlo : 0 ≤ ∫ φ in (0 : ℝ)..(2 * π), Real.cos (H φ) ^ 2 :=
    integral_nonneg h2pi fun φ _ => sq_nonneg _
  have hhi : ∫ φ in (0 : ℝ)..(2 * π), Real.cos (H φ) ^ 2 ≤ ∫ _ in (0 : ℝ)..(2 * π), (1 : ℝ) :=
    integral_mono_on h2pi hi intervalIntegrable_const fun φ _ => Real.cos_sq_le_one _
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hhi
  unfold skyViewFactor
  constructor
  · positivity
  · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact hhi

/-- L: an unobstructed horizon (`H ≡ 0`) gives `F_sky = 1`. -/
theorem skyViewFactor_open : skyViewFactor (fun _ => 0) = 1 := by
  have hpi := Real.pi_pos
  unfold skyViewFactor
  simp only [Real.cos_zero, one_pow]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  field_simp

/-- With an open horizon the documented form is `I₀ τ_d`. -/
theorem docDiffuseSkyView_open (i0 taud : ℝ) :
    docDiffuseSkyView i0 taud (skyViewFactor fun _ => 0) = i0 * taud := by
  rw [skyViewFactor_open, docDiffuseSkyView_real', mul_one]

end EEMT.Radiation
