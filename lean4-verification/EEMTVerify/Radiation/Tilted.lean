-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Diffuse
/-!
# Diffuse and reflected irradiance on an inclined surface; branch predicates

Kernels in `EEMTKernel.Radiation` (Muneer model as printed by Hofierka & Suri 2002 Eq. 25-36;
GRASS 8.5.0 `rsunlib.c:546-577`), the horizontal-branch predicates (SDR-021 A) and the documented
and notebook forms of the family. Legacy forms: `EEMTKernel.RadiationLegacy`.
-/
namespace EEMT.Radiation
open Real Filter Topology

/-! ## View fractions -/

@[eemt_bridge] theorem skyViewFraction_real' (γ : ℝ) : skyViewFraction γ = (1.0 + Real.cos γ) / 2.0 := rfl
@[eemt_bridge] theorem skyViewFraction_real (γ : ℝ) : skyViewFraction γ = (1 + Real.cos γ) / 2 := by
  rw [skyViewFraction_real']; norm_num

@[eemt_bridge] theorem groundViewFraction_real' (γ : ℝ) : groundViewFraction γ = (1.0 - Real.cos γ) / 2.0 := rfl
@[eemt_bridge] theorem groundViewFraction_real (γ : ℝ) : groundViewFraction γ = (1 - Real.cos γ) / 2 := by
  rw [groundViewFraction_real']; norm_num

@[eemt_helper] theorem cos_nonneg_of_halfPi {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) : 0 ≤ Real.cos γ :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1

/-- B: `0 ≤ r_i ≤ 1` for every `γ`; `1/2 ≤ r_i ≤ 1` on `[0, π/2]`. -/
theorem skyViewFraction_bounds (γ : ℝ) :
    0 ≤ skyViewFraction γ ∧ skyViewFraction γ ≤ 1 ∧ (0 ≤ γ → γ ≤ π / 2 → 1 / 2 ≤ skyViewFraction γ) := by
  have := Real.neg_one_le_cos γ
  have := Real.cos_le_one γ
  rw [skyViewFraction_real]
  refine ⟨by linarith, by linarith, fun h0 h1 => ?_⟩
  have := cos_nonneg_of_halfPi h0 h1
  linarith

/-- M: `r_i` is strictly decreasing on `[0, π]`. -/
theorem skyViewFraction_strictAntiOn : StrictAntiOn (skyViewFraction : ℝ → ℝ) (Set.Icc 0 π) := by
  intro a ha b hb hab
  have := Real.strictAntiOn_cos ha hb hab
  simp only [skyViewFraction_real]
  linarith

/-- L: `r_i(0) = 1`, `r_i(π/2) = 1/2`. -/
theorem skyViewFraction_limits : skyViewFraction (0 : ℝ) = 1 ∧ skyViewFraction (π / 2) = 1 / 2 := by
  simp [skyViewFraction_real]

/-- E: the sky and ground view fractions sum to 1. -/
theorem skyView_add_groundView (γ : ℝ) : skyViewFraction γ + groundViewFraction γ = 1 := by
  rw [skyViewFraction_real, groundViewFraction_real]; ring

/-- B: `0 ≤ r_g ≤ 1` for every `γ`; `0 ≤ r_g ≤ 1/2` on `[0, π/2]`. -/
theorem groundViewFraction_bounds (γ : ℝ) :
    0 ≤ groundViewFraction γ ∧ groundViewFraction γ ≤ 1 ∧
      (0 ≤ γ → γ ≤ π / 2 → groundViewFraction γ ≤ 1 / 2) := by
  have := Real.neg_one_le_cos γ
  have := Real.cos_le_one γ
  rw [groundViewFraction_real]
  refine ⟨by linarith, by linarith, fun h0 h1 => ?_⟩
  have := cos_nonneg_of_halfPi h0 h1
  linarith

/-- L: `r_g(0) = 0`. -/
theorem groundViewFraction_zero : groundViewFraction (0 : ℝ) = 0 := by simp [groundViewFraction_real]

/-! ## Muneer slope function `f(γ)` (`radiation.diffuse_slope_function`) -/

@[eemt_bridge] theorem diffuseSlopeFn_real' (γ : ℝ) :
    diffuseSlopeFn γ = Real.sin γ - γ * Real.cos γ - π * Real.sin (0.5 * γ) * Real.sin (0.5 * γ) := rfl

@[eemt_bridge] theorem diffuseSlopeFn_real (γ : ℝ) :
    diffuseSlopeFn γ = Real.sin γ - γ * Real.cos γ - π / 2 * (1 - Real.cos γ) := by
  rw [diffuseSlopeFn_real']
  have : Real.sin (0.5 * γ) * Real.sin (0.5 * γ) = (1 - Real.cos γ) / 2 := by
    have e : (0.5 : ℝ) * γ = γ / 2 := by ring
    rw [e, ← sq, Real.sin_sq_eq_half_sub, show 2 * (γ / 2) = γ by ring]; ring
  rw [mul_assoc, this]; ring

/-- `f' = (γ - π/2) sin γ`. -/
theorem hasDerivAt_diffuseSlopeFn (x : ℝ) :
    HasDerivAt (fun γ : ℝ => diffuseSlopeFn γ) ((x - π / 2) * Real.sin x) x := by
  have e : (fun γ : ℝ => diffuseSlopeFn γ) =
      fun γ => Real.sin γ - γ * Real.cos γ - π / 2 * (1 - Real.cos γ) := by
    funext γ; rw [diffuseSlopeFn_real]
  rw [e]
  have h1 := Real.hasDerivAt_sin x
  have h2 := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
  have h3 := ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul (π / 2)
  have h := (h1.sub h2).sub h3
  convert h using 1
  · funext γ; simp
  · simp only [id]; ring

theorem diffuseSlopeFn_continuous : Continuous (fun γ : ℝ => diffuseSlopeFn γ) := by
  have e : (fun γ : ℝ => diffuseSlopeFn γ) =
      fun γ => Real.sin γ - γ * Real.cos γ - π / 2 * (1 - Real.cos γ) := by
    funext γ; rw [diffuseSlopeFn_real]
  rw [e]; fun_prop

/-- M: `f` is strictly decreasing on `[0, π/2]`. -/
theorem diffuseSlopeFn_strictAntiOn : StrictAntiOn (fun γ : ℝ => diffuseSlopeFn γ) (Set.Icc 0 (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (π / 2)) diffuseSlopeFn_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨h0, h1⟩ := hx
  rw [(hasDerivAt_diffuseSlopeFn x).deriv]
  have := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  nlinarith

/-- M: `f` is strictly increasing on `[π/2, π]`. -/
theorem diffuseSlopeFn_strictMonoOn : StrictMonoOn (fun γ : ℝ => diffuseSlopeFn γ) (Set.Icc (π / 2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (π / 2) π) diffuseSlopeFn_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨h0, h1⟩ := hx
  rw [(hasDerivAt_diffuseSlopeFn x).deriv]
  have := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h1
  nlinarith

/-- L: `f(0) = 0`, `f(π/2) = 1 - π/2`, `f(π) = 0`. -/
theorem diffuseSlopeFn_limits :
    diffuseSlopeFn (0 : ℝ) = 0 ∧ diffuseSlopeFn (π / 2) = 1 - π / 2 ∧ diffuseSlopeFn π = 0 := by
  simp only [diffuseSlopeFn_real]
  refine ⟨by simp, by simp, by simp; ring⟩

/-- B: on `[0, π]`, `1 - π/2 ≤ f ≤ 0`. -/
theorem diffuseSlopeFn_bounds {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π) :
    1 - π / 2 ≤ diffuseSlopeFn γ ∧ diffuseSlopeFn γ ≤ 0 := by
  obtain ⟨f0, fh, fpi⟩ := diffuseSlopeFn_limits
  have hpi := Real.pi_pos
  rcases le_total γ (π / 2) with h | h
  · have hm : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := ⟨le_rfl, by linarith⟩
    have hg : γ ∈ Set.Icc 0 (π / 2) := ⟨h0, h⟩
    have hp : π / 2 ∈ Set.Icc 0 (π / 2) := ⟨by linarith, le_rfl⟩
    constructor
    · rw [← fh]; exact diffuseSlopeFn_strictAntiOn.antitoneOn hg hp h
    · rw [← f0]; exact diffuseSlopeFn_strictAntiOn.antitoneOn hm hg h0
  · have hg : γ ∈ Set.Icc (π / 2) π := ⟨h, h1⟩
    have hp : π / 2 ∈ Set.Icc (π / 2) π := ⟨le_rfl, by linarith⟩
    have hq : π ∈ Set.Icc (π / 2) π := ⟨by linarith, le_rfl⟩
    constructor
    · rw [← fh]; exact diffuseSlopeFn_strictMonoOn.monotoneOn hp hg h
    · rw [← fpi]; exact diffuseSlopeFn_strictMonoOn.monotoneOn hg hq h1

/-! ## Muneer `N` and the sky function `F` -/

@[eemt_bridge] theorem diffuseNSunlit_real' (kb : ℝ) : diffuseNSunlit kb = 0.00263 - kb * (0.712 + 0.6883 * kb) := rfl
@[eemt_bridge] theorem diffuseNSunlit_real (kb : ℝ) :
    diffuseNSunlit kb = 0.00263 - 0.712 * kb - 0.6883 * kb ^ 2 := by
  rw [diffuseNSunlit_real']; ring

@[eemt_bridge] theorem diffuseNLowSun_real' (kb : ℝ) : diffuseNLowSun kb = 0.00263 - 0.712 * kb - 0.6883 * kb * kb := rfl

/-- M: `N` is strictly decreasing on `[0, ∞)`. -/
theorem diffuseNSunlit_strictAntiOn : StrictAntiOn (diffuseNSunlit : ℝ → ℝ) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [diffuseNSunlit_real', diffuseNSunlit_real']
  nlinarith [mul_pos (sub_pos.2 hab) (by linarith : (0 : ℝ) < 0.712 + 0.6883 * (a + b))]

/-- B: for `K_b ∈ [0, 1]`: `-1.39767 ≤ N ≤ 0.00263`. -/
theorem diffuseNSunlit_bounds {kb : ℝ} (h0 : 0 ≤ kb) (h1 : kb ≤ 1) :
    -1.39767 ≤ diffuseNSunlit kb ∧ diffuseNSunlit kb ≤ 0.00263 := by
  rw [diffuseNSunlit_real']
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- E: the sunlit (`rsunlib.c:562`) and low-sun (`rsunlib.c:567`) spellings of `N` agree. -/
theorem diffuseNSunlit_eq_lowSun (kb : ℝ) : diffuseNSunlit kb = diffuseNLowSun kb := by
  rw [diffuseNSunlit_real', diffuseNLowSun_real']; ring

/-- L: the shadow constant 0.252271 is `2 b / (π (3 + 2 b))` with `b = 5.73` to within `1e-6`. -/
theorem diffuseNShadow_value :
    |(diffuseNShadow : ℝ) - 2 * 5.73 / (π * (3 + 2 * 5.73))| < 0.000001 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  have hpos : 0 < π * (3 + 2 * 5.73) := by positivity
  have hv1 : (0.2522701 : ℝ) < 2 * 5.73 / (π * (3 + 2 * 5.73)) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have hv2 : 2 * 5.73 / (π * (3 + 2 * 5.73)) < (0.2522715 : ℝ) := by
    rw [div_lt_iff₀ hpos]; nlinarith
  show |(0.252271 : ℝ) - _| < _
  rw [abs_sub_lt_iff]
  constructor <;> linarith

@[eemt_bridge] theorem diffuseSkyFn_real' (γ n : ℝ) : diffuseSkyFn γ n = n * diffuseSlopeFn γ + skyViewFraction γ := rfl
@[eemt_bridge] theorem diffuseSkyFn_real (γ n : ℝ) :
    diffuseSkyFn γ n = (1 + Real.cos γ) / 2 + n * (Real.sin γ - γ * Real.cos γ - π / 2 * (1 - Real.cos γ)) := by
  rw [diffuseSkyFn_real', diffuseSlopeFn_real, skyViewFraction_real]; ring

/-- L: `F(0) = 1` for every `N`. -/
theorem diffuseSkyFn_zero (n : ℝ) : diffuseSkyFn 0 n = 1 := by
  rw [diffuseSkyFn_real', diffuseSlopeFn_limits.1, skyViewFraction_limits.1]; ring

/-- B: shadow (`N = 0.252271`), `γ ∈ [0, π/2]`: `F ≥ 1/2 + 0.252271 (1 - π/2) > 0.356`. -/
theorem diffuseSkyFn_shadow_lower {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) :
    1 / 2 + 0.252271 * (1 - π / 2) ≤ diffuseSkyFn γ 0.252271 ∧ 0.356 < diffuseSkyFn γ 0.252271 := by
  have hpi := Real.pi_lt_d6
  obtain ⟨hf, -⟩ := diffuseSlopeFn_bounds h0 (by linarith [Real.pi_pos])
  have hr := (skyViewFraction_bounds γ).2.2 h0 h1
  rw [diffuseSkyFn_real']
  constructor <;> nlinarith

/-- B: sunlit (`N = N(K_b)`, `K_b ∈ [0, 1]`), `γ ∈ [0, π/2]`: `F ≥ 1/2 + 0.00263 (1 - π/2) > 0.498`. -/
theorem diffuseSkyFn_sunlit_lower {γ kb : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) (hk0 : 0 ≤ kb) (hk1 : kb ≤ 1) :
    1 / 2 + 0.00263 * (1 - π / 2) ≤ diffuseSkyFn γ (diffuseNSunlit kb) ∧
      0.498 < diffuseSkyFn γ (diffuseNSunlit kb) := by
  have hpi := Real.pi_lt_d6
  obtain ⟨hf, hf0⟩ := diffuseSlopeFn_bounds h0 (by linarith [Real.pi_pos])
  obtain ⟨-, hN⟩ := diffuseNSunlit_bounds hk0 hk1
  have hr := (skyViewFraction_bounds γ).2.2 h0 h1
  -- f ≤ 0 and N ≤ 0.00263 give f N ≥ 0.00263 f
  have hfN : 0.00263 * diffuseSlopeFn γ ≤ diffuseNSunlit kb * diffuseSlopeFn γ := by nlinarith
  rw [diffuseSkyFn_real']
  constructor <;> nlinarith

/-! ## Sun-surface azimuth difference -/

@[eemt_bridge] theorem sunSurfaceAzimuthDiff_real' (a0 an : ℝ) :
    sunSurfaceAzimuthDiff a0 an =
      if π < a0 - an then a0 - an - 2.0 * π else if a0 - an < -π then a0 - an + 2.0 * π else a0 - an := rfl

@[eemt_bridge] theorem sunSurfaceAzimuthDiff_real (a0 an : ℝ) :
    sunSurfaceAzimuthDiff a0 an =
      if π < a0 - an then a0 - an - 2 * π else if a0 - an < -π then a0 - an + 2 * π else a0 - an := by
  rw [sunSurfaceAzimuthDiff_real']; norm_num

/-- B: for `A₀, A_N ∈ [0, 2π]`: `A_LN ∈ [-π, π]`. -/
theorem sunSurfaceAzimuthDiff_bounds {a0 an : ℝ} (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 2 * π) (hn0 : 0 ≤ an)
    (hn1 : an ≤ 2 * π) : -π ≤ sunSurfaceAzimuthDiff a0 an ∧ sunSurfaceAzimuthDiff a0 an ≤ π := by
  rw [sunSurfaceAzimuthDiff_real]
  split_ifs with h1 h2 <;> constructor <;> linarith

/-- E: the wrap changes the angle by a multiple of `2π`: `cos A_LN = cos(A₀ - A_N)`. -/
theorem cos_sunSurfaceAzimuthDiff (a0 an : ℝ) :
    Real.cos (sunSurfaceAzimuthDiff a0 an) = Real.cos (a0 - an) := by
  rw [sunSurfaceAzimuthDiff_real]
  split_ifs
  · exact Real.cos_sub_two_pi _
  · exact Real.cos_add_two_pi _
  · rfl

/-- X: frame invariance: angles converted consistently to the frame `π - ·` give the same
`cos A_LN`. -/
theorem cos_sunSurfaceAzimuthDiff_frame (a0 an : ℝ) :
    Real.cos (sunSurfaceAzimuthDiff (π - a0) (π - an)) = Real.cos (sunSurfaceAzimuthDiff a0 an) := by
  rw [cos_sunSurfaceAzimuthDiff, cos_sunSurfaceAzimuthDiff, show π - a0 - (π - an) = -(a0 - an) by ring,
    Real.cos_neg]

/-! ## Diffuse on the inclined surface: sunlit, low sun, shadow -/

@[eemt_bridge] theorem diffuseTiltedSunlit_real' (dhc γ kb s0 h : ℝ) :
    diffuseTiltedSunlit dhc γ kb s0 h =
      dhc * (diffuseSkyFn γ (diffuseNSunlit kb) * (1.0 - kb) + kb * s0 / Real.sin h) := rfl

@[eemt_bridge] theorem diffuseTiltedSunlit_real (dhc γ kb s0 h : ℝ) :
    diffuseTiltedSunlit dhc γ kb s0 h =
      dhc * (diffuseSkyFn γ (diffuseNSunlit kb) * (1 - kb) + kb * s0 / Real.sin h) := by
  rw [diffuseTiltedSunlit_real']; norm_num

/-- B: for `D_hc ≥ 0`, `K_b ∈ [0, 1]`, `s₀ ≥ 0`, `0 < h₀ ≤ π/2`, `γ ∈ [0, π/2]`: `D_ic ≥ 0`. -/
theorem diffuseTiltedSunlit_nonneg {dhc γ kb s0 h : ℝ} (hd : 0 ≤ dhc) (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2)
    (hk0 : 0 ≤ kb) (hk1 : kb ≤ 1) (hs : 0 ≤ s0) (hh0 : 0 < h) (hh1 : h ≤ π / 2) :
    0 ≤ diffuseTiltedSunlit dhc γ kb s0 h := by
  have hF := (diffuseSkyFn_sunlit_lower h0 h1 hk0 hk1).2
  have hsin := Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith [Real.pi_pos])
  rw [diffuseTiltedSunlit_real]
  apply mul_nonneg hd
  have : 0 ≤ kb * s0 / Real.sin h := by positivity
  nlinarith

/-- L: `γ = 0` and `s₀ = sin h₀` (`0 < h₀ < π`): `D_ic = D_hc ((1 - K_b) + K_b) = D_hc`. -/
theorem diffuseTiltedSunlit_flat {dhc kb h : ℝ} (h0 : 0 < h) (hpi : h < π) :
    diffuseTiltedSunlit dhc 0 kb (Real.sin h) h = dhc := by
  have := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  rw [diffuseTiltedSunlit_real, diffuseSkyFn_zero]
  field_simp; ring

/-- L: `K_b = 0`: `D_ic = D_hc (r_i + 0.00263 f(γ))`. -/
theorem diffuseTiltedSunlit_kb_zero (dhc γ s0 h : ℝ) :
    diffuseTiltedSunlit dhc γ 0 s0 h = dhc * (skyViewFraction γ + 0.00263 * diffuseSlopeFn γ) := by
  rw [diffuseTiltedSunlit_real, diffuseSkyFn_real', diffuseNSunlit_real']; ring

@[eemt_bridge] theorem diffuseTiltedLowSun_real' (dhc γ kb aln h : ℝ) :
    diffuseTiltedLowSun dhc γ kb aln h = dhc * (diffuseSkyFn γ (diffuseNLowSun kb) * (1.0 - kb) +
      kb * Real.sin γ * Real.cos aln / (0.1 - 0.008 * h)) := rfl

@[eemt_bridge] theorem diffuseTiltedLowSun_real (dhc γ kb aln h : ℝ) :
    diffuseTiltedLowSun dhc γ kb aln h = dhc * (diffuseSkyFn γ (diffuseNSunlit kb) * (1 - kb) +
      kb * Real.sin γ * Real.cos aln / (0.1 - 0.008 * h)) := by
  rw [diffuseTiltedLowSun_real', ← diffuseNSunlit_eq_lowSun]; norm_num

/-- The low-sun denominator: for `h₀ ≤ 0.1`, `0.1 - 0.008 h₀ ≥ 0.0992 > 0` (linear arithmetic, no
project definition): a helper of `diffuseTiltedLowSun_wd`. -/
@[eemt_helper] theorem lowSun_denom_pos {h : ℝ} (h1 : h ≤ 0.1) :
    0.0992 ≤ 0.1 - 0.008 * h ∧ 0 < 0.1 - 0.008 * h := by
  constructor <;> linarith

/-- W: for `h₀ ≤ 0.1` (in particular on `[0, 0.1]`) the low-sun kernel's quotient is a true one:
its denominator `0.1 - 0.008 h₀` is positive, and the kernel minus its sky term, times the
denominator, is `D_hc K_b sin γ cos A_LN`. -/
theorem diffuseTiltedLowSun_wd {dhc γ kb aln h : ℝ} (h1 : h ≤ 0.1) :
    0 < 0.1 - 0.008 * h ∧
      (diffuseTiltedLowSun dhc γ kb aln h - dhc * (diffuseSkyFn γ (diffuseNLowSun kb) * (1 - kb))) *
          (0.1 - 0.008 * h) = dhc * (kb * Real.sin γ * Real.cos aln) := by
  have hD := (lowSun_denom_pos h1).2
  refine ⟨hD, ?_⟩
  rw [diffuseTiltedLowSun_real', show (1.0 : ℝ) = 1 by norm_num, mul_add, add_sub_cancel_left,
    mul_div_assoc', div_mul_cancel₀ _ hD.ne']

/-- B: for `cos A_LN ≥ 0`, `D_hc ≥ 0`, `K_b ∈ [0, 1]`, `γ ∈ [0, π/2]`, `h₀ ≤ 0.1`: `D_ic ≥ 0`.
(Unconditionally the branch can be negative: registry witness -3.33 W m⁻².) -/
theorem diffuseTiltedLowSun_nonneg {dhc γ kb aln h : ℝ} (hd : 0 ≤ dhc) (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2)
    (hk0 : 0 ≤ kb) (hk1 : kb ≤ 1) (hc : 0 ≤ Real.cos aln) (hh1 : h ≤ 0.1) :
    0 ≤ diffuseTiltedLowSun dhc γ kb aln h := by
  have hF := (diffuseSkyFn_sunlit_lower h0 h1 hk0 hk1).2
  have hsg : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hden := (lowSun_denom_pos hh1).2
  rw [diffuseTiltedLowSun_real]
  apply mul_nonneg hd
  have : 0 ≤ kb * Real.sin γ * Real.cos aln / (0.1 - 0.008 * h) := by positivity
  nlinarith

/-- L: as `γ → 0` the low-sun branch tends to `D_hc (1 - K_b)`, not to `D_hc`: the branch is
discontinuous with the horizontal one. -/
theorem diffuseTiltedLowSun_tendsto_flat (dhc kb aln h : ℝ) :
    Tendsto (fun γ => diffuseTiltedLowSun dhc γ kb aln h) (𝓝 0) (𝓝 (dhc * (1 - kb))) := by
  have e : (fun γ => diffuseTiltedLowSun dhc γ kb aln h) = fun γ => dhc * (((1 + Real.cos γ) / 2 +
      diffuseNSunlit kb * (Real.sin γ - γ * Real.cos γ - π / 2 * (1 - Real.cos γ))) * (1 - kb) +
      kb * Real.sin γ * Real.cos aln / (0.1 - 0.008 * h)) := by
    funext γ; rw [diffuseTiltedLowSun_real, diffuseSkyFn_real]
  have hc : Continuous fun γ : ℝ => dhc * (((1 + Real.cos γ) / 2 +
      diffuseNSunlit kb * (Real.sin γ - γ * Real.cos γ - π / 2 * (1 - Real.cos γ))) * (1 - kb) +
      kb * Real.sin γ * Real.cos aln / (0.1 - 0.008 * h)) := by fun_prop
  rw [e]
  have := hc.tendsto 0
  simpa using this

/-- `d (1 - k) ≠ d` for `d ≠ 0`, `k ≠ 0` (no project definition): a helper of
`diffuseTiltedLowSun_flat_ne`. -/
@[eemt_helper] theorem mul_one_sub_ne_self {dhc kb : ℝ} (hd : dhc ≠ 0) (hk : kb ≠ 0) :
    dhc * (1 - kb) ≠ dhc := by
  intro h
  have : dhc * kb = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hd h1
  · exact hk h1

/-- L (companion): when `D_hc ≠ 0` and `K_b ≠ 0`, the low-sun kernel does NOT tend to `D_hc` as
`γ → 0` (its limit is `D_hc (1 - K_b)`, `diffuseTiltedLowSun_tendsto_flat`). -/
theorem diffuseTiltedLowSun_flat_ne {dhc kb aln h : ℝ} (hd : dhc ≠ 0) (hk : kb ≠ 0) :
    ¬ Tendsto (fun γ => diffuseTiltedLowSun dhc γ kb aln h) (𝓝 0) (𝓝 dhc) := fun ht =>
  mul_one_sub_ne_self hd hk (tendsto_nhds_unique (diffuseTiltedLowSun_tendsto_flat dhc kb aln h) ht)

@[eemt_bridge] theorem diffuseTiltedShadow_real' (dhc γ : ℝ) :
    diffuseTiltedShadow dhc γ = dhc * (skyViewFraction γ + diffuseSlopeFn γ * 0.252271) := rfl

@[eemt_bridge] theorem diffuseTiltedShadow_real (dhc γ : ℝ) :
    diffuseTiltedShadow dhc γ = dhc * diffuseSkyFn γ 0.252271 := by
  rw [diffuseTiltedShadow_real', diffuseSkyFn_real']; ring

/-- B: for `D_hc ≥ 0`, `γ ∈ [0, π/2]`: `0.356 D_hc ≤ D_ic ≤ D_hc`. -/
theorem diffuseTiltedShadow_bounds {dhc γ : ℝ} (hd : 0 ≤ dhc) (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) :
    0.356 * dhc ≤ diffuseTiltedShadow dhc γ ∧ diffuseTiltedShadow dhc γ ≤ dhc := by
  have hF := (diffuseSkyFn_shadow_lower h0 h1).2
  obtain ⟨-, hf0⟩ := diffuseSlopeFn_bounds h0 (by linarith [Real.pi_pos])
  have hr := (skyViewFraction_bounds γ).2.1
  have hF1 : diffuseSkyFn γ 0.252271 ≤ 1 := by rw [diffuseSkyFn_real']; nlinarith
  rw [diffuseTiltedShadow_real]
  constructor <;> nlinarith

/-- M: for `D_hc > 0`, `γ ↦ D_ic` is strictly decreasing on `[0, π/2]`. -/
theorem diffuseTiltedShadow_strictAntiOn {dhc : ℝ} (hd : 0 < dhc) :
    StrictAntiOn (fun γ => diffuseTiltedShadow dhc γ) (Set.Icc 0 (π / 2)) := by
  intro a ha b hb hab
  have hpi := Real.pi_pos
  have hr := skyViewFraction_strictAntiOn ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
  have hf := diffuseSlopeFn_strictAntiOn ha hb hab
  simp only [diffuseTiltedShadow_real']
  apply mul_lt_mul_of_pos_left _ hd
  simp only at hf
  linarith

/-- L: `γ = 0`: `D_ic = D_hc`. -/
theorem diffuseTiltedShadow_flat (dhc : ℝ) : diffuseTiltedShadow dhc 0 = dhc := by
  rw [diffuseTiltedShadow_real, diffuseSkyFn_zero, mul_one]

/-! ## Reflected and global irradiance on the inclined surface -/

@[eemt_bridge] theorem reflectedTilted_real' (rho ghc γ : ℝ) :
    reflectedTilted rho ghc γ = rho * ghc * (1.0 - Real.cos γ) / 2.0 := rfl

@[eemt_bridge] theorem reflectedTilted_real (rho ghc γ : ℝ) :
    reflectedTilted rho ghc γ = rho * ghc * groundViewFraction γ := by
  rw [reflectedTilted_real', groundViewFraction_real]; norm_num; ring

/-- B: for `ρ ∈ [0, 1]`, `G_hc ≥ 0`, `γ ∈ [0, π/2]`: `0 ≤ R_i ≤ ρ G_hc / 2`. -/
theorem reflectedTilted_bounds {rho ghc γ : ℝ} (hr0 : 0 ≤ rho) (hg : 0 ≤ ghc) (h0 : 0 ≤ γ) (h1 : γ ≤ π / 2) :
    0 ≤ reflectedTilted rho ghc γ ∧ reflectedTilted rho ghc γ ≤ rho * ghc / 2 := by
  obtain ⟨hg0, -, hg2⟩ := groundViewFraction_bounds γ
  have := hg2 h0 h1
  have hrg := mul_nonneg hr0 hg
  rw [reflectedTilted_real]
  constructor <;> nlinarith

/-- L: `R_i = 0` at `γ = 0`. -/
theorem reflectedTilted_flat (rho ghc : ℝ) : reflectedTilted rho ghc 0 = 0 := by
  rw [reflectedTilted_real, groundViewFraction_zero, mul_zero]

/-- M: for `G_hc ≥ 0`: `R_i` is monotone in `ρ` (any `γ`) and in `γ` on `[0, π]` (`ρ ≥ 0`). -/
theorem reflectedTilted_mono {ghc : ℝ} (hg : 0 ≤ ghc) :
    (∀ γ, Monotone fun rho => reflectedTilted rho ghc γ) ∧
      (∀ rho, 0 ≤ rho → MonotoneOn (fun γ => reflectedTilted rho ghc γ) (Set.Icc 0 π)) := by
  refine ⟨fun γ a b hab => ?_, fun rho hr a ha b hb hab => ?_⟩
  · have := (groundViewFraction_bounds γ).1
    simp only [reflectedTilted_real]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hg) this
  · have hc := Real.strictAntiOn_cos.antitoneOn ha hb hab
    simp only [reflectedTilted_real, groundViewFraction_real]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr hg)
    linarith

/-- `R_i` as an irradiance. -/
noncomputable def reflectedTiltedQ (rho : ℝ) (ghc : EEMT.Units.Qty EEMT.Units.Dim.energyFlux) (γ : ℝ) :
    EEMT.Units.Qty EEMT.Units.Dim.energyFlux := (rho * groundViewFraction γ) • ghc

/-- U: `[1] · [W m⁻²] · [1] = [W m⁻²]`. -/
@[eemt_unit_bridge] theorem reflectedTilted_units (rho ghc γ : ℝ) :
    (reflectedTiltedQ rho (EEMT.Units.Qty.of ghc EEMT.Units.wPerM2) γ).valIn EEMT.Units.wPerM2 =
      reflectedTilted rho ghc γ := by
  have := EEMT.Units.wPerM2.pos.ne'
  simp only [reflectedTiltedQ, EEMT.Units.Qty.valIn, EEMT.Units.Qty.smul_si, EEMT.Units.Qty.of_si,
    reflectedTilted_real]
  field_simp

@[eemt_bridge] theorem globalTilted_real' (b d r : ℝ) : globalTilted b d r = b + d + r := rfl
@[eemt_bridge] theorem globalTilted_real (bhc dhc kb rho ghc γ s0 h : ℝ) :
    globalTilted (beamTilted bhc s0 h) (diffuseTiltedSunlit dhc γ kb s0 h) (reflectedTilted rho ghc γ) =
      beamTilted bhc s0 h + diffuseTiltedSunlit dhc γ kb s0 h + rho * ghc * groundViewFraction γ := by
  rw [globalTilted_real', reflectedTilted_real]

/-- B: non-negative components give a non-negative sum; the beam part alone is at most `G₀`
(`beamTilted_bounds`). -/
theorem globalTilted_nonneg {b d r : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r) : 0 ≤ globalTilted b d r := by
  rw [globalTilted_real']; linarith

/-- U: the sum of three W m⁻² quantities. -/
@[eemt_unit_bridge] theorem globalTilted_units (b d r : ℝ) :
    (EEMT.Units.Qty.of b EEMT.Units.wPerM2 + EEMT.Units.Qty.of d EEMT.Units.wPerM2 +
      EEMT.Units.Qty.of r EEMT.Units.wPerM2).valIn EEMT.Units.wPerM2 = globalTilted b d r := by
  have := EEMT.Units.wPerM2.pos.ne'
  simp only [EEMT.Units.Qty.valIn, EEMT.Units.Qty.add_si, EEMT.Units.Qty.of_si, globalTilted_real']
  field_simp

/-- L: on a horizontal surface (`γ = 0`, `s₀ = sin h₀`, `0 < h₀ < π`): `G_ic = B_hc + D_hc`. -/
theorem globalTilted_flat {bhc dhc kb rho ghc h : ℝ} (h0 : 0 < h) (hpi : h < π) :
    globalTilted (beamTilted bhc (Real.sin h) h) (diffuseTiltedSunlit dhc 0 kb (Real.sin h) h)
      (reflectedTilted rho ghc 0) = bhc + dhc := by
  rw [globalTilted_real', (beamTilted_limits bhc (Real.sin h) h).2.2 h0 hpi,
    diffuseTiltedSunlit_flat h0 hpi, reflectedTilted_flat, add_zero]

/-! ## Horizontal-surface branch (`radiation.horizontal_branch_predicate`, SDR-021 A) -/

@[eemt_bridge] theorem flatSlope_real' (γ : ℝ) : flatSlope γ = if γ < 0.0 ∨ 0.0 < γ then 0.0 else 1.0 := rfl
@[eemt_bridge] theorem flatSlope_real (γ : ℝ) : flatSlope γ = if γ = 0 then 1 else 0 := by
  rw [flatSlope_real']
  by_cases h : γ = 0
  · subst h; norm_num
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [ite_eq_left (Or.inl (by norm_num; exact h'))]; norm_num
    · rw [ite_eq_left (Or.inr (by norm_num; exact h'))]; norm_num

@[eemt_bridge] theorem grassFlat_real (acell γ : ℝ) : grassFlat acell γ = if acell = 0 then 1 else flatSlope γ := by
  show (if acell < 0.0 ∨ 0.0 < acell then flatSlope γ else 1.0) = _
  by_cases h : acell = 0
  · subst h; norm_num
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [ite_eq_left (Or.inl (by norm_num; exact h'))]
    · rw [ite_eq_left (Or.inr (by norm_num; exact h'))]

/-- L (GRASS): an aspect cell 0 with slope `γ > 0`, lit (`s₀ > 0`, `h₀ > 0`), receives the
horizontal beam `B_hc` (not `B_hc s₀ / sin h₀`) and no reflected term. -/
theorem grass_aspect0_branch {γ bhc s0 h rho ghc : ℝ} (hs : 0 < s0) (hh : 0 < h) :
    grassBeam 0 γ bhc s0 h = bhc ∧ grassReflected 0 γ rho ghc = 0 := by
  have hg : grassFlat (0 : ℝ) γ = 1 := by rw [grassFlat_real, ite_eq_left rfl]
  constructor
  · show (if s0 ≤ 0.0 ∨ h ≤ 0.0 then 0.0 else if 0.5 < grassFlat 0 γ then bhc else bhc * s0 / Real.sin h) = bhc
    rw [hg, ite_eq_right (by norm_num; exact ⟨hs, hh⟩), ite_eq_left (by norm_num)]
  · show (if 0.5 < grassFlat 0 γ then 0.0 else reflectedTilted rho ghc γ) = 0
    rw [hg, ite_eq_left (by norm_num)]; norm_num

/-- E: on a truly horizontal surface (`γ = 0`, `s₀ = sin h₀`, `0 < h₀ < π`) the inclined formulas
agree with the horizontal ones: `B_ic = B_hc`, `D_ic = D_hc`, `R_i = 0`. -/
theorem flat_inclined_eq_horizontal {bhc dhc kb rho ghc h : ℝ} (h0 : 0 < h) (hpi : h < π) :
    flatSlope (0 : ℝ) = 1 ∧ beamTilted bhc (Real.sin h) h = bhc ∧
      diffuseTiltedSunlit dhc 0 kb (Real.sin h) h = dhc ∧ reflectedTilted rho ghc 0 = 0 := by
  refine ⟨by rw [flatSlope_real, ite_eq_left rfl], (beamTilted_limits bhc (Real.sin h) h).2.2 h0 hpi,
    diffuseTiltedSunlit_flat h0 hpi, reflectedTilted_flat rho ghc⟩

/-- X: GRASS and rsun select the same branch for `γ = 0` and for `|γ| ≥ 1e-6` with aspect cell
`≠ 0`; they differ for `0 < |γ| < 1e-6` (rsun flat, GRASS and the canonical predicate not) and for
aspect cell 0 with `γ > 0` (GRASS flat, rsun and the canonical predicate not). -/
theorem horizontalBranch_grass_rsun :
    (∀ acell : ℝ, grassFlat acell 0 = 1 ∧ Legacy.rsunFlat (0 : ℝ) = 1 ∧ flatSlope (0 : ℝ) = 1) ∧
    (∀ acell γ : ℝ, acell ≠ 0 → 0.000001 ≤ |γ| →
      grassFlat acell γ = 0 ∧ Legacy.rsunFlat γ = 0 ∧ flatSlope γ = 0) ∧
    (grassFlat (90 : ℝ) 0.0000001 = 0 ∧ Legacy.rsunFlat (0.0000001 : ℝ) = 1) ∧
    (grassFlat (0 : ℝ) 0.1 = 1 ∧ Legacy.rsunFlat (0.1 : ℝ) = 0 ∧ flatSlope (0.1 : ℝ) = 0) := by
  have rsun : ∀ γ : ℝ, Legacy.rsunFlat γ = if |γ| < 0.000001 then 1 else 0 := by
    intro γ; show (if |γ| < 0.000001 then (1.0 : ℝ) else 0.0) = _; norm_num
  refine ⟨fun acell => ⟨?_, ?_, ?_⟩, fun acell γ ha hg => ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [grassFlat_real]; split_ifs <;> simp [flatSlope_real]
  · rw [rsun]; norm_num
  · rw [flatSlope_real]; simp
  · have hγ : γ ≠ 0 := by intro h; rw [h] at hg; norm_num at hg
    rw [grassFlat_real, ite_eq_right ha, flatSlope_real, ite_eq_right hγ]
  · rw [rsun, ite_eq_right (not_lt.2 hg)]
  · have hγ : γ ≠ 0 := by intro h; rw [h] at hg; norm_num at hg
    rw [flatSlope_real, ite_eq_right hγ]
  · rw [grassFlat_real, ite_eq_right (by norm_num), flatSlope_real, ite_eq_right (by norm_num)]
  · rw [rsun, abs_of_pos (by norm_num)]; norm_num
  · rw [grassFlat_real, ite_eq_left rfl]
  · rw [rsun, abs_of_pos (by norm_num)]; norm_num
  · rw [flatSlope_real, ite_eq_right (by norm_num)]

/-- Divergence (SDR-021 A, rsun `radiation.rs:119`): rsun's `|γ| < 1e-6` test calls a slope of
`1e-7` rad flat; the canonical predicate (slope = 0) does not. -/
@[eemt_divergence] theorem rsunFlat_ne_flatSlope :
    Legacy.rsunFlat (0.0000001 : ℝ) ≠ flatSlope (0.0000001 : ℝ) := by
  rw [(horizontalBranch_grass_rsun).2.2.1.2, flatSlope_real, ite_eq_right (by norm_num)]; norm_num

/-! ## Notebook slope factor (`radiation.nb_slope_radiation_factor`, SDR-026 A) -/

@[eemt_bridge] theorem nbSlopeFactor_real' (h β a an : ℝ) :
    nbSlopeFactor h β a an =
      if 0.0 < h then
        (if Real.sin h * Real.cos β + Real.cos h * Real.sin β * Real.cos (an - a) < 0.0 then 0.0
         else (Real.sin h * Real.cos β + Real.cos h * Real.sin β * Real.cos (an - a)) / Real.sin h)
      else 0.0 := rfl

@[eemt_bridge] theorem nbSlopeFactor_real (h β a an : ℝ) :
    nbSlopeFactor h β a an =
      if 0 < h then max 0 (Real.sin h * Real.cos β + Real.cos h * Real.sin β * Real.cos (an - a)) / Real.sin h
      else 0 := by
  rw [nbSlopeFactor_real']
  by_cases h1 : (0 : ℝ) < h
  · rw [ite_eq_left (by norm_num; exact h1), ite_eq_left h1]
    by_cases h2 : Real.sin h * Real.cos β + Real.cos h * Real.sin β * Real.cos (an - a) < 0
    · rw [ite_eq_left (by norm_num; exact h2), max_eq_left h2.le, zero_div]; norm_num
    · rw [ite_eq_right (by norm_num; exact not_lt.1 h2), max_eq_right (not_lt.1 h2)]
  · rw [ite_eq_right (by norm_num; exact not_lt.1 h1), ite_eq_right h1]; norm_num

/-- X: feeding the South-origin azimuth `A_N - π` equals rotating the aspect by `π`:
`f(h, β, a, A - π) = f(h, β, a + π, A)`. -/
theorem nbSlopeFactor_frame (h β a an : ℝ) :
    nbSlopeFactor h β a (an - π) = nbSlopeFactor h β (a + π) an := by
  rw [nbSlopeFactor_real', nbSlopeFactor_real', show an - π - a = an - (a + π) by ring]

/-- SDR-026 A, by definition: the notebook (`02_solar_topography.ipynb` cell 8) computes the
factor for the aspect rotated by `π`. `Legacy.nbSlopeFactor h β a an` is defined as
`nbSlopeFactor h β a (an - π)`, so this is `nbSlopeFactor_frame` after unfolding: a bridge, not a
separately counted divergence (the frame fact is counted once, as the X property; the counted
divergence is `legacy_nbSlopeFactor_witness`). -/
@[eemt_bridge] theorem legacy_nbSlopeFactor_eq_rotated (h β a an : ℝ) :
    Legacy.nbSlopeFactor h β a an = nbSlopeFactor h β (a + π) an := by
  show nbSlopeFactor h β a (an - π) = _
  exact nbSlopeFactor_frame h β a an

/-- Divergence witness (SDR-026 A): a north-facing 30° slope with the sun due south at 30°
altitude receives 0 (grazing) in the compass frame, but `√3` (as if south-facing) in the
notebook's frame. -/
@[eemt_divergence] theorem legacy_nbSlopeFactor_witness :
    nbSlopeFactor (π / 6) (π / 6) 0 π = 0 ∧ Legacy.nbSlopeFactor (π / 6) (π / 6) 0 π = Real.sqrt 3 := by
  have hpi := Real.pi_pos
  constructor
  · rw [nbSlopeFactor_real, ite_eq_left (by positivity), sub_zero, Real.cos_pi]
    have : Real.sin (π / 6) * Real.cos (π / 6) + Real.cos (π / 6) * Real.sin (π / 6) * -1 = 0 := by ring
    rw [this, max_self, zero_div]
  · show nbSlopeFactor (π / 6) (π / 6) 0 (π - π) = _
    rw [nbSlopeFactor_real, ite_eq_left (by positivity), sub_self, sub_zero, Real.cos_zero,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [max_eq_right (by nlinarith)]
    field_simp
    nlinarith

/-! ## Documented forms: slope/flat ratio, Linke turbidity -/

@[eemt_bridge] theorem slopeFlatRatio_real' (a b : ℝ) : slopeFlatRatio a b = a / b := rfl
@[eemt_bridge] theorem slopeFlatRatio_real (a b : ℝ) : slopeFlatRatio a b = a * b⁻¹ := by
  rw [slopeFlatRatio_real', div_eq_mul_inv]

/-- U: a ratio of two irradiations of the same dimension is dimensionless, and does not depend on
the unit (J m⁻² or Wh m⁻²) both are read in. -/
@[eemt_unit_bridge] theorem slopeFlatRatio_units (a b : ℝ) :
    (EEMT.Units.Qty.of a EEMT.Units.jPerM2 / EEMT.Units.Qty.of b EEMT.Units.jPerM2 :
        EEMT.Units.Qty (EEMT.Units.Dim.energyPerArea - EEMT.Units.Dim.energyPerArea)).si = slopeFlatRatio a b ∧
      (EEMT.Units.Qty.of a EEMT.Units.whPerM2 / EEMT.Units.Qty.of b EEMT.Units.whPerM2 :
        EEMT.Units.Qty (EEMT.Units.Dim.energyPerArea - EEMT.Units.Dim.energyPerArea)).si = slopeFlatRatio a b := by
  have h1 := EEMT.Units.jPerM2.pos.ne'
  have h2 := EEMT.Units.whPerM2.pos.ne'
  simp only [EEMT.Units.Qty.div_si, EEMT.Units.Qty.of_si, slopeFlatRatio_real']
  constructor <;> rw [mul_div_mul_right _ _ (by assumption)]

/-- L: `I_slope = I_flat > 0` gives 1. -/
theorem slopeFlatRatio_self {b : ℝ} (hb : 0 < b) : slopeFlatRatio b b = 1 := by
  rw [slopeFlatRatio_real', div_self hb.ne']

/-- W: for `I_flat > 0` the kernel is a true quotient (`Float` division by 0 is kept out of the
vectors: domain `I_flat ≥ 1`). -/
theorem slopeFlatRatio_wd {a b : ℝ} (hb : 0 < b) : slopeFlatRatio a b * b = a := by
  rw [slopeFlatRatio_real', div_mul_cancel₀ _ hb.ne']

@[eemt_bridge] theorem linkeTurbidity_real' (a b : ℝ) : linkeTurbidity a b = a / b := rfl
@[eemt_bridge] theorem linkeTurbidity_real (a b : ℝ) : linkeTurbidity a b = a * b⁻¹ := by
  rw [linkeTurbidity_real', div_eq_mul_inv]

/-- B (restated for SDR-069 A): the default Linke factor, now 1.9, lies in the accepted range
`[1, 8]`. A literal check of the constant; the ratio form carries no theorem while unsourced. -/
theorem defaultLinke_mem : (1 : ℝ) ≤ defaultLinke ∧ (defaultLinke : ℝ) ≤ 8 := by
  show (1 : ℝ) ≤ 1.9 ∧ (1.9 : ℝ) ≤ 8
  constructor <;> norm_num

/-- SDR-069 A, a literal record: the legacy default 3.0 (`rsun/rsun-core/src/types.rs:16` on
master, the pipelines) is not the canonical 1.9. It holds by the literals alone, so it is a bridge
(unfolding of the two constants), not a counted divergence. -/
@[eemt_bridge] theorem legacy_defaultLinke_ne : (Legacy.defaultLinke : ℝ) ≠ defaultLinke := by
  show (3.0 : ℝ) ≠ 1.9
  norm_num

/-! ## Bridges of the remaining documented kernels (no planned properties) -/

@[eemt_bridge] theorem docReflectedTerrain_real' (rho a b f : ℝ) :
    docReflectedTerrain rho a b f = rho * (a + b) * f := rfl
@[eemt_bridge] theorem docReflectedTerrain_real (rho a b f : ℝ) :
    docReflectedTerrain rho a b f = rho * a * f + rho * b * f := by
  rw [docReflectedTerrain_real']; ring

@[eemt_bridge] theorem linkeEstimate_real' (lat z mo : ℝ) :
    linkeEstimate lat z mo =
      if linkeEstimateRaw lat z mo < 1.0 then 1.0
      else if 8.0 < linkeEstimateRaw lat z mo then 8.0 else linkeEstimateRaw lat z mo := rfl

@[eemt_bridge] theorem linkeEstimate_real (lat z mo : ℝ) :
    linkeEstimate lat z mo = max 1 (min 8 (linkeEstimateRaw lat z mo)) := by
  rw [linkeEstimate_real']
  by_cases h1 : linkeEstimateRaw lat z mo < 1
  · rw [ite_eq_left (by norm_num; exact h1), min_eq_right (by linarith), max_eq_left h1.le]; norm_num
  · rw [ite_eq_right (by norm_num; exact not_lt.1 h1)]
    by_cases h2 : 8 < linkeEstimateRaw lat z mo
    · rw [ite_eq_left (by norm_num; exact h2), min_eq_left h2.le, max_eq_right (by norm_num)]; norm_num
    · rw [ite_eq_right (by norm_num; exact not_lt.1 h2), min_eq_right (not_lt.1 h2),
        max_eq_right (not_lt.1 h1)]

@[eemt_bridge] theorem qcAnnualInRange_real' (x : ℝ) :
    qcAnnualInRange x = if 1000.0 < x ∧ x < 9000.0 then 1.0 else 0.0 := rfl
@[eemt_bridge] theorem qcAnnualInRange_real (x : ℝ) :
    qcAnnualInRange x = if 1000 < x ∧ x < 9000 then 1 else 0 := by
  rw [qcAnnualInRange_real']; norm_num

end EEMT.Radiation
