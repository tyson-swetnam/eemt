-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.TerrainHorizon.Slope
/-!
# Aspect: `terrain.aspect_compass`, `terrain.aspect_ccw_east`, `terrain.aspect_rsun_grass_internal`,
`terrain.aspect_kernel_frame`

Kernels `EEMT.Terrain.aspectCompass`, `aspectCcwEast`, `aspectRsunInternal`, `normalDotSun`
(EEMTKernel.TerrainHorizon), canonical forms of SDR-021 A. Frame congruences are stated in
`Real.Angle` (angles modulo 2π); `atan2R y x = Complex.arg (x + y i)` (`EEMTVerify.Atan2`).

Float/ℝ differences (kept out of the vectors): at `p = q = 0` the ℝ value of `aspectCompass` is
`0` but the Float value is `π` for `q = +0` (`atan2(-0, -0) = -π`, wrapped; also `p = -0`) and
`±0` for `q = -0`; `-0.0` inputs; points where
`atan2` returns `-π` in Float and `π` over ℝ (e.g. `atan2(-0, x < 0)`). `aspectCcwEast` guards the
flat cell before `atan2`.
-/
namespace EEMT.Terrain
open Real

@[eemt_helper] theorem atan2R_def (y x : ℝ) : atan2R y x = Complex.arg ⟨x, y⟩ := rfl

/-! ## `wrapTwoPi` -/

@[eemt_bridge] theorem wrapTwoPi_real' (a : ℝ) : wrapTwoPi a =
    if a < 0.0 then (if a + 2.0 * Real.pi < 2.0 * Real.pi then a + 2.0 * Real.pi else 0.0)
    else a := rfl

@[eemt_bridge] theorem wrapTwoPi_real (a : ℝ) : wrapTwoPi a = if a < 0 then a + 2 * π else a := by
  rw [wrapTwoPi_real']
  split_ifs with h1 h2 <;> norm_num at * <;> linarith

@[eemt_helper] theorem wrapTwoPi_coe (a : ℝ) : ((wrapTwoPi a : ℝ) : Real.Angle) = a := by
  rw [wrapTwoPi_real]; split_ifs
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  · rfl

@[eemt_helper] theorem wrapTwoPi_range {a : ℝ} (h1 : -π < a) (h2 : a ≤ π) :
    0 ≤ wrapTwoPi a ∧ wrapTwoPi a < 2 * π := by
  rw [wrapTwoPi_real]; split_ifs with h <;> constructor <;> linarith [Real.pi_pos]

@[eemt_helper] theorem sin_wrapTwoPi (a : ℝ) : Real.sin (wrapTwoPi a) = Real.sin a := by
  rw [wrapTwoPi_real]; split_ifs
  · exact Real.sin_add_two_pi a
  · rfl

@[eemt_helper] theorem cos_wrapTwoPi (a : ℝ) : Real.cos (wrapTwoPi a) = Real.cos a := by
  rw [wrapTwoPi_real]; split_ifs
  · exact Real.cos_add_two_pi a
  · rfl

/-- Two reals with the same angle, one in `(0, 2π]` and one in `[0, 2π)`, are equal unless the
second is `0` and the first `2π`. -/
@[eemt_helper] theorem eq_of_coe_eq_of_range {x c : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 2 * π)
    (hc0 : 0 ≤ c) (hc1 : c < 2 * π) (h : (x : Real.Angle) = c) :
    x = if c = 0 then 2 * π else c := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hpi := Real.pi_pos
  have h1 : (-1 : ℝ) < k := by
    by_contra hcon; have := not_lt.mp hcon; nlinarith
  have h2 : (k : ℝ) ≤ 1 := by
    by_contra hcon; have := not_le.mp hcon; nlinarith
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k ≤ 1 := by exact_mod_cast h2
  interval_cases k
  · have hxc : x = c := by simp at hk; linarith
    split_ifs with hc
    · linarith
    · exact hxc
  · have hxc : x = c + 2 * π := by simp at hk; linarith
    have hc : c = 0 := by linarith
    simp [hc] at hxc ⊢; exact hxc

/-- A real in `[0, 2π)` whose angle is `0` is `0`. -/
@[eemt_helper] theorem eq_zero_of_coe_eq_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 2 * π)
    (h : (c : Real.Angle) = 0) : c = 0 := by
  rw [← Real.Angle.coe_zero, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have hpi := Real.pi_pos
  have h1 : (-1 : ℝ) < k := by
    by_contra hcon; have := not_lt.mp hcon; nlinarith
  have h2 : (k : ℝ) < 1 := by
    by_contra hcon; have := not_lt.mp hcon; nlinarith
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  subst hk0
  simpa using hk

/-! ## `terrain.aspect_compass` -/

@[eemt_bridge] theorem aspectCompass_real' (p q : ℝ) :
    aspectCompass p q = wrapTwoPi (atan2R (-p) (-q)) := rfl

@[eemt_bridge] theorem aspectCompass_real (p q : ℝ) :
    aspectCompass p q =
      if Complex.arg ⟨-q, -p⟩ < 0 then Complex.arg ⟨-q, -p⟩ + 2 * π else Complex.arg ⟨-q, -p⟩ := by
  rw [aspectCompass_real', wrapTwoPi_real, atan2R_def]

@[eemt_helper] theorem cpx_ne_zero {x y : ℝ} (h : 0 < x * x + y * y) : (⟨x, y⟩ : ℂ) ≠ 0 := by
  intro hz
  have h1 : x = 0 := by simpa using congrArg Complex.re hz
  have h2 : y = 0 := by simpa using congrArg Complex.im hz
  subst h1; subst h2; simp at h

@[eemt_helper] theorem norm_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x * x + y * y) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only; ring_nf

/-- W: the kernel is total; over ℝ it returns `0` at the origin (Float returns `π` there, see the
module header), so callers gate on slope > 0 and every other theorem assumes `p² + q² > 0`. -/
theorem aspectCompass_zero_zero : aspectCompass (0 : ℝ) 0 = 0 := by
  rw [aspectCompass_real', neg_zero, atan2R_zero_zero, wrapTwoPi_real]; simp

/-- B: `0 ≤ c < 2π` for all real `p, q`. -/
theorem aspectCompass_range (p q : ℝ) : 0 ≤ aspectCompass p q ∧ aspectCompass p q < 2 * π := by
  rw [aspectCompass_real']
  exact wrapTwoPi_range (atan2R_mem_Ioc _ _).1 (atan2R_mem_Ioc _ _).2

/-- E: `sin c = -p / √(p² + q²)`. -/
theorem sin_aspectCompass (p q : ℝ) :
    Real.sin (aspectCompass p q) = -p / Real.sqrt (p * p + q * q) := by
  rw [aspectCompass_real', sin_wrapTwoPi, atan2R_def, Complex.sin_arg, norm_mk]
  congr 1; ring_nf

/-- E: `cos c = -q / √(p² + q²)`. -/
theorem cos_aspectCompass {p q : ℝ} (h : 0 < p * p + q * q) :
    Real.cos (aspectCompass p q) = -q / Real.sqrt (p * p + q * q) := by
  have hz : (⟨-q, -p⟩ : ℂ) ≠ 0 := cpx_ne_zero (by nlinarith)
  rw [aspectCompass_real', cos_wrapTwoPi, atan2R_def, Complex.cos_arg hz, norm_mk]
  congr 1; ring_nf

/-- E: `(sin c, cos c) = (-p, -q) / √(p² + q²)`, the unit downslope vector (east, north). -/
theorem aspectCompass_unit_downslope {p q : ℝ} (h : 0 < p * p + q * q) :
    Real.sin (aspectCompass p q) = -p / Real.sqrt (p * p + q * q) ∧
      Real.cos (aspectCompass p q) = -q / Real.sqrt (p * p + q * q) :=
  ⟨sin_aspectCompass p q, cos_aspectCompass h⟩

/-- L: cardinal directions (`g > 0`): north-facing `(0, -g) ↦ 0`, east `(-g, 0) ↦ π/2`,
south `(0, g) ↦ π`, west `(g, 0) ↦ 3π/2`. -/
theorem aspectCompass_cardinals {g : ℝ} (hg : 0 < g) :
    aspectCompass 0 (-g) = 0 ∧ aspectCompass (-g) 0 = π / 2 ∧ aspectCompass 0 g = π ∧
      aspectCompass g 0 = 3 * π / 2 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [aspectCompass_real]
  · have e : (⟨-(-g), -0⟩ : ℂ) = (g : ℂ) := by apply Complex.ext <;> simp
    rw [e, Complex.arg_ofReal_of_nonneg hg.le, ite_eq_right (lt_irrefl 0)]
  · have e : (⟨-0, -(-g)⟩ : ℂ) = (g : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [e, Complex.arg_real_mul _ hg, Complex.arg_I, ite_eq_right (by linarith)]
  · have e : (⟨-g, -0⟩ : ℂ) = ((-g : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [e, Complex.arg_ofReal_of_neg (by linarith), ite_eq_right (by linarith)]
  · have e : (⟨-0, -g⟩ : ℂ) = (g : ℂ) * (-Complex.I) := by apply Complex.ext <;> simp
    rw [e, Complex.arg_real_mul _ hg, Complex.arg_neg_I, ite_eq_left (by linarith)]; ring

/-- `c` as an angle is the argument of the downslope vector. -/
@[eemt_helper] theorem aspectCompass_coe (p q : ℝ) :
    ((aspectCompass p q : ℝ) : Real.Angle) = (Complex.arg ⟨-q, -p⟩ : Real.Angle) := by
  rw [aspectCompass_real', wrapTwoPi_coe, atan2R_def]

/-- L: invariant under `(p, q) ↦ (k p, k q)` for `k > 0`. -/
theorem aspectCompass_smul (p q : ℝ) {k : ℝ} (hk : 0 < k) :
    aspectCompass (k * p) (k * q) = aspectCompass p q := by
  simp only [aspectCompass_real', atan2R_def]
  have e : (⟨-(k * q), -(k * p)⟩ : ℂ) = (k : ℂ) * ⟨-q, -p⟩ := by
    apply Complex.ext <;> simp [mul_neg]
  rw [e, Complex.arg_real_mul _ hk]

/-- L: `(p, q) ↦ (-p, -q)` adds `π` modulo `2π`. -/
theorem aspectCompass_neg {p q : ℝ} (h : 0 < p * p + q * q) :
    ((aspectCompass (-p) (-q) : ℝ) : Real.Angle) = ((aspectCompass p q : ℝ) : Real.Angle) + π := by
  rw [aspectCompass_coe, aspectCompass_coe]
  have e : (⟨-(-q), -(-p)⟩ : ℂ) = -⟨-q, -p⟩ := by apply Complex.ext <;> simp
  rw [e, Complex.arg_neg_coe_angle (cpx_ne_zero (by nlinarith))]

/-- L (honest limit): `c` is not continuous across due north: along `q = -1`, `c(0) = 0` while
`c(p) > π` for every `p > 0`. -/
theorem aspectCompass_not_continuousAt :
    ¬ ContinuousAt (fun p : ℝ => aspectCompass p (-1)) 0 := by
  intro hc
  have h0 : aspectCompass (0 : ℝ) (-1) = 0 := (aspectCompass_cardinals one_pos).1
  have ht := hc.tendsto
  rw [h0] at ht
  have hev : ∀ᶠ p in nhds (0 : ℝ), aspectCompass p (-1) < π := ht (Iio_mem_nhds Real.pi_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt := hball (y := ε / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
  have hneg : Complex.arg ⟨-(-1), -(ε / 2)⟩ < 0 := by
    rw [Complex.arg_neg_iff]; show -(ε / 2) < 0; linarith
  have hgt := Complex.neg_pi_lt_arg (⟨-(-1), -(ε / 2)⟩ : ℂ)
  rw [aspectCompass_real, ite_eq_left hneg] at hlt
  linarith

/-- The four unit gradients have slope `π/4`, far above rsun's flat cut-off. -/
@[eemt_helper] theorem slope_not_flat_of_unit {p q : ℝ}
    (h : (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) :
    ¬ |slopeFromGradient p q| < 1.0e-10 := by
  have hpi := Real.pi_gt_three
  have h1 : p * p + q * q = 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rw [slopeFromGradient_real', h1, Real.sqrt_one, Real.arctan_one,
    abs_of_pos (by positivity)]
  norm_num
  nlinarith

/-- The rsun aspect of a cell with slope ≥ 1e-10. -/
@[eemt_helper] theorem aspectRsunDeg_eq {p q : ℝ} (hs : ¬ |slopeFromGradient p q| < 1.0e-10) :
    Legacy.Terrain.aspectRsunDeg p q =
      if radToDeg (atan2R p (-q)) < 0.0 then radToDeg (atan2R p (-q)) + 360.0
      else radToDeg (atan2R p (-q)) := by
  show (if |slopeFromGradient p q| < (1.0e-10 : ℝ) then (0.0 : ℝ) else _) = _
  rw [ite_eq_right hs]
  rfl

/-- The rsun aspect of a cell with slope ≥ 1e-10 lies in `[0, 360)`. -/
@[eemt_helper] theorem aspectRsunDeg_range {p q : ℝ} (hs : ¬ |slopeFromGradient p q| < 1.0e-10) :
    0 ≤ Legacy.Terrain.aspectRsunDeg p q ∧ Legacy.Terrain.aspectRsunDeg p q < 360 := by
  have hpi := Real.pi_pos
  have h1 := (atan2R_mem_Ioc p (-q)).1
  have h2 := (atan2R_mem_Ioc p (-q)).2
  have e1 : -180 < radToDeg (atan2R p (-q)) := by
    rw [radToDeg_real, mul_div_assoc', lt_div_iff₀ hpi]; nlinarith
  have e2 : radToDeg (atan2R p (-q)) ≤ 180 := by
    rw [radToDeg_real, mul_div_assoc', div_le_iff₀ hpi]; nlinarith
  have h360 : (360.0 : ℝ) = 360 := by norm_num
  have h0 : (0.0 : ℝ) = 0 := by norm_num
  rw [aspectRsunDeg_eq hs, h360, h0]
  split_ifs with hn <;> constructor <;> linarith

@[eemt_helper] theorem degToRad_radToDeg (x : ℝ) : degToRad (radToDeg x) = x := by
  have hpi := Real.pi_pos.ne'
  rw [degToRad_real, radToDeg_real]; field_simp

/-- X (SDR-021, divergence): rsun terrain.rs writes, for a cell with slope ≥ 1e-10, an aspect
whose angle is the negative of the compass aspect: `wrap(atan2(p, -q)) ≡ -c (mod 2π)`. -/
@[eemt_divergence] theorem aspectRsunDeg_coe {p q : ℝ}
    (hs : ¬ |slopeFromGradient p q| < 1.0e-10) :
    ((degToRad (Legacy.Terrain.aspectRsunDeg p q) : ℝ) : Real.Angle) = -((aspectCompass p q : ℝ) : Real.Angle) := by
  have hconj : (⟨-q, p⟩ : ℂ) = (starRingEnd ℂ) ⟨-q, -p⟩ := by apply Complex.ext <;> simp
  rw [aspectCompass_coe, ← Complex.arg_conj_coe_angle, ← hconj, aspectRsunDeg_eq hs]
  split_ifs
  · have h360 : (360.0 : ℝ) * (π / 180) = 2 * π := by
      have : (360.0 : ℝ) = 360 := by norm_num
      rw [this]; ring
    rw [degToRad_real, add_mul, ← degToRad_real, degToRad_radToDeg, atan2R_def, h360,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  · rw [degToRad_radToDeg, atan2R_def]

/-- X (SDR-021): the rsun aspect equals the compass aspect (as angles) iff `c ≡ 0` or `c ≡ π`
(due north or due south). -/
@[eemt_divergence] theorem aspectRsunDeg_eq_iff {p q : ℝ}
    (hs : ¬ |slopeFromGradient p q| < 1.0e-10) :
    ((degToRad (Legacy.Terrain.aspectRsunDeg p q) : ℝ) : Real.Angle) = ((aspectCompass p q : ℝ) : Real.Angle) ↔
      ((aspectCompass p q : ℝ) : Real.Angle) = 0 ∨ ((aspectCompass p q : ℝ) : Real.Angle) = π := by
  rw [aspectRsunDeg_coe hs, Real.Angle.neg_eq_self_iff]

/-- X (SDR-021): witness: an east-facing plane `(p, q) = (-1, 0)` gets rsun aspect 270° while its
compass aspect is 90° (π/2). -/
@[eemt_divergence] theorem aspectRsunDeg_east :
    Legacy.Terrain.aspectRsunDeg (-1) (0 : ℝ) = 270 ∧ aspectCompass (-1) (0 : ℝ) = π / 2 := by
  have hpi := Real.pi_pos
  refine ⟨?_, (aspectCompass_cardinals one_pos).2.1⟩
  rw [aspectRsunDeg_eq (slope_not_flat_of_unit (Or.inl ⟨rfl, rfl⟩))]
  have ha : atan2R (-1) (-0) = -(π / 2) := by
    rw [atan2R_def]
    have e : (⟨-0, -1⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> simp
    rw [e, Complex.arg_neg_I]
  have hr : radToDeg (atan2R (-1) (-0)) = -90 := by
    rw [ha, radToDeg_real]; field_simp; ring
  rw [hr]; norm_num

/-- X: the removed Lean `hornAspect = arctan(p / (-q))` is even in `(p, q)` ... -/
@[eemt_divergence] theorem hornAspectLean_even (p q : ℝ) :
    Legacy.Terrain.hornAspectLean (-p) (-q) = Legacy.Terrain.hornAspectLean p q := by
  show Real.arctan (-p / -(-q)) = Real.arctan (p / -q)
  rw [neg_neg, neg_div, div_neg]

/-- X: ... while every aspect changes under `(p, q) ↦ (-p, -q)`: so `hornAspect` cannot be an
aspect function. -/
@[eemt_divergence] theorem aspectCompass_neg_ne {p q : ℝ} (h : 0 < p * p + q * q) :
    aspectCompass (-p) (-q) ≠ aspectCompass p q := by
  intro he
  have h1 := aspectCompass_neg h
  rw [he] at h1
  exact Real.Angle.pi_ne_zero (by simpa using h1)

/-! ## `terrain.aspect_ccw_east` -/

@[eemt_bridge] theorem aspectCcwEast_real' (p q : ℝ) :
    aspectCcwEast p q =
      if p * p + q * q ≤ 0.0 then 0.0
      else (if radToDeg (atan2R (-q) (-p)) ≤ 0.0 then radToDeg (atan2R (-q) (-p)) + 360.0
        else radToDeg (atan2R (-q) (-p))) := rfl

@[eemt_bridge] theorem aspectCcwEast_real (p q : ℝ) :
    aspectCcwEast p q =
      if p * p + q * q ≤ 0 then 0
      else (if Complex.arg ⟨-p, -q⟩ * (180 / π) ≤ 0 then Complex.arg ⟨-p, -q⟩ * (180 / π) + 360
        else Complex.arg ⟨-p, -q⟩ * (180 / π)) := by
  rw [aspectCcwEast_real', radToDeg_real, atan2R_def]; norm_num

/-- The non-flat branch. -/
@[eemt_helper] theorem aspectCcwEast_of_pos {p q : ℝ} (h : 0 < p * p + q * q) :
    aspectCcwEast p q =
      if Complex.arg ⟨-p, -q⟩ * (180 / π) ≤ 0 then Complex.arg ⟨-p, -q⟩ * (180 / π) + 360
      else Complex.arg ⟨-p, -q⟩ * (180 / π) := by
  rw [aspectCcwEast_real, ite_eq_right (by linarith)]

/-- B: for a sloping cell `0 < θ ≤ 360`, so the flat sentinel 0 is never produced. -/
theorem aspectCcwEast_range {p q : ℝ} (h : 0 < p * p + q * q) :
    0 < aspectCcwEast p q ∧ aspectCcwEast p q ≤ 360 := by
  rw [aspectCcwEast_of_pos h]
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (⟨-p, -q⟩ : ℂ)
  have h2 := Complex.arg_le_pi (⟨-p, -q⟩ : ℂ)
  have e1 : -180 < Complex.arg ⟨-p, -q⟩ * (180 / π) := by
    rw [mul_div_assoc', lt_div_iff₀ hpi]; nlinarith
  have e2 : Complex.arg ⟨-p, -q⟩ * (180 / π) ≤ 180 := by
    rw [mul_div_assoc', div_le_iff₀ hpi]; nlinarith
  split_ifs with hle <;> constructor <;> linarith

/-- L: cardinal values (`g > 0`): north-facing 90, west 180, south 270, east 360 (not 0). -/
theorem aspectCcwEast_cardinals {g : ℝ} (hg : 0 < g) :
    aspectCcwEast 0 (-g) = 90 ∧ aspectCcwEast g 0 = 180 ∧ aspectCcwEast 0 g = 270 ∧
      aspectCcwEast (-g) 0 = 360 := by
  have hpi := Real.pi_pos
  have hg2 : 0 < g * g := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [aspectCcwEast_of_pos (by nlinarith)]
    have e : (⟨-0, -(-g)⟩ : ℂ) = (g : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [e, Complex.arg_real_mul _ hg, Complex.arg_I]
    have : π / 2 * (180 / π) = 90 := by field_simp; ring
    rw [this, ite_eq_right (by norm_num)]
  · rw [aspectCcwEast_of_pos (by nlinarith)]
    have e : (⟨-g, -0⟩ : ℂ) = ((-g : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [e, Complex.arg_ofReal_of_neg (by linarith)]
    have : π * (180 / π) = 180 := by field_simp
    rw [this, ite_eq_right (by norm_num)]
  · rw [aspectCcwEast_of_pos (by nlinarith)]
    have e : (⟨-0, -g⟩ : ℂ) = (g : ℂ) * (-Complex.I) := by apply Complex.ext <;> simp
    rw [e, Complex.arg_real_mul _ hg, Complex.arg_neg_I]
    have : -(π / 2) * (180 / π) = -90 := by field_simp; ring
    rw [this, ite_eq_left (by norm_num)]; norm_num
  · rw [aspectCcwEast_of_pos (by nlinarith)]
    have e : (⟨-(-g), -0⟩ : ℂ) = (g : ℂ) := by apply Complex.ext <;> simp
    rw [e, Complex.arg_ofReal_of_nonneg hg.le, zero_mul, ite_eq_left le_rfl]; norm_num

/-- E: `θ ≡ 90° - c (mod 360°)`: as angles, `θ π/180 = π/2 - c`. -/
theorem aspectCcwEast_coe {p q : ℝ} (h : 0 < p * p + q * q) :
    ((degToRad (aspectCcwEast p q) : ℝ) : Real.Angle) = ((π / 2 : ℝ) : Real.Angle) - ((aspectCompass p q : ℝ) : Real.Angle) := by
  have hpi := Real.pi_pos.ne'
  have hw : (⟨-q, -p⟩ : ℂ) ≠ 0 := cpx_ne_zero (by nlinarith)
  have hc : (starRingEnd ℂ) ⟨-q, -p⟩ ≠ 0 := by simpa using hw
  have e : (⟨-p, -q⟩ : ℂ) = Complex.I * (starRingEnd ℂ) ⟨-q, -p⟩ := by
    apply Complex.ext <;> simp
  have harg : (Complex.arg ⟨-p, -q⟩ : Real.Angle) =
      ((π / 2 : ℝ) : Real.Angle) - ((aspectCompass p q : ℝ) : Real.Angle) := by
    rw [e, Complex.arg_mul_coe_angle Complex.I_ne_zero hc, Complex.arg_I,
      Complex.arg_conj_coe_angle, aspectCompass_coe, sub_eq_add_neg]
  rw [aspectCcwEast_of_pos h]
  split_ifs
  · rw [degToRad_real, add_mul, Real.Angle.coe_add]
    have h1 : Complex.arg ⟨-p, -q⟩ * (180 / π) * (π / 180) = Complex.arg ⟨-p, -q⟩ := by
      field_simp
    have h2 : (360 : ℝ) * (π / 180) = 2 * π := by ring
    rw [h1, h2, Real.Angle.coe_two_pi, add_zero, harg]
  · rw [degToRad_real]
    have h1 : Complex.arg ⟨-p, -q⟩ * (180 / π) * (π / 180) = Complex.arg ⟨-p, -q⟩ := by
      field_simp
    rw [h1, harg]

/-- E: GRASS's piecewise code (main.c:875-890, with its own `dx = -p`, `dy = -q` and the `dx == 0`
special case giving 90 or 270) equals the single formula for every real `p, q`. -/
theorem grass_aspect_eq_aspectCcwEast (p q : ℝ) :
    Grass.aspect (-p) (-q) = aspectCcwEast p q := by
  have hpi := Real.pi_pos
  have hsq : -p * -p + -q * -q = p * p + q * q := by ring
  show (if -p * -p + -q * -q ≤ (0.0 : ℝ) then (0.0 : ℝ) else
    if -p ≤ (0.0 : ℝ) then
      (if (0.0 : ℝ) ≤ -p then (if (0.0 : ℝ) < -q then (90.0 : ℝ) else 270.0)
       else (if atan2R (-q) (-p) * ((180.0 : ℝ) / Real.pi) ≤ 0.0 then
          atan2R (-q) (-p) * ((180.0 : ℝ) / Real.pi) + 360.0
        else atan2R (-q) (-p) * ((180.0 : ℝ) / Real.pi)))
    else (if atan2R (-q) (-p) * ((180.0 : ℝ) / Real.pi) ≤ 0.0 then
        atan2R (-q) (-p) * ((180.0 : ℝ) / Real.pi) + 360.0
      else atan2R (-q) (-p) * ((180.0 : ℝ) / Real.pi))) = aspectCcwEast p q
  rw [hsq, aspectCcwEast_real']
  by_cases hflat : p * p + q * q ≤ (0.0 : ℝ)
  · rw [ite_eq_left hflat, ite_eq_left hflat]
  rw [ite_eq_right hflat, ite_eq_right hflat]
  have hpos : 0 < p * p + q * q := by norm_num at hflat; linarith
  by_cases h1 : -p ≤ (0.0 : ℝ)
  · rw [ite_eq_left h1]
    by_cases h2 : (0.0 : ℝ) ≤ -p
    · rw [ite_eq_left h2]
      have hp : p = 0 := by norm_num at h1 h2; linarith
      subst hp
      have hq : q ≠ 0 := by rintro rfl; simp at hpos
      have h90 : π / 2 * (180.0 / π) = (90 : ℝ) := by
        have := Real.pi_pos.ne'; field_simp; norm_num
      rcases lt_or_gt_of_ne hq with hlt | hgt
      · have ha : atan2R (-q) (-0) = π / 2 := by
          rw [atan2R_def]
          have e : (⟨-0, -q⟩ : ℂ) = ((-q : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
          rw [e, Complex.arg_real_mul _ (by linarith), Complex.arg_I]
        show _ = (if atan2R (-q) (-0) * (180.0 / π) ≤ (0.0 : ℝ) then
          atan2R (-q) (-0) * (180.0 / π) + 360.0 else atan2R (-q) (-0) * (180.0 / π))
        rw [ha, h90, ite_eq_left (by norm_num; linarith)]
        norm_num
      · have ha : atan2R (-q) (-0) = -(π / 2) := by
          rw [atan2R_def]
          have e : (⟨-0, -q⟩ : ℂ) = (q : ℂ) * (-Complex.I) := by apply Complex.ext <;> simp
          rw [e, Complex.arg_real_mul _ hgt, Complex.arg_neg_I]
        show _ = (if atan2R (-q) (-0) * (180.0 / π) ≤ (0.0 : ℝ) then
          atan2R (-q) (-0) * (180.0 / π) + 360.0 else atan2R (-q) (-0) * (180.0 / π))
        rw [ha, neg_mul, h90, ite_eq_right (by norm_num; linarith)]
        norm_num
    · rw [ite_eq_right h2]; rfl
  · rw [ite_eq_right h1]; rfl

/-- L (honest limit): `θ` jumps from 360 to small positive values across due east: along
`p = -1`, `θ(0) = 360` and `θ(q) < 90` for `q < 0`. -/
theorem aspectCcwEast_not_continuousAt :
    ¬ ContinuousAt (fun q : ℝ => aspectCcwEast (-1) q) 0 := by
  intro hc
  have h0 : aspectCcwEast (-1 : ℝ) 0 = 360 := (aspectCcwEast_cardinals one_pos).2.2.2
  have ht := hc.tendsto
  rw [h0] at ht
  have hev : ∀ᶠ q in nhds (0 : ℝ), 90 < aspectCcwEast (-1) q :=
    ht (Ioi_mem_nhds (by norm_num : (90 : ℝ) < 360))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt := hball (y := -(ε / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hpos : 0 < (-1 : ℝ) * -1 + -(ε / 2) * -(ε / 2) := by nlinarith
  rw [aspectCcwEast_of_pos hpos] at hlt
  have hpi := Real.pi_pos
  have him : (0 : ℝ) < (⟨-(-1), -(-(ε / 2))⟩ : ℂ).im := by
    show (0 : ℝ) < -(-(ε / 2)); linarith
  have harg0 : 0 < Complex.arg ⟨-(-1), -(-(ε / 2))⟩ := by
    rcases (Complex.arg_nonneg_iff.mpr him.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (Complex.arg_eq_zero_iff.mp h.symm).2
      linarith
  have harg1 : Complex.arg ⟨-(-1), -(-(ε / 2))⟩ < π / 2 := by
    rw [Complex.arg_lt_pi_div_two_iff]; left; show (0 : ℝ) < -(-1); norm_num
  have hdeg : Complex.arg ⟨-(-1), -(-(ε / 2))⟩ * (180 / π) < 90 := by
    rw [mul_div_assoc', div_lt_iff₀ hpi]; nlinarith
  rw [ite_eq_right (not_le.mpr (mul_pos harg0 (by positivity)))] at hlt
  linarith

/-! ## `terrain.aspect_rsun_grass_internal` -/

@[eemt_bridge] theorem aspectSwapFrameGrass_real' (θ : ℝ) :
    aspectSwapFrameGrass θ = if θ ≤ 0.0 then 0.0 else if θ < 90.0 then 90.0 - θ else 450.0 - θ :=
  rfl

@[eemt_bridge] theorem aspectSwapFrameGrass_real (θ : ℝ) :
    aspectSwapFrameGrass θ = if θ ≤ 0 then 0 else if θ < 90 then 90 - θ else 450 - θ := by
  rw [aspectSwapFrameGrass_real']; norm_num

@[eemt_bridge] theorem aspectRsunInternal_real' (θ : ℝ) :
    aspectRsunInternal θ =
      if aspectSwapFrameGrass θ ≤ 0.0 then 0.0 else degToRad (aspectSwapFrameGrass θ) := rfl

@[eemt_bridge] theorem aspectRsunInternal_real (θ : ℝ) :
    aspectRsunInternal θ =
      if aspectSwapFrameGrass θ ≤ 0 then 0 else aspectSwapFrameGrass θ * (π / 180) := by
  rw [aspectRsunInternal_real', degToRad_real]; norm_num

/-- `g` maps `(0, 360]` into `(0, 360]`. -/
@[eemt_helper] theorem aspectSwapFrameGrass_range {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 360) :
    0 < aspectSwapFrameGrass θ ∧ aspectSwapFrameGrass θ ≤ 360 := by
  rw [aspectSwapFrameGrass_real, ite_eq_right (by linarith)]
  split_ifs <;> constructor <;> linarith

/-- `g θ ≡ 90° - θ (mod 360°)` for `θ > 0`. -/
@[eemt_helper] theorem aspectSwapFrameGrass_coe {θ : ℝ} (h0 : 0 < θ) :
    ((degToRad (aspectSwapFrameGrass θ) : ℝ) : Real.Angle) =
      ((π / 2 : ℝ) : Real.Angle) - ((degToRad θ : ℝ) : Real.Angle) := by
  rw [aspectSwapFrameGrass_real, ite_eq_right (by linarith), ← Real.Angle.coe_sub]
  split_ifs
  · congr 1; simp only [degToRad_real]; ring
  · rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨1, by simp only [degToRad_real]; push_cast; ring⟩

/-- B: for `θ ∈ (0, 360]`, `0 < g θ ≤ 360` and the internal aspect is `g θ · π/180 > 0`: UNDEF (0)
comes only from the flat sentinel `θ = 0`. -/
theorem aspectRsunInternal_range {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 360) :
    0 < aspectSwapFrameGrass θ ∧ aspectSwapFrameGrass θ ≤ 360 ∧
      aspectRsunInternal θ = degToRad (aspectSwapFrameGrass θ) ∧ 0 < aspectRsunInternal θ ∧
      aspectRsunInternal (0 : ℝ) = 0 := by
  obtain ⟨g0, g1⟩ := aspectSwapFrameGrass_range h0 h1
  have heq : aspectRsunInternal θ = degToRad (aspectSwapFrameGrass θ) := by
    rw [aspectRsunInternal_real', ite_eq_right (not_le.mpr (lt_of_eq_of_lt (by norm_num) g0))]
  refine ⟨g0, g1, heq, ?_, ?_⟩
  · rw [heq, degToRad_real]; exact mul_pos g0 (by positivity)
  · rw [aspectRsunInternal_real', aspectSwapFrameGrass_real']; norm_num

/-- E: for a sloping cell, r.sun's internal aspect of the r.slope.aspect output is the compass
aspect in radians, except that north is `2π` instead of `0`. -/
theorem aspectRsunInternal_eq_compass {p q : ℝ} (h : 0 < p * p + q * q) :
    aspectRsunInternal (aspectCcwEast p q) =
      if aspectCompass p q = 0 then 2 * π else aspectCompass p q := by
  obtain ⟨t0, t1⟩ := aspectCcwEast_range h
  obtain ⟨g0, g1, heq, hpos, -⟩ := aspectRsunInternal_range t0 t1
  obtain ⟨c0, c1⟩ := aspectCompass_range p q
  have hcoe : ((aspectRsunInternal (aspectCcwEast p q) : ℝ) : Real.Angle) = ((aspectCompass p q : ℝ) : Real.Angle) := by
    rw [heq, aspectSwapFrameGrass_coe t0, aspectCcwEast_coe h]; abel
  have hle : aspectRsunInternal (aspectCcwEast p q) ≤ 2 * π := by
    rw [heq, degToRad_real]
    have := mul_le_mul_of_nonneg_right g1 (by positivity : (0 : ℝ) ≤ π / 180)
    linarith
  exact eq_of_coe_eq_of_range hpos hle c0 c1 hcoe

/-- X (SDR-021, divergence): the angle rsun's kernels receive for a sloping cell with compass
aspect `c ∈ (0, 2π)` (terrain.rs mirror, then the lib.rs frame swap) is `c + π/2`. -/
@[eemt_divergence] theorem kernelAspectRsun_coe {p q : ℝ}
    (hs : ¬ |slopeFromGradient p q| < 1.0e-10) (hc : aspectCompass p q ≠ 0) :
    ((Legacy.Terrain.kernelAspectRsun p q : ℝ) : Real.Angle) =
      ((aspectCompass p q : ℝ) : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) := by
  have hLc := aspectRsunDeg_coe hs
  have hrng := aspectRsunDeg_range hs
  have hL0 : 0 < Legacy.Terrain.aspectRsunDeg p q := by
    rcases hrng.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hc
      obtain ⟨c0, c1⟩ := aspectCompass_range p q
      apply eq_zero_of_coe_eq_zero c0 c1
      rw [← h, degToRad_real, zero_mul, Real.Angle.coe_zero] at hLc
      rw [← neg_eq_zero, ← hLc]
  obtain ⟨-, -, heq, -, -⟩ := aspectRsunInternal_range hL0 hrng.2.le
  show ((aspectRsunInternal (Legacy.Terrain.aspectRsunDeg p q) : ℝ) : Real.Angle) = _
  rw [heq, aspectSwapFrameGrass_coe hL0, hLc]; abel

/-- Angle algebra behind `kernelAspectRsun_agree_iff`: `c + π/2 ≡ π - c` iff `c ≡ π/4` or
`c ≡ 5π/4` (`2c ≡ π/2`). -/
@[eemt_helper] theorem angle_add_halfPi_eq_pi_sub_iff (c : ℝ) :
    ((c : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) = ((π - c : ℝ) : Real.Angle)) ↔
      (c : Real.Angle) = ((π / 4 : ℝ) : Real.Angle) ∨
        (c : Real.Angle) = ((π / 4 : ℝ) : Real.Angle) + π := by
  rw [← Real.Angle.two_nsmul_eq_iff, two_nsmul, two_nsmul]
  have hq : ((π / 4 : ℝ) : Real.Angle) + ((π / 4 : ℝ) : Real.Angle) = ((π / 2 : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_add]; congr 1; ring
  have hp : ((π - c : ℝ) : Real.Angle) =
      ((π / 2 : ℝ) : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) - c := by
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_sub]; congr 1; ring
  rw [hq, hp]
  have e : (c : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) -
      (((π / 2 : ℝ) : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) - c) =
      (c : Real.Angle) + c - ((π / 2 : ℝ) : Real.Angle) := by abel
  rw [← sub_eq_zero, e, sub_eq_zero]

/-- X (SDR-021): on a sloping cell with compass aspect `c = aspectCompass p q ≠ 0`, the angle the
legacy rsun composite hands its kernels (`c + π/2`, `kernelAspectRsun_coe`) equals the angle option
B needs, `π - c`, iff `c ≡ π/4` or `c ≡ 5π/4`. -/
@[eemt_divergence] theorem kernelAspectRsun_agree_iff {p q : ℝ}
    (hs : ¬ |slopeFromGradient p q| < 1.0e-10) (hc : aspectCompass p q ≠ 0) :
    ((Legacy.Terrain.kernelAspectRsun p q : ℝ) : Real.Angle) =
        ((π - aspectCompass p q : ℝ) : Real.Angle) ↔
      ((aspectCompass p q : ℝ) : Real.Angle) = ((π / 4 : ℝ) : Real.Angle) ∨
        ((aspectCompass p q : ℝ) : Real.Angle) = ((π / 4 : ℝ) : Real.Angle) + π := by
  rw [kernelAspectRsun_coe hs hc]
  exact angle_add_halfPi_eq_pi_sub_iff _

/-- X (SDR-021): witnesses. East-facing `(-1, 0)` (c = 90°): legacy kernel aspect π (180°, needs
90°); south-facing `(0, 1)` (c = 180°): 3π/2 (270°, needs 0°); west-facing `(1, 0)` (c = 270°):
2π (360°, needs 270°). -/
@[eemt_divergence] theorem kernelAspectRsun_witnesses :
    Legacy.Terrain.kernelAspectRsun (-1) (0 : ℝ) = π ∧
      Legacy.Terrain.kernelAspectRsun 0 (1 : ℝ) = 3 * π / 2 ∧
      Legacy.Terrain.kernelAspectRsun 1 (0 : ℝ) = 2 * π := by
  have hpi := Real.pi_pos
  have L1 : Legacy.Terrain.aspectRsunDeg (-1) (0 : ℝ) = 270 := aspectRsunDeg_east.1
  have L2 : Legacy.Terrain.aspectRsunDeg 0 (1 : ℝ) = 180 := by
    rw [aspectRsunDeg_eq (slope_not_flat_of_unit (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    have ha : atan2R 0 (-1) = π := atan2R_zero_of_neg (by norm_num)
    have hr : radToDeg (atan2R 0 (-1)) = 180 := by rw [ha, radToDeg_real]; field_simp
    rw [hr]; norm_num
  have L3 : Legacy.Terrain.aspectRsunDeg 1 (0 : ℝ) = 90 := by
    rw [aspectRsunDeg_eq (slope_not_flat_of_unit (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
    have ha : atan2R 1 (-0) = π / 2 := by
      rw [atan2R_def]
      have e : (⟨-0, 1⟩ : ℂ) = Complex.I := by apply Complex.ext <;> simp
      rw [e, Complex.arg_I]
    have hr : radToDeg (atan2R 1 (-0)) = 90 := by rw [ha, radToDeg_real]; field_simp; ring
    rw [hr]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · show aspectRsunInternal (Legacy.Terrain.aspectRsunDeg (-1) (0 : ℝ)) = π
    rw [L1, aspectRsunInternal_real, aspectSwapFrameGrass_real]; norm_num; ring
  · show aspectRsunInternal (Legacy.Terrain.aspectRsunDeg 0 (1 : ℝ)) = 3 * π / 2
    rw [L2, aspectRsunInternal_real, aspectSwapFrameGrass_real]; norm_num; ring
  · show aspectRsunInternal (Legacy.Terrain.aspectRsunDeg 1 (0 : ℝ)) = 2 * π
    rw [L3, aspectRsunInternal_real, aspectSwapFrameGrass_real]; norm_num; ring

/-! ## `terrain.aspect_kernel_frame` -/

@[eemt_bridge] theorem normalDotSun_real' (β a φ δ ω : ℝ) :
    normalDotSun β a φ δ ω =
      normalEast β a * sunEast δ ω + normalNorth β a * sunNorth φ δ ω + normalUp β * sunUp φ δ ω :=
  rfl

@[eemt_bridge] theorem normalDotSun_real (β a φ δ ω : ℝ) :
    normalDotSun β a φ δ ω =
      Real.sin β * Real.sin a * -(Real.cos δ * Real.sin ω) +
        Real.sin β * Real.cos a *
          (Real.sin δ * Real.cos φ - Real.cos δ * Real.sin φ * Real.cos ω) +
        Real.cos β * (Real.sin φ * Real.sin δ + Real.cos φ * Real.cos δ * Real.cos ω) := rfl

/-- X: the north-south mirror identity `n(β, π - c) · s(φ, δ, ω) = n(β, c) · s(-φ, -δ, ω)` for all
real arguments (negating latitude and declination flips only `s_north`; `c ↦ π - c` flips only
`n_north`). -/
theorem normalDotSun_mirror (β c φ δ ω : ℝ) :
    normalDotSun β (π - c) φ δ ω = normalDotSun β c (-φ) (-δ) ω := by
  simp only [normalDotSun_real, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_neg, Real.cos_neg]
  ring

/-- E: equivalent latitude. `(-cos φ sin β cos a + sin φ cos β) - n(β, c)·(0, cos φ, sin φ) =
-cos φ sin β (cos a + cos c)`; so `a = π - c` always gives equality ... -/
theorem eqLat_diff (β φ a c : ℝ) :
    (-(Real.cos φ * Real.sin β * Real.cos a) + Real.sin φ * Real.cos β) -
        (normalNorth β c * Real.cos φ + normalUp β * Real.sin φ) =
      -(Real.cos φ * Real.sin β) * (Real.cos a + Real.cos c) := by
  show _ - (Real.sin β * Real.cos c * Real.cos φ + Real.cos β * Real.sin φ) = _
  ring

/-- E: ... and, when `sin β ≠ 0` and `cos φ ≠ 0`, equality holds iff `cos a = -cos c`. -/
theorem eqLat_iff {β φ a c : ℝ} (hb : Real.sin β ≠ 0) (hp : Real.cos φ ≠ 0) :
    -(Real.cos φ * Real.sin β * Real.cos a) + Real.sin φ * Real.cos β =
        normalNorth β c * Real.cos φ + normalUp β * Real.sin φ ↔
      Real.cos a = -Real.cos c := by
  rw [← sub_eq_zero, eqLat_diff, mul_eq_zero, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hp
    · exact absurd h hb
    · linarith
  · intro h; right; linarith

/-- X (SDR-021, restated witness): rsun's kernels evaluate `n(β, π - a) · s` for the aspect
argument `a` they receive (S1: they are right given `π - c`). For the east-facing 30° plane the
legacy argument is `a = π` (`kernelAspectRsun_witnesses`), i.e. the kernels see a north-facing
plane; at latitude 0, declination 0 and 09:00 solar time (`ω = -π/4`) the two cosines of
incidence differ by `√2/4`. -/
@[eemt_divergence] theorem kernelFrame_legacy_witness :
    normalDotSun (π / 6) (aspectCompass (-1) 0) 0 0 (-(π / 4)) -
        normalDotSun (π / 6) (π - Legacy.Terrain.kernelAspectRsun (-1) (0 : ℝ)) 0 0 (-(π / 4)) =
      Real.sqrt 2 / 4 := by
  rw [(aspectCompass_cardinals one_pos).2.1, kernelAspectRsun_witnesses.1, sub_self]
  simp only [normalDotSun_real, Real.sin_neg, Real.cos_neg, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

/-! ## gdaldem aspect (cross-implementation, `terrain.aspect_compass`) -/

@[eemt_bridge] theorem gdalAspectAzimuthOfDeg_real (a : ℝ) :
    Gdal.aspectAzimuthOfDeg a = if 90 < a then 450 - a else 90 - a := by
  show (if (90.0 : ℝ) < a then 450.0 - a else 90.0 - a) = _; norm_num

@[eemt_bridge] theorem gdalWrap360_real (b : ℝ) :
    Gdal.wrap360 b = if 360 ≤ b then (if b ≤ 360 then 0 else b) else b := by
  show (if (360.0 : ℝ) ≤ b then (if b ≤ 360.0 then 0.0 else b) else b) = _; norm_num

/-- gdaldem's unnormalised differences on a window of cells of size `d`: `dx = 8 d p`,
`dy = -8 d q`. -/
@[eemt_helper] theorem gdal_aspect_window (c1 c2 c3 c4 c6 c7 c8 c9 : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Gdal.aspectDx c1 c3 c4 c6 c7 c9 = 8 * d * hornDzDx c1 c4 c7 c3 c6 c9 d ∧
      Gdal.aspectDy c1 c2 c3 c7 c8 c9 = -(8 * d * hornDzDy c1 c2 c3 c7 c8 c9 d) := by
  have e : (2.0 : ℝ) = 2 := by norm_num
  constructor
  · show (c3 + (2.0 : ℝ) * c6 + c9) - (c1 + 2.0 * c4 + c7) = _
    rw [e, hornDzDx_real]; field_simp
  · show (c7 + (2.0 : ℝ) * c8 + c9) - (c1 + 2.0 * c2 + c3) = _
    rw [e, hornDzDy_real]; field_simp; ring

/-- X: gdaldem's aspect (azimuth mode, apps/gdaldem_lib.cpp:1421-1450) with its unnormalised
`dx = 8 d p`, `dy = -8 d q` (square cells of size `d > 0`) is the compass aspect in degrees, for
every sloping cell; with rectangular cells it is not (the differences are not divided by the
cell sizes). -/
theorem gdal_aspect_eq_compass {p q d : ℝ} (hd : 0 < d) (h : 0 < p * p + q * q) :
    degToRad (Gdal.aspectAzimuth (8 * d * p) (-(8 * d * q))) = aspectCompass p q := by
  have hpi := Real.pi_pos
  have harg : atan2R (-(8 * d * q)) (-(8 * d * p)) = Complex.arg ⟨-p, -q⟩ := by
    rw [atan2R_def]
    have e : (⟨-(8 * d * p), -(8 * d * q)⟩ : ℂ) = ((8 * d : ℝ) : ℂ) * ⟨-p, -q⟩ := by
      apply Complex.ext <;> simp
    rw [e, Complex.arg_real_mul _ (by positivity)]
  have h1 := Complex.neg_pi_lt_arg (⟨-p, -q⟩ : ℂ)
  have h2 := Complex.arg_le_pi (⟨-p, -q⟩ : ℂ)
  set a := Complex.arg ⟨-p, -q⟩ * (180 / π) with ha
  have ea1 : -180 < a := by
    rw [ha, mul_div_assoc', lt_div_iff₀ hpi]; nlinarith
  have ea2 : a ≤ 180 := by
    rw [ha, mul_div_assoc', div_le_iff₀ hpi]; nlinarith
  set b := (if 90 < a then 450 - a else 90 - a : ℝ) with hb
  have hb0 : 0 ≤ b := by rw [hb]; split_ifs <;> linarith
  have hb1 : b < 360 := by rw [hb]; split_ifs <;> linarith
  have hk : Gdal.aspectAzimuth (8 * d * p) (-(8 * d * q)) = b := by
    show Gdal.wrap360 (Gdal.aspectAzimuthOfDeg (radToDeg (atan2R (-(8 * d * q)) (-(8 * d * p))))) = b
    rw [harg, radToDeg_real, gdalAspectAzimuthOfDeg_real, ← ha, ← hb, gdalWrap360_real,
      ite_eq_right (not_le.mpr hb1)]
  rw [hk]
  -- as angles: b ≡ 90° - a and θ ≡ a, θ ≡ 90° - c
  have hθ : ((degToRad (aspectCcwEast p q) : ℝ) : Real.Angle) = ((degToRad a : ℝ) : Real.Angle) := by
    rw [aspectCcwEast_of_pos h, ← ha]
    split_ifs
    · rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨1, by simp only [degToRad_real]; push_cast; ring⟩
    · rfl
  have hba : ((degToRad b : ℝ) : Real.Angle) =
      ((π / 2 : ℝ) : Real.Angle) - ((degToRad a : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_sub, hb]
    split_ifs
    · rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨1, by simp only [degToRad_real]; push_cast; ring⟩
    · congr 1; simp only [degToRad_real]; ring
  have hcoe : ((degToRad b : ℝ) : Real.Angle) = ((aspectCompass p q : ℝ) : Real.Angle) := by
    rw [hba, ← hθ, aspectCcwEast_coe h]; abel
  obtain ⟨c0, c1⟩ := aspectCompass_range p q
  have hx1 : degToRad b < 2 * π := by
    rw [degToRad_real]; nlinarith
  rcases hb0.lt_or_eq with hpos | hzero
  · have hx0 : 0 < degToRad b := by rw [degToRad_real]; positivity
    have := eq_of_coe_eq_of_range hx0 hx1.le c0 c1 hcoe
    split_ifs at this with hc
    · linarith
    · exact this
  · have h0 : degToRad b = 0 := by rw [← hzero, degToRad_real, zero_mul]
    rw [h0] at hcoe ⊢
    exact (eq_zero_of_coe_eq_zero c0 c1 (by rw [← hcoe, Real.Angle.coe_zero])).symm

end EEMT.Terrain
