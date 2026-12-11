-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Lemmas
/-!
# Wetness index: `water.specific_catchment_area`, `water.twi`, `water.twi_slope_floor`,
`water.saga_wetness_index`, `water.flow_accumulation_d8_numpy`

Kernels in `EEMTKernel.Water` (SDR-016 A). Float/ℝ differences: `log` of a non-positive number
is `NaN`/`-inf` in Float and `0`/junk over ℝ; `tan` near `π/2` is huge in Float. Vectors keep
`a > 0` and `β ∈ [0.001, 1.5]` rad (`[0, 1.5]` for the floored kernel).
-/
namespace EEMT
open Real

/-! ## Specific catchment area -/

/-- W: `w > 0` makes the division a true division; `n ≥ 1`, `c_x, c_y > 0` give `a > 0`, so the
logarithm in `water.twi` is defined. -/
theorem sca_pos {n cx cy w : ℝ} (hn : 1 ≤ n) (hx : 0 < cx) (hy : 0 < cy) (hw : 0 < w) :
    specificCatchmentArea n cx cy w * w = n * cx * cy ∧ 0 < specificCatchmentArea n cx cy w := by
  rw [specificCatchmentArea_real']
  have : 0 < n := by linarith
  exact ⟨div_mul_cancel₀ _ hw.ne', by positivity⟩

/-- L: square cells with `w = c`: `a = n c ≥ c`. -/
theorem sca_square {n c : ℝ} (hn : 1 ≤ n) (hc : 0 < c) :
    specificCatchmentArea n c c c = n * c ∧ c ≤ specificCatchmentArea n c c c := by
  have e : specificCatchmentArea n c c c = n * c := by
    rw [specificCatchmentArea_real']; field_simp
  exact ⟨e, by rw [e]; nlinarith⟩

/-- X: the legacy total area `n c²` is `c` times the specific area; with `c = 10` m it is ten
times the canonical value. -/
@[eemt_divergence] theorem legacySmoke_area_eq {n c : ℝ} (hc : 0 < c) :
    Legacy.Smoke.area n c = c * specificCatchmentArea n c c c ∧
      Legacy.Smoke.area n 10 = 10 * specificCatchmentArea n 10 10 10 := by
  have e : ∀ c : ℝ, 0 < c → Legacy.Smoke.area n c = c * specificCatchmentArea n c c c := by
    intro c hc
    rw [Legacy.Smoke.area_real', specificCatchmentArea_real']; field_simp
  exact ⟨e c hc, e 10 (by norm_num)⟩

/-- `tan(π/8) = √2 − 1` (trigonometry only; used by `sca_grass_sfd`). -/
@[eemt_helper] theorem tan_pi_div_eight : Real.tan (π / 8) = √2 - 1 := by
  set t := Real.tan (π / 8) with ht
  have hpos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])
  have h2 : Real.tan (2 * (π / 8)) = 2 * t / (1 - t ^ 2) := Real.tan_two_mul
  rw [show 2 * (π / 8) = π / 4 by ring, Real.tan_pi_div_four] at h2
  have hne : 1 - t ^ 2 ≠ 0 := by
    intro h; rw [h, div_zero] at h2; exact one_ne_zero h2
  have hq : (t + 1) ^ 2 = 2 := by
    field_simp at h2; nlinarith
  have : t + 1 = √2 := by
    rw [← hq, Real.sqrt_sq (by linarith)]
  linarith

/-- X: r.watershed's single-flow contour width `tan(π/8) · res`: its specific area is the
pseudo-specific one divided by `tan(π/8)`, so its logarithm is larger by `ln(1 + √2)` (≈ 0.8814)
for every cell routed to a single receiver. -/
theorem sca_grass_sfd {n r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) :
    specificCatchmentArea n r r (Real.tan (π / 8) * r) =
        specificCatchmentArea n r r r / Real.tan (π / 8) ∧
      Real.log (specificCatchmentArea n r r (Real.tan (π / 8) * r)) =
        Real.log (specificCatchmentArea n r r r) + Real.log (1 + √2) := by
  have ht : Real.tan (π / 8) = √2 - 1 := tan_pi_div_eight
  have hs : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htp : 0 < √2 - 1 := by linarith
  have e1 : specificCatchmentArea n r r (Real.tan (π / 8) * r) =
      specificCatchmentArea n r r r / Real.tan (π / 8) := by
    rw [specificCatchmentArea_real', specificCatchmentArea_real', ht]; field_simp
  refine ⟨e1, ?_⟩
  have hinv : 1 / (√2 - 1) = 1 + √2 := by
    field_simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpos : 0 < specificCatchmentArea n r r r := (sca_pos hn hr hr hr).2
  rw [e1, ht, div_eq_mul_one_div, hinv, Real.log_mul hpos.ne' (by positivity)]

/-! ## Topographic wetness index -/

@[eemt_helper] theorem tan_pos_of_mem {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) : 0 < Real.tan β :=
  Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1

/-- W: `a > 0`, `0 < β < π/2` give `tan β > 0`, a positive logarithm argument, and
`λ = ln a − ln tan β`. -/
theorem twi_wellDefined {a β : ℝ} (ha : 0 < a) (h0 : 0 < β) (h1 : β < π / 2) :
    0 < a / Real.tan β ∧ twi a β = Real.log a - Real.log (Real.tan β) := by
  have ht := tan_pos_of_mem h0 h1
  exact ⟨div_pos ha ht, by rw [twi_real', Real.log_div ha.ne' ht.ne']⟩

/-- M: strictly increasing in `a > 0`. -/
theorem twi_strictMonoOn_area {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    StrictMonoOn (fun a : ℝ => twi a β) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ht := tan_pos_of_mem h0 h1
  simp only [twi_real']
  exact Real.log_lt_log (div_pos ha ht) (div_lt_div_of_pos_right hab ht)

/-- M: strictly decreasing in `β ∈ (0, π/2)`. -/
theorem twi_strictAntiOn_slope {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun β : ℝ => twi a β) (Set.Ioo 0 (π / 2)) := by
  intro x hx y hy hxy
  have htx := tan_pos_of_mem hx.1 hx.2
  have hty := tan_pos_of_mem hy.1 hy.2
  have htxy : Real.tan x < Real.tan y :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hx.1, pi_pos]) hy.2 hxy
  simp only [twi_real']
  exact Real.log_lt_log (div_pos ha hty) (div_lt_div_of_pos_left ha htx htxy)

/-- B: `0 ≤ λ ↔ tan β ≤ a`. -/
theorem twi_nonneg_iff {a β : ℝ} (ha : 0 < a) (h0 : 0 < β) (h1 : β < π / 2) :
    0 ≤ twi a β ↔ Real.tan β ≤ a := by
  have ht := tan_pos_of_mem h0 h1
  rw [twi_real', Real.log_nonneg_iff (div_pos ha ht), one_le_div ht]

/-- B: on a grid with `a = n c` (`n ≥ 1`), every cell with `tan β < c` has `λ > 0`. -/
theorem twi_grid_pos {n c β : ℝ} (hn : 1 ≤ n) (hc : 0 < c) (h0 : 0 < β) (h1 : β < π / 2)
    (htc : Real.tan β < c) : 0 < twi (n * c) β := by
  have ht := tan_pos_of_mem h0 h1
  rw [twi_real']
  apply Real.log_pos
  rw [one_lt_div ht]; nlinarith

/-- U: not unit-free: `λ(k a) = λ(a) + ln k` (`k > 0`). Canonical length unit: metres. -/
theorem twi_scale {a β k : ℝ} (ha : 0 < a) (hk : 0 < k) (h0 : 0 < β) (h1 : β < π / 2) :
    twi (k * a) β = twi a β + Real.log k := by
  have ht := tan_pos_of_mem h0 h1
  rw [twi_real', twi_real', mul_div_assoc, Real.log_mul hk.ne' (div_pos ha ht).ne']; ring

/-- X: the total-area variant `ln(n c² / tan β)` is `λ(n c) + ln c`: a constant `ln 10` on a 10 m
grid. -/
theorem twi_total_area {n c β : ℝ} (hn : 1 ≤ n) (hc : 0 < c) (h0 : 0 < β) (h1 : β < π / 2) :
    Real.log (n * c * c / Real.tan β) = twi (n * c) β + Real.log c := by
  have := twi_scale (a := n * c) (k := c) (by nlinarith) hc h0 h1
  rw [← this, twi_real']; ring_nf

/-- `tan (t x) ≤ t tan x` for `0 ≤ t ≤ 1`, `0 ≤ x < π/2` (convexity of `tan` on `[0, π/2)` with
`tan 0 = 0`). Trigonometry only; used by the degree-unit statements. -/
@[eemt_helper] theorem tan_mul_le {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < π / 2) :
    Real.tan (t * x) ≤ t * Real.tan x := by
  let h : ℝ → ℝ := fun y => t * Real.tan y - Real.tan (t * y)
  have hcos : ∀ y ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Real.cos y := fun y hy =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩
  have hty : ∀ y ∈ Set.Ico (0 : ℝ) (π / 2), t * y ∈ Set.Ico (0 : ℝ) (π / 2) := fun y hy =>
    ⟨mul_nonneg ht0 hy.1, lt_of_le_of_lt (by nlinarith [hy.1]) hy.2⟩
  have hd : ∀ y ∈ Set.Ico (0 : ℝ) (π / 2),
      HasDerivAt h (t * (1 / Real.cos y ^ 2) - t * (1 / Real.cos (t * y) ^ 2)) y := by
    intro y hy
    have h1 := (Real.hasDerivAt_tan (hcos y hy).ne').const_mul t
    have h2 := (Real.hasDerivAt_tan (hcos (t * y) (hty y hy)).ne').comp y
      ((hasDerivAt_id y).const_mul t)
    have h3 := h1.sub h2
    simp only [mul_one] at h3
    convert h3 using 1
    · funext z; simp only [h, Pi.sub_apply, Function.comp_def]
    · ring
  have hmono : MonotoneOn h (Set.Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2))
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      exact (hd y (Set.Ioo_subset_Ico_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have hy' := Set.Ioo_subset_Ico_self hy
      rw [(hd y hy').deriv]
      have c1 := hcos y hy'
      have c2 := hcos (t * y) (hty y hy')
      have hle : Real.cos y ≤ Real.cos (t * y) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht0 hy.1.le) (by linarith [hy.2, pi_pos])
          (by nlinarith [hy.1])
      have : 1 / Real.cos (t * y) ^ 2 ≤ 1 / Real.cos y ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ c1.le hle 2
      nlinarith
  have := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [h, mul_zero, Real.tan_zero, sub_zero] at this
  linarith

/-- Trigonometry only (used by `twi_degree_offset` and `legacyPrecompute_twi`):
`tan((β·180/π)·π/180) = tan β`, `tan(β π/180) ≤ (π/180) tan β` and
`ln(tan β / tan(β π/180)) ≥ ln(180/π)` for `0 < β < π/2`. -/
@[eemt_helper] theorem tan_degree_bounds {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    Real.tan (β * 180 / π * π / 180) = Real.tan β ∧
      Real.tan (β * π / 180) ≤ π / 180 * Real.tan β ∧
      Real.log (180 / π) ≤ Real.log (Real.tan β / Real.tan (β * π / 180)) := by
  have hpi := pi_pos
  have hpi4 : π < 180 := by linarith [pi_lt_four]
  have e1 : β * 180 / π * π / 180 = β := by field_simp
  have hle : Real.tan (β * π / 180) ≤ π / 180 * Real.tan β := by
    have := tan_mul_le (t := π / 180) (x := β) (by positivity)
      (by rw [div_le_one (by norm_num)]; linarith) h0.le h1
    rwa [show π / 180 * β = β * π / 180 by ring] at this
  have hsmall : 0 < Real.tan (β * π / 180) :=
    tan_pos_of_mem (by positivity) (by
      calc β * π / 180 < β := by rw [div_lt_iff₀ (by norm_num)]; nlinarith
        _ < π / 2 := h1)
  refine ⟨by rw [e1], hle, ?_⟩
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ hsmall]
  calc 180 / π * Real.tan (β * π / 180) ≤ 180 / π * (π / 180 * Real.tan β) := by gcongr
    _ = Real.tan β := by field_simp

/-- Step towards `twi_degree_offset`: the offset identity and the non-strict bound
`twi a (β π/180) − twi a β = ln(tan β / tan(β π/180)) ≥ ln(180/π)` at one `β`. -/
@[eemt_helper] theorem twi_degree_offset_le {a β : ℝ} (ha : 0 < a) (h0 : 0 < β) (h1 : β < π / 2) :
    twi a (β * π / 180) - twi a β = Real.log (Real.tan β / Real.tan (β * π / 180)) ∧
      Real.log (180 / π) ≤ twi a (β * π / 180) - twi a β := by
  have hpi := pi_pos
  have hb := tan_degree_bounds h0 h1
  have ht : 0 < Real.tan β := tan_pos_of_mem h0 h1
  have hs : 0 < Real.tan (β * π / 180) :=
    tan_pos_of_mem (by positivity) (by
      calc β * π / 180 < β := by rw [div_lt_iff₀ (by norm_num)]; nlinarith [pi_lt_four]
        _ < π / 2 := h1)
  have e : twi a (β * π / 180) - twi a β = Real.log (Real.tan β / Real.tan (β * π / 180)) := by
    rw [twi_real', twi_real', Real.log_div ha.ne' hs.ne', Real.log_div ha.ne' ht.ne',
      Real.log_div ht.ne' hs.ne']
    ring
  exact ⟨e, by rw [e]; exact hb.2.2⟩

/-- `β ↦ ln tan β − ln tan(β π/180)` is strictly increasing on `(0, π/2)` (trigonometry only):
its derivative `1/(sin β cos β) − (π/180)/(sin u cos u)`, `u = β π/180`, is positive because
`(π/180) sin 2β < sin((π/180) · 2β)` by strict concavity of `sin` on `[0, π]`. -/
@[eemt_helper] theorem log_tan_ratio_strictMonoOn :
    StrictMonoOn (fun β : ℝ => Real.log (Real.tan β) - Real.log (Real.tan (β * π / 180)))
      (Set.Ioo 0 (π / 2)) := by
  have hpi := pi_pos
  have ht0 : 0 < π / 180 := by positivity
  have ht1 : π / 180 < 1 := by rw [div_lt_one (by norm_num)]; linarith [pi_lt_four]
  have hu : ∀ β ∈ Set.Ioo (0 : ℝ) (π / 2), β * π / 180 ∈ Set.Ioo (0 : ℝ) (π / 2) := by
    intro β hβ
    refine ⟨by have := hβ.1; positivity, ?_⟩
    calc β * π / 180 < β := by rw [div_lt_iff₀ (by norm_num)]; nlinarith [hβ.1, pi_lt_four]
      _ < π / 2 := hβ.2
  have hcos : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hsin : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.sin x := fun x hx =>
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  have htan : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.tan x := fun x hx =>
    Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  have hd : ∀ β ∈ Set.Ioo (0 : ℝ) (π / 2),
      HasDerivAt (fun x : ℝ => Real.log (Real.tan x) - Real.log (Real.tan (x * π / 180)))
        ((1 / Real.cos β ^ 2) / Real.tan β -
          (1 / Real.cos (β * π / 180) ^ 2 * (1 * π / 180)) / Real.tan (β * π / 180)) β := by
    intro β hβ
    have h1 := (Real.hasDerivAt_tan (hcos β hβ).ne').log (htan β hβ).ne'
    have hl : HasDerivAt (fun x : ℝ => x * π / 180) (1 * π / 180) β :=
      ((hasDerivAt_id β).mul_const π).div_const 180
    have h2' : HasDerivAt (fun x : ℝ => Real.tan (x * π / 180))
        (1 / Real.cos (β * π / 180) ^ 2 * (1 * π / 180)) β :=
      by
        have htd : HasDerivAt Real.tan (1 / Real.cos (β * π / 180) ^ 2) (β * π / 180) :=
          Real.hasDerivAt_tan (hcos _ (hu β hβ)).ne'
        exact HasDerivAt.comp (h₂ := Real.tan) (h := fun x : ℝ => x * π / 180) β htd hl
    have h2 := h2'.log (htan _ (hu β hβ)).ne'
    exact h1.sub h2
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / 2))
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Ioo] at hβ
    rw [(hd β hβ).deriv]
    set u := β * π / 180 with hu_def
    have hc := hcos β hβ
    have hs := hsin β hβ
    have hc' := hcos u (hu β hβ)
    have hs' := hsin u (hu β hβ)
    -- t sin 2β < sin (t · 2β) by strict concavity of sin on [0, π]
    have hconc := strictConcaveOn_sin_Icc.2 (x := 0) (y := 2 * β)
      ⟨le_rfl, pi_pos.le⟩ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ (by linarith [hβ.1])
      (show 0 < 1 - π / 180 by linarith) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hconc
    have h2u : π / 180 * (2 * β) = 2 * u := by rw [hu_def]; ring
    rw [h2u, Real.sin_two_mul, Real.sin_two_mul] at hconc
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    have e1 : (1 / Real.cos β ^ 2) / (Real.sin β / Real.cos β) = 1 / (Real.sin β * Real.cos β) := by
      field_simp
    have e2 : (1 / Real.cos u ^ 2 * (1 * π / 180)) / (Real.sin u / Real.cos u) =
        (π / 180) / (Real.sin u * Real.cos u) := by
      field_simp
    rw [e1, e2, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

open Filter Topology in
/-- X: angle unit. r.mapcalc's `tan` takes degrees, so a radian slope `β` fed to it evaluates the
index at `β π/180` instead of `β`. For `a > 0` and `0 < β < π/2` the offset
`twi a (β π/180) − twi a β = ln(tan β / tan(β π/180))` is strictly greater than `ln(180/π)`
(≈ 4.048), strictly increasing in `β`, and tends to `ln(180/π)` as `β → 0⁺` (equality only in that
limit). -/
theorem twi_degree_offset {a : ℝ} (ha : 0 < a) :
    (∀ β ∈ Set.Ioo 0 (π / 2),
        twi a (β * π / 180) - twi a β = Real.log (Real.tan β / Real.tan (β * π / 180)) ∧
        Real.log (180 / π) < twi a (β * π / 180) - twi a β) ∧
      StrictMonoOn (fun β : ℝ => twi a (β * π / 180) - twi a β) (Set.Ioo 0 (π / 2)) ∧
      Tendsto (fun β : ℝ => twi a (β * π / 180) - twi a β) (𝓝[>] 0) (𝓝 (Real.log (180 / π))) := by
  have hpi := pi_pos
  have hcos : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 2), 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hu : ∀ β ∈ Set.Ioo (0 : ℝ) (π / 2), β * π / 180 ∈ Set.Ioo (0 : ℝ) (π / 2) := by
    intro β hβ
    refine ⟨by have := hβ.1; positivity, ?_⟩
    calc β * π / 180 < β := by rw [div_lt_iff₀ (by norm_num)]; nlinarith [hβ.1, pi_lt_four]
      _ < π / 2 := hβ.2
  have heq : Set.EqOn (fun β : ℝ => Real.log (Real.tan β) - Real.log (Real.tan (β * π / 180)))
      (fun β : ℝ => twi a (β * π / 180) - twi a β) (Set.Ioo 0 (π / 2)) := by
    intro β hβ
    have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hβ.1 hβ.2
    have hs := Real.tan_pos_of_pos_of_lt_pi_div_two (hu β hβ).1 (hu β hβ).2
    simp only [twi_real']
    rw [Real.log_div ha.ne' hs.ne', Real.log_div ha.ne' ht.ne']
    ring
  have hmono := log_tan_ratio_strictMonoOn.congr heq
  refine ⟨fun β hβ => ⟨(twi_degree_offset_le ha hβ.1 hβ.2).1, ?_⟩, hmono, ?_⟩
  · have hh : β / 2 ∈ Set.Ioo (0 : ℝ) (π / 2) := ⟨by linarith [hβ.1], by linarith [hβ.1, hβ.2]⟩
    have h1 := (twi_degree_offset_le ha hh.1 hh.2).2
    have h2 := hmono hh hβ (by linarith [hβ.1])
    simp only at h2
    linarith
  · -- tan β / tan (β π/180) = (sin β/β) / (sin u/u) · (cos u / cos β) · (180/π), u = β π/180
    have hsinc1 : Tendsto (fun β : ℝ => Real.sin β / β) (𝓝[>] 0) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx => (show (0:ℝ) < x from hx).ne')
    have hcl : Continuous (fun β : ℝ => β * π / 180) := by fun_prop
    have hlin : Tendsto (fun β : ℝ => β * π / 180) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h' := (hcl.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h'
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : (0 : ℝ) < x := hx
        show x * π / 180 ≠ 0
        positivity
    have hsinc2 : Tendsto (fun β : ℝ => Real.sin (β * π / 180) / (β * π / 180)) (𝓝[>] 0) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp hlin
    have hcos1 : Tendsto (fun β : ℝ => Real.cos β) (𝓝[>] 0) (𝓝 1) := by
      have h := (Real.continuous_cos.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    have hcos2 : Tendsto (fun β : ℝ => Real.cos (β * π / 180)) (𝓝[>] 0) (𝓝 1) := by
      have h := ((Real.continuous_cos.comp hcl).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simp only [Function.comp_apply, zero_mul, zero_div, Real.cos_zero] at h
      exact h
    have hlim := ((hsinc1.div hsinc2 one_ne_zero).mul (hcos2.div hcos1 one_ne_zero)).mul_const
      (180 / π)
    have hv : (1 / 1 * (1 / 1) * (180 / π) : ℝ) = 180 / π := by ring
    rw [hv] at hlim
    have hlog := (Real.continuousAt_log (by positivity : (180 / π : ℝ) ≠ 0)).tendsto.comp hlim
    refine hlog.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity)] with β hβ
    have hc := hcos β hβ
    have hc' := hcos _ (hu β hβ)
    have hs' : 0 < Real.sin (β * π / 180) :=
      Real.sin_pos_of_pos_of_lt_pi (hu β hβ).1 (by linarith [(hu β hβ).2])
    have hb : 0 < β := hβ.1
    rw [Function.comp_apply, (twi_degree_offset_le ha hβ.1 hβ.2).1, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos]
    simp only [Pi.div_apply]
    congr 1
    field_simp

/-! ## Floored wetness index -/

/-- W: for `a > 0`, `t_min > 0` the logarithm of the kernel is applied to a positive number for
every `β` (including `β = 0`, where `water.twi` is undefined), because
`max(tan β, t_min) ≥ t_min > 0`; then `λ_f = ln a − ln(max(tan β, t_min))`. -/
theorem twiFloored_wellDefined {a β tmin : ℝ} (ha : 0 < a) (ht : 0 < tmin) :
    tmin ≤ max (Real.tan β) tmin ∧ 0 < a / max (Real.tan β) tmin ∧
      twiFloored a β tmin = Real.log a - Real.log (max (Real.tan β) tmin) := by
  have hm : 0 < max (Real.tan β) tmin := lt_of_lt_of_le ht (le_max_right _ _)
  exact ⟨le_max_right _ _, div_pos ha hm, by rw [twiFloored_real, Real.log_div ha.ne' hm.ne']⟩

/-- E: the floor is inactive where `t_min ≤ tan β`. -/
theorem twiFloored_eq_twi {a β tmin : ℝ} (h : tmin ≤ Real.tan β) :
    twiFloored a β tmin = twi a β := by
  rw [twiFloored_real, twi_real', max_eq_left h]

/-- B: `λ_f ≤ ln(a / t_min)`; with `t_min = 0.001` that is `ln a + ln 1000`. -/
theorem twiFloored_le {a β tmin : ℝ} (ha : 0 < a) (ht : 0 < tmin) :
    twiFloored a β tmin ≤ Real.log (a / tmin) ∧
      (tmin = 0.001 → Real.log (a / tmin) = Real.log a + Real.log 1000) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [twiFloored_real]
    exact Real.log_le_log (twiFloored_wellDefined ha ht).2.1
      (div_le_div_of_nonneg_left ha.le ht (le_max_right _ _))
  · rw [h, show a / (0.001 : ℝ) = a * 1000 by rw [div_eq_mul_inv]; norm_num,
      Real.log_mul ha.ne' (by norm_num)]

/-- M: strictly increasing in `a > 0`; non-increasing in `β ∈ [0, π/2)` (constant where
`tan β ≤ t_min`, so not strictly). -/
theorem twiFloored_mono {β tmin : ℝ} (ht : 0 < tmin) :
    StrictMonoOn (fun a : ℝ => twiFloored a β tmin) (Set.Ioi 0) ∧
      ∀ a : ℝ, 0 < a → AntitoneOn (fun b : ℝ => twiFloored a b tmin) (Set.Ico 0 (π / 2)) := by
  constructor
  · intro a ha b _ hab
    have hm : 0 < max (Real.tan β) tmin := lt_of_lt_of_le ht (le_max_right _ _)
    simp only [twiFloored_real]
    exact Real.log_lt_log (div_pos ha hm) (div_lt_div_of_pos_right hab hm)
  · intro a ha x hx y hy hxy
    have htxy : Real.tan x ≤ Real.tan y :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hx.1, pi_pos], hx.2⟩
        ⟨by linarith [hy.1, pi_pos], hy.2⟩ hxy
    have hmx : 0 < max (Real.tan x) tmin := lt_of_lt_of_le ht (le_max_right _ _)
    simp only [twiFloored_real]
    exact Real.log_le_log (twiFloored_wellDefined ha ht).2.1
      (div_le_div_of_nonneg_left ha.le hmx (max_le_max htxy le_rfl))

/-- `tan 0.001 / 0.001 < 1 + 4·10⁻⁷`, from `sin x ≤ x − x³/6 + x⁵/100` and `cos x ≥ 1 − x²/2`
(trigonometry only; used by `twiFloored_vs_docs`). -/
@[eemt_helper] theorem tan_milli_bound : Real.tan 0.001 / 0.001 < 1 + 4e-7 := by
  have hx : |(0.001 : ℝ)| ≤ 1 := by norm_num
  have hs := (abs_le.mp (Real.sin_bound hx)).2
  have hc := Real.one_sub_sq_div_two_le_cos (x := (0.001 : ℝ))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.001)] at hs
  have hcpos : 0 < Real.cos 0.001 := by nlinarith
  rw [Real.tan_eq_sin_div_cos, div_div, div_lt_iff₀ (by positivity)]
  norm_num at hs hc ⊢
  nlinarith

/-- X: the docs floor the angle instead of the gradient. The two agree for `β ≥ 0.001`; below,
the floored value exceeds the docs value by at most `ln(tan 0.001 / 0.001) < 4·10⁻⁷`. -/
@[eemt_divergence] theorem twiFloored_vs_docs {a β : ℝ} (ha : 0 < a) (hβ0 : 0 ≤ β)
    (hβ1 : β < π / 2) :
    ((0.001 : ℝ) ≤ β → Legacy.Docs.twiAngleFloor a β = twiFloored a β 0.001) ∧
      (β < 0.001 → 0 ≤ twiFloored a β 0.001 - Legacy.Docs.twiAngleFloor a β ∧
        twiFloored a β 0.001 - Legacy.Docs.twiAngleFloor a β < 4e-7) := by
  have hpi := pi_pos
  have hm : (0.001 : ℝ) < π / 2 := by linarith [pi_gt_three]
  have hmono := Real.strictMonoOn_tan.monotoneOn
  have hle_tan : (0.001 : ℝ) ≤ Real.tan 0.001 := Real.le_tan (by norm_num) hm
  constructor
  · intro h
    have ht : Real.tan 0.001 ≤ Real.tan β :=
      hmono ⟨by linarith, hm⟩ ⟨by linarith, hβ1⟩ h
    rw [Legacy.Docs.twiAngleFloor_real, twiFloored_real,
      max_eq_left (show (1 / 1000 : ℝ) ≤ β by norm_num at h ⊢; linarith),
      max_eq_left (show (0.001 : ℝ) ≤ Real.tan β by linarith)]
  · intro h
    have ht : Real.tan β ≤ Real.tan 0.001 := hmono ⟨by linarith, hβ1⟩ ⟨by linarith, hm⟩ h.le
    have hmax1 : (0.001 : ℝ) ≤ max (Real.tan β) 0.001 := le_max_right _ _
    have hmax2 : max (Real.tan β) 0.001 ≤ Real.tan 0.001 := max_le ht hle_tan
    have hT : 0 < Real.tan 0.001 := by linarith
    have hM : 0 < max (Real.tan β) 0.001 := by linarith
    have e : twiFloored a β 0.001 - Legacy.Docs.twiAngleFloor a β =
        Real.log (Real.tan 0.001 / max (Real.tan β) 0.001) := by
      rw [twiFloored_real, Legacy.Docs.twiAngleFloor_real,
        max_eq_right (show β ≤ 1 / 1000 by norm_num at h ⊢; linarith),
        show (1 / 1000 : ℝ) = 0.001 by norm_num,
        Real.log_div ha.ne' hM.ne', Real.log_div ha.ne' hT.ne', Real.log_div hT.ne' hM.ne']
      ring
    rw [e]
    constructor
    · exact Real.log_nonneg (by rw [le_div_iff₀ hM]; linarith)
    · calc Real.log (Real.tan 0.001 / max (Real.tan β) 0.001)
          ≤ Real.tan 0.001 / max (Real.tan β) 0.001 - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ Real.tan 0.001 / 0.001 - 1 := by
            gcongr
        _ < 4e-7 := by linarith [tan_milli_bound]

/-! ## SAGA suction factor -/

/-- W (suction factor only): for `t > 1`: `0 < s(β)` (every real `β`, so in particular `β ≥ 0`),
`s(0) = 1`, and `s(β) < 1` for `β > 0`. -/
theorem sagaSuction_props {t β : ℝ} (ht : 1 < t) :
    0 < sagaSuction t β ∧ sagaSuction t 0 = 1 ∧ (0 < β → sagaSuction t β < 1) := by
  have htp : 0 < t := by linarith
  have hb : 0 < 1 / t ^ β := by have := Real.rpow_pos_of_pos htp β; positivity
  refine ⟨?_, ?_, fun hβ' => ?_⟩
  · rw [sagaSuction_real]; exact Real.rpow_pos_of_pos hb _
  · rw [sagaSuction_real, Real.rpow_zero]; simp
  · rw [sagaSuction_real]
    have h1 : 1 < t ^ β := Real.one_lt_rpow ht hβ'
    exact Real.rpow_lt_one hb.le (by rw [div_lt_one (by linarith)]; exact h1) (Real.exp_pos _)

/-! ## D8 drop of the smoke test -/

/-- X: the diagonal distance `1.414` instead of `√2` scales every diagonal drop by
`√2 / 1.414 ∈ (1.00014, 1.00016)`. -/
theorem d8Drop_diag {dz c : ℝ} (hc : 0 < c) :
    d8Drop dz 1.414 c = √2 / 1.414 * d8Drop dz √2 c ∧
      (1.00014 : ℝ) < √2 / 1.414 ∧ √2 / 1.414 < 1.00016 := by
  have hs : (0 : ℝ) < √2 := by positivity
  refine ⟨by rw [d8Drop_real', d8Drop_real']; field_simp, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

end EEMT
