-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.TerrainHorizon.Aspect
/-!
# `terrain.northness` and the r.mapcalc degree-trig model

Kernel `EEMT.Terrain.northness` (gradient form `-q / √(1 + p² + q²)`) and
`EEMT.Terrain.northnessAngles` (documented form `cos c · sin β`, VZJ 2015 p. 8), canonical form of
SDR-012 A. The legacy forms of SDR-012 B (Python `cos β cos c`) and SDR-012 C (reemt.sh
`cos(slope_rad) * sin(aspect_rad)` under r.mapcalc's degree trig) are
`EEMT.Legacy.Terrain.northnessPython` and `northnessReemt`.

Float/ℝ: the gradient form is total on both. The vectors use the gradient form only.
-/
namespace EEMT.Terrain
open Real

@[eemt_bridge] theorem northness_real' (p q : ℝ) :
    northness p q = -q / Real.sqrt (1.0 + p * p + q * q) := rfl

@[eemt_bridge] theorem northness_real (p q : ℝ) :
    northness p q = -q / Real.sqrt (1 + p * p + q * q) := by
  rw [northness_real']; norm_num

@[eemt_bridge] theorem northnessAngles_real' (c β : ℝ) :
    northnessAngles c β = Real.cos c * Real.sin β := rfl

@[eemt_bridge] theorem northnessAngles_real (c β : ℝ) :
    northnessAngles c β = Real.sin β * Real.cos c := by
  rw [northnessAngles_real']; ring

@[eemt_bridge] theorem sinDeg_real (x : ℝ) : sinDeg x = Real.sin (x * (π / 180)) := by
  show Real.sin (degToRad x) = _; rw [degToRad_real]

@[eemt_bridge] theorem cosDeg_real (x : ℝ) : cosDeg x = Real.cos (x * (π / 180)) := by
  show Real.cos (degToRad x) = _; rw [degToRad_real]

/-- The r.mapcalc model: `sin`/`cos` of an angle given in degrees are the radian functions of the
same angle. -/
theorem sinDeg_radToDeg (x : ℝ) :
    sinDeg (radToDeg x) = Real.sin x ∧ cosDeg (radToDeg x) = Real.cos x := by
  constructor
  · show Real.sin (degToRad (radToDeg x)) = _; rw [degToRad_radToDeg]
  · show Real.cos (degToRad (radToDeg x)) = _; rw [degToRad_radToDeg]

/-- W: `1 + p² + q² > 0`, so the gradient form's division is a true division for all real `p, q`
(the trig form has no partial operation). -/
theorem northness_mul_denom (p q : ℝ) :
    northness p q * Real.sqrt (1 + p * p + q * q) = -q := by
  have h := Real.sqrt_pos.mpr (one_add_sumsq_pos p q)
  rw [northness_real]; field_simp

/-- E: documented = implemented. `cos(aspectCompass p q) · sin(slopeFromGradient p q)` equals the
gradient form for every real `p, q` (on flat cells both are 0, whatever the aspect value). -/
theorem northnessAngles_eq_northness (p q : ℝ) :
    northnessAngles (aspectCompass p q) (slopeFromGradient p q) = northness p q := by
  rw [northnessAngles_real', northness_real, sin_slopeFromGradient]
  rcases (sumsq_nonneg p q).lt_or_eq with h | h
  · rw [cos_aspectCompass h]
    have hr := Real.sqrt_pos.mpr h
    rw [div_mul_div_comm, mul_comm (-q), mul_div_mul_left _ _ hr.ne']
  · have hp : p = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    have hq : q = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    subst hp; subst hq; simp

/-- L: northness is the north component of the unit surface normal `n(β, c)` for every real
`p, q`. -/
theorem northness_eq_normalNorth (p q : ℝ) :
    northness p q = normalNorth (slopeFromGradient p q) (aspectCompass p q) := by
  rw [← northnessAngles_eq_northness, northnessAngles_real']
  show _ = Real.sin _ * Real.cos _; ring

/-- B: `-1 < n < 1` and `|n| ≤ sin β` (the paper's endpoints ±1 are limits as `β → π/2`). -/
theorem northness_bounds (p q : ℝ) :
    -1 < northness p q ∧ northness p q < 1 ∧
      |northness p q| ≤ Real.sin (slopeFromGradient p q) := by
  have hpos := one_add_sumsq_pos p q
  have hs := Real.sqrt_pos.mpr hpos
  have hq : |q| < Real.sqrt (1 + p * p + q * q) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg q) (by nlinarith [mul_self_nonneg p])
  have habs : |northness p q| < 1 := by
    rw [northness_real, abs_div, abs_neg, abs_of_pos hs, div_lt_one hs]; exact hq
  refine ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2, ?_⟩
  rw [northness_real, sin_slopeFromGradient, abs_div, abs_neg, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  exact Real.abs_le_sqrt (by nlinarith [mul_self_nonneg p])

/-- L: `n = 0` on flat cells and due east or west (`q = 0`); `n = sin β` due north (`p = 0`,
`q < 0`); `n = -sin β` due south (`p = 0`, `q > 0`). -/
theorem northness_special (p q : ℝ) :
    northness p 0 = 0 ∧
      (q < 0 → northness 0 q = Real.sin (slopeFromGradient 0 q)) ∧
      (0 < q → northness 0 q = -Real.sin (slopeFromGradient 0 q)) := by
  refine ⟨by rw [northness_real]; simp, fun hq => ?_, fun hq => ?_⟩ <;>
  · rw [northness_real, sin_slopeFromGradient]
    have h : Real.sqrt (0 * 0 + q * q) = |q| := by
      rw [show 0 * 0 + q * q = q ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rw [h]
    first
    | rw [abs_of_neg hq]
    | rw [abs_of_pos hq, neg_div]

/-- `q / √(a + q²) = sin(arctan(q / √a))` for `a > 0`. -/
@[eemt_helper] theorem div_sqrt_eq_sin_arctan {a : ℝ} (ha : 0 < a) (q : ℝ) :
    q / Real.sqrt (a + q * q) = Real.sin (Real.arctan (q / Real.sqrt a)) := by
  have hsa := Real.sqrt_pos.mpr ha
  rw [Real.sin_arctan, div_pow, Real.sq_sqrt ha.le]
  have h1 : 1 + q ^ 2 / a = (a + q * q) / a := by field_simp
  rw [h1, Real.sqrt_div' _ ha.le]
  have h2 : 0 < Real.sqrt (a + q * q) := Real.sqrt_pos.mpr (by nlinarith [mul_self_nonneg q])
  field_simp

/-- M: for fixed `p`, `n` is strictly decreasing in `q`. -/
theorem northness_strictAnti (p : ℝ) : StrictAnti (fun q : ℝ => northness p q) := by
  have ha : 0 < 1 + p * p := by nlinarith [mul_self_nonneg p]
  intro q1 q2 hq
  simp only [northness_real, neg_div]
  rw [neg_lt_neg_iff, show 1 + p * p + q1 * q1 = (1 + p * p) + q1 * q1 by ring,
    show 1 + p * p + q2 * q2 = (1 + p * p) + q2 * q2 by ring,
    div_sqrt_eq_sin_arctan ha, div_sqrt_eq_sin_arctan ha]
  apply Real.sin_arctan_strictMono
  exact div_lt_div_of_pos_right hq (Real.sqrt_pos.mpr ha)

/-- M: for a fixed aspect with `cos c > 0`, `n = cos c · sin β` is strictly increasing in
`β ∈ [0, π/2)`. -/
theorem northnessAngles_strictMonoOn {c : ℝ} (hc : 0 < Real.cos c) :
    StrictMonoOn (fun β : ℝ => northnessAngles c β) (Set.Ico 0 (π / 2)) := by
  intro x hx y hy hxy
  simp only [northnessAngles_real']
  apply mul_lt_mul_of_pos_left _ hc
  apply Real.strictMonoOn_sin ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
    ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ hxy

/-- The Eq. 11 northness term `346 n` as a quantity (dry-matter mass flux). -/
noncomputable def nppNorthnessTermQ (p q : ℝ) : Units.Qty Units.Dim.massFlux :=
  (northness p q) • Units.Qty.of 346 Units.gPerM2PerYr

/-- The VZJ 2015 Eq. 11 coefficient: `346 n` g m⁻² yr⁻¹ = `346 n / 1000 / (365 · 86400)`
kg m⁻² s⁻¹. This checks the coefficient's unit conversion only: it holds for any real in place of
`northness p q`, so it is a helper, not the row's unit statement. -/
@[eemt_helper] theorem northness_units (p q : ℝ) :
    (nppNorthnessTermQ p q).valIn Units.gPerM2PerYr = 346 * northness p q ∧
      (nppNorthnessTermQ p q).si = 346 * northness p q / 1000 / (365 * 86400) := by
  have hf := Units.gPerM2PerYr.pos.ne'
  constructor
  · simp only [nppNorthnessTermQ, Units.Qty.valIn, Units.Qty.smul_si, Units.Qty.of_si]
    field_simp
  · simp only [nppNorthnessTermQ, Units.Qty.smul_si, Units.Qty.of_si, Units.gPerM2PerYr,
      Units.Unit.div_factor, Units.Unit.mul_factor, Units.gram, Units.meter, Units.year365]
    ring

/-- U (restated): northness is dimensionless. Through the kernel: computed from the Horn gradient
of a window whose elevations and cell sizes are lengths read in any unit `u`, it equals the value
computed in metres (the gradient is length / length, and `n` is a function of the gradient only). -/
@[eemt_unit_bridge] theorem northness_unit_invariant (u : Units.Unit Units.Dim.length)
    (zNW zN zNE zW zE zSW zS zSE dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    northness
        (hornDzDx (Units.Qty.of zNW u).si (Units.Qty.of zW u).si (Units.Qty.of zSW u).si
          (Units.Qty.of zNE u).si (Units.Qty.of zE u).si (Units.Qty.of zSE u).si
          (Units.Qty.of dx u).si)
        (hornDzDy (Units.Qty.of zNW u).si (Units.Qty.of zN u).si (Units.Qty.of zNE u).si
          (Units.Qty.of zSW u).si (Units.Qty.of zS u).si (Units.Qty.of zSE u).si
          (Units.Qty.of dy u).si) =
      northness (hornDzDx zNW zW zSW zNE zE zSE dx) (hornDzDy zNW zN zNE zSW zS zSE dy) := by
  have hk := u.pos
  have hx : hornDzDx (zNW * u.factor) (zW * u.factor) (zSW * u.factor) (zNE * u.factor)
      (zE * u.factor) (zSE * u.factor) (dx * u.factor) = hornDzDx zNW zW zSW zNE zE zSE dx := by
    rw [hornDzDx_real, hornDzDx_real]; field_simp
  have hy : hornDzDy (zNW * u.factor) (zN * u.factor) (zNE * u.factor) (zSW * u.factor)
      (zS * u.factor) (zSE * u.factor) (dy * u.factor) = hornDzDy zNW zN zNE zSW zS zSE dy := by
    rw [hornDzDy_real, hornDzDy_real]; field_simp
  simp only [Units.Qty.of_si]
  rw [hx, hy]

/-- X (SDR-012 B, divergence): the Python form `cos β cos c` is `n / tan β` for `0 < β < π/2`. -/
@[eemt_divergence] theorem northnessPython_eq_div_tan (c : ℝ) {β : ℝ} (h0 : 0 < β)
    (h1 : β < π / 2) :
    Legacy.Terrain.northnessPython β c = northnessAngles c β / Real.tan β := by
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  show Real.cos β * Real.cos c = _
  rw [northnessAngles_real', Real.tan_eq_sin_div_cos]
  field_simp

/-- X (SDR-012 B): it equals `n` iff `β = π/4` or `cos c = 0`. -/
@[eemt_divergence] theorem northnessPython_eq_iff (c : ℝ) {β : ℝ} (h0 : 0 < β)
    (h1 : β < π / 2) :
    Legacy.Terrain.northnessPython β c = northnessAngles c β ↔ β = π / 4 ∨ Real.cos c = 0 := by
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  show Real.cos β * Real.cos c = Real.cos c * Real.sin β ↔ _
  have key : Real.cos β = Real.sin β ↔ β = π / 4 := by
    constructor
    · intro h
      have ht : Real.tan β = Real.tan (π / 4) := by
        rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, ← h, div_self hcos.ne']
      exact Real.injOn_tan ⟨by linarith, h1⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht
    · rintro rfl; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  constructor
  · intro h
    have h' : Real.cos c * (Real.cos β - Real.sin β) = 0 := by linarith
    rcases mul_eq_zero.mp h' with hc | hb
    · exact Or.inr hc
    · exact Or.inl (key.mp (by linarith))
  · rintro (hb | hc)
    · rw [key.mpr hb]; ring
    · rw [hc]; ring

/-- X (SDR-012 B): on a flat cell with the gdaldem `-zero_for_flat` sentinel (`β = 0`, `c = 0`)
the Python form is 1, whereas northness is 0. -/
@[eemt_divergence] theorem northnessPython_flat :
    Legacy.Terrain.northnessPython (0 : ℝ) 0 = 1 ∧ northness (0 : ℝ) 0 = 0 := by
  refine ⟨?_, by rw [northness_real]; simp⟩
  show Real.cos 0 * Real.cos 0 = 1; simp

/-- `sinDeg (2π) = sin(π²/90) ∈ (0.109442, 0.109444)`, i.e. `0.10944` to five decimals (Mathlib
`Real.sin_ge_sub_cube` below, `Real.sin_bound` with remainder `|x|⁵/100` above, and
`3.141592 < π < 3.141593`). -/
@[eemt_helper] theorem sinDeg_two_pi_bounds :
    (0.109442 : ℝ) < sinDeg (2 * π) ∧ sinDeg (2 * π) < 0.109444 := by
  rw [sinDeg_real]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  set x := 2 * π * (π / 180) with hx
  have hxlo : 0.1096622 < x := by rw [hx]; nlinarith
  have hxhi : x < 0.1096623 := by rw [hx]; nlinarith
  have hx0 : 0 < x := by linarith
  have hb := Real.sin_bound (x := x) (by rw [abs_of_pos hx0]; linarith)
  rw [abs_of_pos hx0, abs_le] at hb
  have hlo := Real.sin_ge_sub_cube hx0.le
  have hx3lo : (0.1096622 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hxlo (by norm_num) (by norm_num)
  have hx3hi : x ^ 3 < (0.1096623 : ℝ) ^ 3 := pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
  have hx5hi : x ^ 5 < (0.1096623 : ℝ) ^ 5 := pow_lt_pow_left₀ hxhi hx0.le (by norm_num)
  norm_num at hx3lo hx3hi hx5hi
  constructor
  · linarith
  · linarith [hb.2]

/-- X (SDR-012 C, divergence): reemt.sh's `cos(slope_rad) * sin(aspect_rad)` under r.mapcalc's
degree trig lies in `(0, sinDeg 2π]` for `β ∈ [0, π/2)`, `c ∈ (0, 2π]` (radian rasters), with
`0.109442 < sinDeg 2π < 0.109444` (the registry's `0.10944` to five decimals); it is positive for
south-facing slopes, whereas northness there is negative (witness `β = π/6`, `c = π`: canonical
`-1/2`). -/
@[eemt_divergence] theorem northnessReemt_range {β c : ℝ} (hb0 : 0 ≤ β) (hb1 : β < π / 2)
    (hc0 : 0 < c) (hc1 : c ≤ 2 * π) :
    0 < Legacy.Terrain.northnessReemt β c ∧
      Legacy.Terrain.northnessReemt β c ≤ sinDeg (2 * π) ∧
      (0.109442 : ℝ) < sinDeg (2 * π) ∧ sinDeg (2 * π) < 0.109444 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  -- the cosine argument lies in [0, π/2)
  have hcosarg : β * (π / 180) < π / 2 := by nlinarith
  have hcos0 : 0 < Real.cos (β * (π / 180)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hcosarg⟩
  have hcos1 : Real.cos (β * (π / 180)) ≤ 1 := Real.cos_le_one _
  -- the sine argument lies in (0, π/2]
  have hsarg0 : 0 < c * (π / 180) := by positivity
  have hsarg1 : c * (π / 180) ≤ 2 * π * (π / 180) := by
    exact mul_le_mul_of_nonneg_right hc1 (by positivity)
  have h2pi : 2 * π * (π / 180) ≤ π / 2 := by nlinarith
  have hsin0 : 0 < Real.sin (c * (π / 180)) :=
    Real.sin_pos_of_pos_of_lt_pi hsarg0 (by linarith)
  have hsinle : Real.sin (c * (π / 180)) ≤ Real.sin (2 * π * (π / 180)) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by nlinarith, h2pi⟩ hsarg1
  have hs2 : 0 ≤ Real.sin (2 * π * (π / 180)) := by linarith
  have hB := sinDeg_two_pi_bounds
  show 0 < cosDeg β * sinDeg c ∧ cosDeg β * sinDeg c ≤ sinDeg (2 * π) ∧
    (0.109442 : ℝ) < sinDeg (2 * π) ∧ sinDeg (2 * π) < 0.109444
  refine ⟨?_, ?_, hB⟩
  · rw [cosDeg_real, sinDeg_real]; exact mul_pos hcos0 hsin0
  · rw [cosDeg_real, sinDeg_real, sinDeg_real]
    calc Real.cos (β * (π / 180)) * Real.sin (c * (π / 180))
          ≤ 1 * Real.sin (c * (π / 180)) := mul_le_mul_of_nonneg_right hcos1 hsin0.le
        _ ≤ Real.sin (2 * π * (π / 180)) := by linarith

/-- X (SDR-012 C): the witness `β = 30°`, `c = 180°` (radians): reemt.sh gives a positive value,
northness is `-1/2`. -/
@[eemt_divergence] theorem northnessReemt_south_witness :
    0 < Legacy.Terrain.northnessReemt (π / 6) π ∧ northnessAngles π (π / 6) = -1 / 2 := by
  have hpi := Real.pi_pos
  refine ⟨(northnessReemt_range (by positivity) (by linarith) hpi (by linarith)).1, ?_⟩
  rw [northnessAngles_real', Real.cos_pi, Real.sin_pi_div_six]; ring

end EEMT.Terrain
