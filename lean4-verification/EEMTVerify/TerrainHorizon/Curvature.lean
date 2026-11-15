-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.TerrainHorizon.Slope
/-!
# Curvature (tier 2): `terrain.curvature_profile_tangential`, `terrain.curvature_plan_contour`,
`terrain.grass_second_derivatives`

Kernels `EEMT.Terrain.profileCurvature`, `tangentialCurvature`, `planCurvature`, `grassDxx`
(with `grassDyy`, `grassDxy`), sign convention of SDR-036 A (convex positive, true derivatives,
x east, y north). The notebook forms are `EEMT.Legacy.Terrain.*CurvatureNotebook*`.

Float/ℝ: every curvature divides by `g²`; vectors keep `g² ≥ 0.001²` (GRASS's gradmin).
-/
namespace EEMT.Terrain
open Real

/-! ## Bridges -/

@[eemt_helper] theorem elem_sqrt_real (x : ℝ) : Elem.sqrt x = Real.sqrt x := rfl

@[eemt_bridge] theorem profileCurvature_real' (zx zy zxx zxy zyy : ℝ) :
    profileCurvature zx zy zxx zxy zyy =
      -(zxx * zx * zx + 2.0 * zxy * zx * zy + zyy * zy * zy) /
        ((zx * zx + zy * zy) * ((1.0 + (zx * zx + zy * zy)) *
          Real.sqrt (1.0 + (zx * zx + zy * zy)))) := rfl

@[eemt_bridge] theorem profileCurvature_real (zx zy zxx zxy zyy : ℝ) :
    profileCurvature zx zy zxx zxy zyy =
      -(zxx * zx * zx + 2 * zxy * zx * zy + zyy * zy * zy) /
        ((zx * zx + zy * zy) * ((1 + (zx * zx + zy * zy)) *
          Real.sqrt (1 + (zx * zx + zy * zy)))) := by
  rw [profileCurvature_real']; norm_num

@[eemt_bridge] theorem tangentialCurvature_real' (zx zy zxx zxy zyy : ℝ) :
    tangentialCurvature zx zy zxx zxy zyy =
      -(zxx * zy * zy - 2.0 * zxy * zx * zy + zyy * zx * zx) /
        ((zx * zx + zy * zy) * Real.sqrt (1.0 + (zx * zx + zy * zy))) := rfl

@[eemt_bridge] theorem tangentialCurvature_real (zx zy zxx zxy zyy : ℝ) :
    tangentialCurvature zx zy zxx zxy zyy =
      -(zxx * zy * zy - 2 * zxy * zx * zy + zyy * zx * zx) /
        ((zx * zx + zy * zy) * Real.sqrt (1 + (zx * zx + zy * zy))) := by
  rw [tangentialCurvature_real']; norm_num

@[eemt_bridge] theorem planCurvature_real' (zx zy zxx zxy zyy : ℝ) :
    planCurvature zx zy zxx zxy zyy =
      -(zxx * zy * zy - 2.0 * zxy * zx * zy + zyy * zx * zx) /
        ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) := rfl

@[eemt_bridge] theorem planCurvature_real (zx zy zxx zxy zyy : ℝ) :
    planCurvature zx zy zxx zxy zyy =
      -(zxx * zy * zy - 2 * zxy * zx * zy + zyy * zx * zx) /
        ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) := by
  rw [planCurvature_real']; norm_num

@[eemt_bridge] theorem grassDxx_real' (c1 c2 c3 c4 c5 c6 c7 c8 c9 H : ℝ) :
    grassDxx c1 c2 c3 c4 c5 c6 c7 c8 c9 H =
      -((c1 + c3 + c7 + c9 - 8.0 * c5) + (4.0 * c4 + 4.0 * c6 - 2.0 * c8 - 2.0 * c2)) /
        (0.09375 * (H * H)) := rfl

@[eemt_bridge] theorem grassDxx_real (c1 c2 c3 c4 c5 c6 c7 c8 c9 H : ℝ) :
    grassDxx c1 c2 c3 c4 c5 c6 c7 c8 c9 H =
      -((c1 + c3 + c7 + c9 - 8 * c5) + (4 * c4 + 4 * c6 - 2 * c8 - 2 * c2)) /
        (3 / 32 * (H * H)) := by
  rw [grassDxx_real']; norm_num

@[eemt_bridge] theorem grassDyy_real (c1 c2 c3 c4 c5 c6 c7 c8 c9 V : ℝ) :
    grassDyy c1 c2 c3 c4 c5 c6 c7 c8 c9 V =
      -((c1 + c3 + c7 + c9 - 8 * c5) + (4 * c8 + 4 * c2 - 2 * c4 - 2 * c6)) /
        (3 / 32 * (V * V)) := by
  show -((c1 + c3 + c7 + c9 - 8.0 * c5) + (4.0 * c8 + 4.0 * c2 - 2.0 * c4 - 2.0 * c6)) /
    ((0.09375 : ℝ) * (V * V)) = _
  norm_num

@[eemt_bridge] theorem grassDxy_real (c1 c3 c7 c9 H V : ℝ) :
    grassDxy c1 c3 c7 c9 H V = -(c7 - c9 + c3 - c1) / (1 / 16 * (H * V)) := by
  show -(c7 - c9 + c3 - c1) / ((0.0625 : ℝ) * (H * V)) = _
  norm_num

/-! ## `terrain.curvature_profile_tangential` -/

/-- W: with GRASS's guard `g > gradmin = 0.001` both denominators are positive. -/
theorem curvature_denoms_pos {zx zy : ℝ} (hg : 0.001 < Real.sqrt (zx * zx + zy * zy)) :
    0 < (zx * zx + zy * zy) * ((1 + (zx * zx + zy * zy)) * Real.sqrt (1 + (zx * zx + zy * zy))) ∧
      0 < (zx * zx + zy * zy) * Real.sqrt (1 + (zx * zx + zy * zy)) := by
  have hg2 : 0 < zx * zx + zy * zy := by
    by_contra h
    have h0 : zx * zx + zy * zy = 0 := le_antisymm (not_lt.mp h) (sumsq_nonneg zx zy)
    rw [h0, Real.sqrt_zero] at hg; norm_num at hg
  have h1 : 0 < 1 + (zx * zx + zy * zy) := by linarith
  have hs := Real.sqrt_pos.mpr h1
  exact ⟨by positivity, by positivity⟩

/-- L: both vanish on planes (`z_xx = z_xy = z_yy = 0`) ... -/
theorem curvatures_plane (zx zy : ℝ) :
    profileCurvature zx zy 0 0 0 = 0 ∧ tangentialCurvature zx zy 0 0 0 = 0 := by
  rw [profileCurvature_real, tangentialCurvature_real]; simp

/-- L: ... and change sign under `z ↦ -z` (every derivative negated). -/
theorem curvatures_neg (zx zy zxx zxy zyy : ℝ) :
    profileCurvature (-zx) (-zy) (-zxx) (-zxy) (-zyy) = -profileCurvature zx zy zxx zxy zyy ∧
      tangentialCurvature (-zx) (-zy) (-zxx) (-zxy) (-zyy) =
        -tangentialCurvature zx zy zxx zxy zyy := by
  simp only [profileCurvature_real, tangentialCurvature_real, neg_mul_neg]
  constructor <;> ring

/-- E: GRASS's expressions (written without a minus) evaluated at its negated derivatives
`dx = -z_x`, `dy = -z_y`, `dxx = -z_xx`, `dxy = -z_xy`, `dyy = -z_yy` are the registry forms. -/
theorem grass_curv_eq (zx zy zxx zxy zyy : ℝ) :
    Grass.pcurv (-zx) (-zy) (-zxx) (-zxy) (-zyy) = profileCurvature zx zy zxx zxy zyy ∧
      Grass.tcurv (-zx) (-zy) (-zxx) (-zxy) (-zyy) = tangentialCurvature zx zy zxx zxy zyy := by
  simp only [profileCurvature_real, tangentialCurvature_real, Grass.pcurv, Grass.tcurv,
    neg_mul_neg, elem_sqrt_real]
  norm_num
  constructor <;> ring

/-- L: convex positive. With `z_x = 0`, `z_y ≠ 0`, `z_xy = 0`: `z_yy < 0` (convex along the flow
line) gives `κ_p > 0`, and `z_xx < 0` (convex across the contour) gives `κ_t > 0`. -/
theorem curvatures_convex_pos {zy zxx zyy : ℝ} (hy : zy ≠ 0) :
    (zyy < 0 → 0 < profileCurvature 0 zy zxx 0 zyy) ∧
      (zxx < 0 → 0 < tangentialCurvature 0 zy zxx 0 zyy) := by
  have hy2 : 0 < zy * zy := mul_self_pos.mpr hy
  have hs := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 + (0 * 0 + zy * zy))
  constructor <;> intro h
  · rw [profileCurvature_real]
    apply div_pos _ (by simp only [zero_mul, zero_add]; positivity)
    nlinarith
  · rw [tangentialCurvature_real]
    apply div_pos _ (by simp only [zero_mul, zero_add]; positivity)
    nlinarith

/-- X (SDR-036, divergence): the notebook 'profile curvature' without its `1e-10` guard,
`N_p / g³`, is `-κ_p (1 + g²)^{3/2} / g` ... -/
@[eemt_divergence] theorem profileNotebook_eq {zx zy zxx zxy zyy : ℝ}
    (hg : 0 < zx * zx + zy * zy) :
    Legacy.Terrain.profileCurvatureNotebookUnguarded zx zy zxx zxy zyy =
      -profileCurvature zx zy zxx zxy zyy *
        ((1 + (zx * zx + zy * zy)) * Real.sqrt (1 + (zx * zx + zy * zy))) /
        Real.sqrt (zx * zx + zy * zy) := by
  have h1 : 0 < 1 + (zx * zx + zy * zy) := by linarith
  have hs1 := Real.sqrt_pos.mpr h1
  have hs := Real.sqrt_pos.mpr hg
  show (zxx * zx * zx + 2.0 * zxy * zx * zy + zyy * zy * zy) /
    ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) = _
  rw [profileCurvature_real]
  norm_num
  field_simp
  ring

/-- X (SDR-036): ... so it equals `κ_p` only where `N_p = 0` (the factor `-(1+g²)^{3/2}/g` is
negative, never 1). The registry's decimal witness (GRASS +0.001963 vs notebook -0.017889) is not
re-derived here. -/
@[eemt_divergence] theorem profileNotebook_eq_iff {zx zy zxx zxy zyy : ℝ}
    (hg : 0 < zx * zx + zy * zy) :
    Legacy.Terrain.profileCurvatureNotebookUnguarded zx zy zxx zxy zyy =
        profileCurvature zx zy zxx zxy zyy ↔ profileNumer zx zy zxx zxy zyy = 0 := by
  have h1 : 0 < 1 + (zx * zx + zy * zy) := by linarith
  have hs1 := Real.sqrt_pos.mpr h1
  have hs := Real.sqrt_pos.mpr hg
  have hN : profileNumer zx zy zxx zxy zyy = zxx * zx * zx + 2 * zxy * zx * zy + zyy * zy * zy := by
    show zxx * zx * zx + (2.0 : ℝ) * zxy * zx * zy + zyy * zy * zy = _; norm_num
  have hL : Legacy.Terrain.profileCurvatureNotebookUnguarded zx zy zxx zxy zyy =
      (zxx * zx * zx + 2 * zxy * zx * zy + zyy * zy * zy) /
        ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) := by
    show (zxx * zx * zx + 2.0 * zxy * zx * zy + zyy * zy * zy) /
      ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) = _
    norm_num
  rw [hL, profileCurvature_real, hN]
  have hA : 0 < (zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy) := by positivity
  have hB : 0 < (zx * zx + zy * zy) *
      ((1 + (zx * zx + zy * zy)) * Real.sqrt (1 + (zx * zx + zy * zy))) := by positivity
  generalize zxx * zx * zx + 2 * zxy * zx * zy + zyy * zy * zy = N at *
  generalize (zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy) = A at *
  generalize (zx * zx + zy * zy) *
      ((1 + (zx * zx + zy * zy)) * Real.sqrt (1 + (zx * zx + zy * zy))) = B at *
  constructor
  · intro h
    rw [div_eq_div_iff hA.ne' hB.ne'] at h
    have h2 : N * (A + B) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · linarith
  · intro h; subst h; simp

/-! ## `terrain.curvature_plan_contour` -/

/-- W: defined for `g > 0` (denominator `g³ > 0`). -/
theorem planCurvature_denom_pos {zx zy : ℝ} (hg : 0 < zx * zx + zy * zy) :
    0 < (zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy) := by
  have := Real.sqrt_pos.mpr hg; positivity

/-- E: `κ_t = κ_c · g / √(1 + g²)` for `g > 0`. -/
theorem tangential_eq_plan {zx zy zxx zxy zyy : ℝ} (hg : 0 < zx * zx + zy * zy) :
    tangentialCurvature zx zy zxx zxy zyy =
      planCurvature zx zy zxx zxy zyy * Real.sqrt (zx * zx + zy * zy) /
        Real.sqrt (1 + (zx * zx + zy * zy)) := by
  have hs := Real.sqrt_pos.mpr hg
  have hs1 := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 1 + (zx * zx + zy * zy))
  rw [tangentialCurvature_real, planCurvature_real, div_mul_eq_mul_div, div_div,
    mul_right_comm (zx * zx + zy * zy) (Real.sqrt (zx * zx + zy * zy)),
    mul_div_mul_right _ _ hs.ne']

/-- X (SDR-036, divergence): the notebook plan form without its guard is `-κ_c` ... -/
@[eemt_divergence] theorem planNotebook_eq (zx zy zxx zxy zyy : ℝ) :
    Legacy.Terrain.planCurvatureNotebookUnguarded zx zy zxx zxy zyy =
      -planCurvature zx zy zxx zxy zyy := by
  show (zxx * zy * zy - 2.0 * zxy * zx * zy + zyy * zx * zx) /
    ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) = _
  rw [planCurvature_real]; norm_num; ring

/-- X (SDR-036): ... so it equals `κ_c` only where the numerator is 0 (for `g > 0`). -/
@[eemt_divergence] theorem planNotebook_eq_iff {zx zy zxx zxy zyy : ℝ}
    (hg : 0 < zx * zx + zy * zy) :
    Legacy.Terrain.planCurvatureNotebookUnguarded zx zy zxx zxy zyy =
        planCurvature zx zy zxx zxy zyy ↔ contourNumer zx zy zxx zxy zyy = 0 := by
  have hd := planCurvature_denom_pos (zx := zx) (zy := zy) hg
  have hN : contourNumer zx zy zxx zxy zyy = zxx * zy * zy - 2 * zxy * zx * zy + zyy * zx * zx := by
    show zxx * zy * zy - (2.0 : ℝ) * zxy * zx * zy + zyy * zx * zx = _; norm_num
  rw [planNotebook_eq, planCurvature_real, hN]
  constructor
  · intro h
    rw [neg_div, neg_neg] at h
    have h2 : (zxx * zy * zy - 2 * zxy * zx * zy + zyy * zx * zx) /
        ((zx * zx + zy * zy) * Real.sqrt (zx * zx + zy * zy)) = 0 := by linarith
    rcases div_eq_zero_iff.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hd.ne'
  · intro h; rw [h]; simp

/-! ## `terrain.grass_second_derivatives` -/

/-- W: for `H, V > 0` every denominator is positive (true divisions). -/
theorem grassSecond_denoms_pos {H V : ℝ} (hH : 0 < H) (hV : 0 < V) :
    0 < 3 / 32 * (H * H) ∧ 0 < 3 / 32 * (V * V) ∧ 0 < 1 / 16 * (H * V) :=
  ⟨by positivity, by positivity, by positivity⟩

/-- L: exact (negated) on quadratics: on the stencil with spacings `Δx, Δy` and `H = 8Δx`,
`V = 8Δy`: `dxx = -2d`, `dyy = -2f`, `dxy = -e`. -/
theorem grassSecond_quadratic (a b c d e f : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    let z := quadSurface a b c d e f
    grassDxx (z (-dx) dy) (z 0 dy) (z dx dy) (z (-dx) 0) (z 0 0) (z dx 0) (z (-dx) (-dy))
        (z 0 (-dy)) (z dx (-dy)) (8 * dx) = -2 * d ∧
      grassDyy (z (-dx) dy) (z 0 dy) (z dx dy) (z (-dx) 0) (z 0 0) (z dx 0) (z (-dx) (-dy))
        (z 0 (-dy)) (z dx (-dy)) (8 * dy) = -2 * f ∧
      grassDxy (z (-dx) dy) (z dx dy) (z (-dx) (-dy)) (z dx (-dy)) (8 * dx) (8 * dy) = -e := by
  intro z
  simp only [z, grassDxx_real, grassDyy_real, grassDxy_real, quadSurface]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- L: linear in the window, and all three vanish on planes `a + b x + c y`. -/
theorem grassSecond_plane (a b c : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    let z := quadSurface a b c 0 0 0
    grassDxx (z (-dx) dy) (z 0 dy) (z dx dy) (z (-dx) 0) (z 0 0) (z dx 0) (z (-dx) (-dy))
        (z 0 (-dy)) (z dx (-dy)) (8 * dx) = 0 ∧
      grassDyy (z (-dx) dy) (z 0 dy) (z dx dy) (z (-dx) 0) (z 0 0) (z dx 0) (z (-dx) (-dy))
        (z 0 (-dy)) (z dx (-dy)) (8 * dy) = 0 ∧
      grassDxy (z (-dx) dy) (z dx dy) (z (-dx) (-dy)) (z dx (-dy)) (8 * dx) (8 * dy) = 0 := by
  have h := grassSecond_quadratic a b c 0 0 0 hdx hdy
  simp only [mul_zero, neg_zero] at h
  exact h

/-- L: linear in the window. -/
theorem grassDxx_linear (k l c1 c2 c3 c4 c5 c6 c7 c8 c9 y1 y2 y3 y4 y5 y6 y7 y8 y9 H : ℝ) :
    grassDxx (k * c1 + l * y1) (k * c2 + l * y2) (k * c3 + l * y3) (k * c4 + l * y4)
        (k * c5 + l * y5) (k * c6 + l * y6) (k * c7 + l * y7) (k * c8 + l * y8)
        (k * c9 + l * y9) H =
      k * grassDxx c1 c2 c3 c4 c5 c6 c7 c8 c9 H + l * grassDxx y1 y2 y3 y4 y5 y6 y7 y8 y9 H := by
  simp only [grassDxx_real]; ring

end EEMT.Terrain
