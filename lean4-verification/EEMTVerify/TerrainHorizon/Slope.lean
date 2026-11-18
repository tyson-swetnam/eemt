-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.TerrainHorizon.Gradient
/-!
# `terrain.slope_from_gradient`

Kernel `EEMT.Terrain.slopeFromGradient` (EEMTKernel.TerrainHorizon): `β = atan √(p² + q²)`
(SDR-034 A for the cell sizes in `p`, `q`). Properties over ℝ; the legacy cell-size defect of the
rsun Python and WASM bindings is `EEMT.Legacy.Terrain.slopeUnitCell`.

Float/ℝ: the kernel is total on both (`p² + q² ≥ 0`); no point is excluded from the vectors.
-/
namespace EEMT.Terrain
open Real

@[eemt_helper] theorem sumsq_nonneg (p q : ℝ) : 0 ≤ p * p + q * q :=
  add_nonneg (mul_self_nonneg p) (mul_self_nonneg q)

@[eemt_helper] theorem one_add_sumsq_pos (p q : ℝ) : 0 < 1 + p * p + q * q := by
  nlinarith [mul_self_nonneg p, mul_self_nonneg q]

@[eemt_bridge] theorem slopeFromGradient_real' (p q : ℝ) :
    slopeFromGradient p q = Real.arctan (Real.sqrt (p * p + q * q)) := rfl

@[eemt_bridge] theorem slopeFromGradient_real (p q : ℝ) :
    slopeFromGradient p q = Real.arctan (Real.sqrt (p ^ 2 + q ^ 2)) := by
  rw [slopeFromGradient_real']; ring_nf

@[eemt_bridge] theorem slopePercent_real (p q : ℝ) :
    slopePercent p q = 100 * Real.sqrt (p * p + q * q) := by
  show (100.0 : ℝ) * Real.sqrt (p * p + q * q) = _; norm_num

@[eemt_bridge] theorem radToDeg_real (x : ℝ) : radToDeg x = x * (180 / π) := by
  show x * ((180.0 : ℝ) / Real.pi) = _; norm_num

@[eemt_bridge] theorem degToRad_real (x : ℝ) : degToRad x = x * (π / 180) := by
  show x * (Real.pi / (180.0 : ℝ)) = _; norm_num

/-- W: the square root is applied on its domain for all real `p, q`: `p·p + q·q ≥ 0`, and through
the kernel `tan β` squares back to `p·p + q·q`. -/
theorem slopeFromGradient_sqrt_dom (p q : ℝ) :
    0 ≤ p * p + q * q ∧ Real.tan (slopeFromGradient p q) ^ 2 = p * p + q * q := by
  refine ⟨sumsq_nonneg p q, ?_⟩
  rw [slopeFromGradient_real', Real.tan_arctan, Real.sq_sqrt (sumsq_nonneg p q)]

/-- B: `0 ≤ β < π/2`. -/
theorem slopeFromGradient_bounds (p q : ℝ) :
    0 ≤ slopeFromGradient p q ∧ slopeFromGradient p q < π / 2 := by
  rw [slopeFromGradient_real']
  exact ⟨Real.arctan_nonneg.mpr (Real.sqrt_nonneg _), Real.arctan_lt_pi_div_two _⟩

/-- M: `β` is strictly increasing in `g² = p² + q²`. -/
theorem slopeFromGradient_lt_iff (p q p' q' : ℝ) :
    slopeFromGradient p q < slopeFromGradient p' q' ↔ p * p + q * q < p' * p' + q' * q' := by
  simp only [slopeFromGradient_real']
  rw [Real.arctan_strictMono.lt_iff_lt, Real.sqrt_lt_sqrt_iff (sumsq_nonneg p q)]

/-- M: hence strictly increasing in `|p|` for fixed `q`. -/
theorem slopeFromGradient_lt_of_abs_lt (q : ℝ) {p p' : ℝ} (h : |p| < |p'|) :
    slopeFromGradient p q < slopeFromGradient p' q := by
  rw [slopeFromGradient_lt_iff]
  have := sq_lt_sq.mpr h
  nlinarith

/-- `tan β = √(p² + q²)`. -/
theorem tan_slopeFromGradient (p q : ℝ) :
    Real.tan (slopeFromGradient p q) = Real.sqrt (p * p + q * q) := by
  rw [slopeFromGradient_real', Real.tan_arctan]

/-- `cos β = 1 / √(1 + p² + q²)`. -/
theorem cos_slopeFromGradient (p q : ℝ) :
    Real.cos (slopeFromGradient p q) = 1 / Real.sqrt (1 + p * p + q * q) := by
  rw [slopeFromGradient_real', Real.cos_arctan, Real.sq_sqrt (sumsq_nonneg p q), add_assoc]

/-- `sin β = √(p² + q²) / √(1 + p² + q²)`. -/
theorem sin_slopeFromGradient (p q : ℝ) :
    Real.sin (slopeFromGradient p q) = Real.sqrt (p * p + q * q) / Real.sqrt (1 + p * p + q * q) := by
  rw [slopeFromGradient_real', Real.sin_arctan, Real.sq_sqrt (sumsq_nonneg p q), add_assoc]

/-- L: `β = 0` iff `p = q = 0`; `tan β = g`; `cos β = 1/√(1 + p² + q²)`;
`sin β = g/√(1 + p² + q²)`. -/
theorem slopeFromGradient_special (p q : ℝ) :
    (slopeFromGradient p q = 0 ↔ p = 0 ∧ q = 0) ∧
      Real.tan (slopeFromGradient p q) = Real.sqrt (p * p + q * q) ∧
      Real.cos (slopeFromGradient p q) = 1 / Real.sqrt (1 + p * p + q * q) ∧
      Real.sin (slopeFromGradient p q) =
        Real.sqrt (p * p + q * q) / Real.sqrt (1 + p * p + q * q) := by
  refine ⟨?_, tan_slopeFromGradient p q, cos_slopeFromGradient p q, sin_slopeFromGradient p q⟩
  rw [slopeFromGradient_real', Real.arctan_eq_zero_iff, Real.sqrt_eq_zero (sumsq_nonneg p q)]
  constructor
  · intro h
    have hp : p * p = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    have hq : q * q = 0 := by nlinarith [mul_self_nonneg p, mul_self_nonneg q]
    exact ⟨mul_self_eq_zero.mp hp, mul_self_eq_zero.mp hq⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- E: the percent slope `100 √(p² + q²)` (GRASS `format=percent`, gdaldem `-p`) is `100 tan β`. -/
theorem slopePercent_eq_tan (p q : ℝ) :
    slopePercent p q = 100 * Real.tan (slopeFromGradient p q) := by
  rw [slopePercent_real, tan_slopeFromGradient]

/-- U (restated: the units layer has no angle dimension): the slope in degrees is `β · 180/π` and
lies in `[0, 90)`. -/
theorem slopeFromGradient_deg (p q : ℝ) :
    radToDeg (slopeFromGradient p q) = slopeFromGradient p q * (180 / π) ∧
      0 ≤ radToDeg (slopeFromGradient p q) ∧ radToDeg (slopeFromGradient p q) < 90 := by
  obtain ⟨h0, h1⟩ := slopeFromGradient_bounds p q
  have hpi := Real.pi_pos
  rw [radToDeg_real]
  refine ⟨rfl, by positivity, ?_⟩
  rw [mul_div_assoc', div_lt_iff₀ hpi]; nlinarith

/-- X (SDR-034, divergence): the rsun Python and WASM bindings compute the slope of a DEM with
square cells of size `D` with resolution arguments `(1, 1)`. The result is `atan(D tan β)` where
`β` is the slope with the true cell size. -/
@[eemt_divergence] theorem slopeUnitCell_eq (zNW zN zNE zW zE zSW zS zSE : ℝ) {D : ℝ}
    (hD : 0 < D) :
    Legacy.Terrain.slopeUnitCell zNW zN zNE zW zE zSW zS zSE =
      Real.arctan (D * Real.tan (slopeFromGradient (hornDzDx zNW zW zSW zNE zE zSE D)
        (hornDzDy zNW zN zNE zSW zS zSE D))) := by
  rw [tan_slopeFromGradient]
  have hx : hornDzDx zNW zW zSW zNE zE zSE (1.0 : ℝ) = D * hornDzDx zNW zW zSW zNE zE zSE D := by
    simp only [hornDzDx_real]; norm_num; field_simp
  have hy : hornDzDy zNW zN zNE zSW zS zSE (1.0 : ℝ) = D * hornDzDy zNW zN zNE zSW zS zSE D := by
    simp only [hornDzDy_real]; norm_num; field_simp
  show slopeFromGradient (hornDzDx zNW zW zSW zNE zE zSE 1.0) (hornDzDy zNW zN zNE zSW zS zSE 1.0)
    = _
  rw [hx, hy, slopeFromGradient_real']
  congr 1
  set a := hornDzDx zNW zW zSW zNE zE zSE D
  set b := hornDzDy zNW zN zNE zSW zS zSE D
  have h2 : D * a * (D * a) + D * b * (D * b) = D ^ 2 * (a * a + b * b) := by ring
  rw [h2, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]

/-- X (SDR-034): for `D > 1` and a sloping cell the legacy slope is strictly steeper. -/
@[eemt_divergence] theorem slopeUnitCell_gt (zNW zN zNE zW zE zSW zS zSE : ℝ) {D : ℝ}
    (hD : 1 < D)
    (hs : 0 < slopeFromGradient (hornDzDx zNW zW zSW zNE zE zSE D)
      (hornDzDy zNW zN zNE zSW zS zSE D)) :
    slopeFromGradient (hornDzDx zNW zW zSW zNE zE zSE D) (hornDzDy zNW zN zNE zSW zS zSE D) <
      Legacy.Terrain.slopeUnitCell zNW zN zNE zW zE zSW zS zSE := by
  rw [slopeUnitCell_eq _ _ _ _ _ _ _ _ (by linarith : (0 : ℝ) < D)]
  set β := slopeFromGradient (hornDzDx zNW zW zSW zNE zE zSE D) (hornDzDy zNW zN zNE zSW zS zSE D)
  have hb := slopeFromGradient_bounds (hornDzDx zNW zW zSW zNE zE zSE D)
    (hornDzDy zNW zN zNE zSW zS zSE D)
  have ht : 0 < Real.tan β := Real.tan_pos_of_pos_of_lt_pi_div_two hs hb.2
  calc β = Real.arctan (Real.tan β) := (Real.arctan_tan (by linarith [Real.pi_pos]) hb.2).symm
    _ < Real.arctan (D * Real.tan β) := Real.arctan_strictMono (by nlinarith)

/-- X: GRASS r.slope.aspect, gdaldem (Horn, north-up geotransform with `nsres = -ns`) and rsun
compute the same real-valued slope of the window (zscale 1, projected CRS). -/
theorem slope_cross_impl (c1 c2 c3 c4 c6 c7 c8 c9 ew ns : ℝ) :
    Grass.slope (Grass.dx c1 c3 c4 c6 c7 c9 (8 * ew)) (Grass.dy c1 c2 c3 c7 c8 c9 (8 * ns)) =
        slopeFromGradient (hornDzDx c1 c4 c7 c3 c6 c9 ew) (hornDzDy c1 c2 c3 c7 c8 c9 ns) ∧
      Gdal.slope (Gdal.slopeDx c1 c3 c4 c6 c7 c9 ew) (Gdal.slopeDy c1 c2 c3 c7 c8 c9 (-ns)) =
        slopeFromGradient (hornDzDx c1 c4 c7 c3 c6 c9 ew) (hornDzDy c1 c2 c3 c7 c8 c9 ns) ∧
      slopeFromGradient (Legacy.Terrain.rsunDzDx c1 c4 c7 c3 c6 c9 ew)
          (Legacy.Terrain.rsunDzDy c1 c2 c3 c7 c8 c9 ns) =
        slopeFromGradient (hornDzDx c1 c4 c7 c3 c6 c9 ew) (hornDzDy c1 c2 c3 c7 c8 c9 ns) := by
  have hdy : Gdal.slopeDy c1 c2 c3 c7 c8 c9 (-ns) = 8 * hornDzDy c1 c2 c3 c7 c8 c9 ns := by
    simp only [Gdal.slopeDy, hornDzDy_real]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [grass_dx_eq_neg_hornDzDx, (hornDzDy_cross c1 c2 c3 c7 c8 c9 ns).1]
    show Real.arctan (Real.sqrt (_ * _ + _ * _)) = Real.arctan (Real.sqrt (_ * _ + _ * _))
    ring_nf
  · rw [gdal_slopeDx_eq, hdy]
    show Real.arctan (Real.sqrt (_ * _ + _ * _) / (8.0 : ℝ)) =
      Real.arctan (Real.sqrt (_ * _ + _ * _))
    congr 1
    have h64 : (-8 * hornDzDx c1 c4 c7 c3 c6 c9 ew) * (-8 * hornDzDx c1 c4 c7 c3 c6 c9 ew) +
        8 * hornDzDy c1 c2 c3 c7 c8 c9 ns * (8 * hornDzDy c1 c2 c3 c7 c8 c9 ns) =
        8 ^ 2 * (hornDzDx c1 c4 c7 c3 c6 c9 ew * hornDzDx c1 c4 c7 c3 c6 c9 ew +
          hornDzDy c1 c2 c3 c7 c8 c9 ns * hornDzDy c1 c2 c3 c7 c8 c9 ns) := by ring
    rw [h64, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [rsunDzDx_eq_hornDzDx, (hornDzDy_cross c1 c2 c3 c7 c8 c9 ns).2.1]

end EEMT.Terrain
