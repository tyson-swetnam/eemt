-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTVerify.Units.SI
/-!
# `terrain.horn_dzdx`, `terrain.horn_dzdy`, `terrain.central_difference_gradient`

Kernels `EEMT.Terrain.hornDzDx`, `hornDzDy`, `centralDiff` (EEMTKernel.TerrainHorizon), canonical
forms of SDR-034 A and SDR-035 A (Horn 1981 p. 18, primary-read).

What is proved is a property of the formulas over ℝ (exactness on quadratics, bounds, symmetries,
agreement with the GRASS, gdaldem and rsun forms). It does not show that a DEM is right or that
a Float evaluation stays within any bound of the real value.

Window convention: `(zNW zW zSW zNE zE zSE)` for `p`, `(zNW zN zNE zSW zS zSE)` for `q`; the
quadratic test surface is sampled at `x ∈ {-Δx, 0, Δx}` (east) and `y ∈ {-Δy, 0, Δy}` (north).
-/
namespace EEMT.Terrain
open Real

/-- The quadratic test surface `a + b x + c y + d x² + e x y + f y²` (x east, y north). -/
noncomputable def quadSurface (a b c d e f x y : ℝ) : ℝ :=
  a + b * x + c * y + d * x ^ 2 + e * x * y + f * y ^ 2

/-! ## Bridges -/

@[eemt_bridge] theorem hornDzDx_real' (zNW zW zSW zNE zE zSE dx : ℝ) :
    hornDzDx zNW zW zSW zNE zE zSE dx =
      ((zNE + 2.0 * zE + zSE) - (zNW + 2.0 * zW + zSW)) / (8.0 * dx) := rfl

@[eemt_bridge] theorem hornDzDx_real (zNW zW zSW zNE zE zSE dx : ℝ) :
    hornDzDx zNW zW zSW zNE zE zSE dx =
      ((zNE + 2 * zE + zSE) - (zNW + 2 * zW + zSW)) / (8 * dx) := by
  rw [hornDzDx_real']; norm_num

@[eemt_bridge] theorem hornDzDy_real' (zNW zN zNE zSW zS zSE dy : ℝ) :
    hornDzDy zNW zN zNE zSW zS zSE dy =
      ((zNW + 2.0 * zN + zNE) - (zSW + 2.0 * zS + zSE)) / (8.0 * dy) := rfl

@[eemt_bridge] theorem hornDzDy_real (zNW zN zNE zSW zS zSE dy : ℝ) :
    hornDzDy zNW zN zNE zSW zS zSE dy =
      ((zNW + 2 * zN + zNE) - (zSW + 2 * zS + zSE)) / (8 * dy) := by
  rw [hornDzDy_real']; norm_num

@[eemt_bridge] theorem centralDiff_real' (zHi zLo d : ℝ) :
    centralDiff zHi zLo d = (zHi - zLo) / (2.0 * d) := rfl

@[eemt_bridge] theorem centralDiff_real (zHi zLo d : ℝ) :
    centralDiff zHi zLo d = (zHi - zLo) / (2 * d) := by
  rw [centralDiff_real']; norm_num

/-! ## `terrain.horn_dzdx` -/

/-- W: for `Δx > 0` the division is a true division (the kernel times `8 Δx` is the weighted
difference). -/
theorem hornDzDx_mul_denom (zNW zW zSW zNE zE zSE : ℝ) {dx : ℝ} (hdx : 0 < dx) :
    hornDzDx zNW zW zSW zNE zE zSE dx * (8 * dx) =
      (zNE + 2 * zE + zSE) - (zNW + 2 * zW + zSW) := by
  rw [hornDzDx_real]; field_simp

/-- L: exact on quadratics: sampled on the stencil, `hornDzDx` returns the linear coefficient `b`
(in particular it is exact on planes). -/
theorem hornDzDx_quadratic (a b c d e f : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (dy : ℝ) :
    hornDzDx (quadSurface a b c d e f (-dx) dy) (quadSurface a b c d e f (-dx) 0)
      (quadSurface a b c d e f (-dx) (-dy)) (quadSurface a b c d e f dx dy)
      (quadSurface a b c d e f dx 0) (quadSurface a b c d e f dx (-dy)) dx = b := by
  rw [hornDzDx_real]; simp only [quadSurface]; field_simp; ring

/-- L: counterexample to higher-order exactness: on `z = x³` the kernel returns `Δx²`, although
the derivative at the centre is 0. -/
theorem hornDzDx_cubic {dx : ℝ} (hdx : dx ≠ 0) :
    hornDzDx ((-dx) ^ 3) ((-dx) ^ 3) ((-dx) ^ 3) (dx ^ 3) (dx ^ 3) (dx ^ 3) dx = dx ^ 2 := by
  rw [hornDzDx_real]; field_simp; ring

/-- E: Horn's estimate is the weighted average `¼ c_N + ½ c_0 + ¼ c_S` of the three row central
differences (Horn 1981 p. 18). -/
theorem hornDzDx_eq_weighted_central (zNW zW zSW zNE zE zSE dx : ℝ) :
    hornDzDx zNW zW zSW zNE zE zSE dx =
      1 / 4 * centralDiff zNE zNW dx + 1 / 2 * centralDiff zE zW dx +
        1 / 4 * centralDiff zSE zSW dx := by
  rw [hornDzDx_real, centralDiff_real, centralDiff_real, centralDiff_real]; ring

/-- B: if the six cells lie in `[m, M]` then `|p| ≤ (M - m) / (2 Δx)`. -/
theorem hornDzDx_abs_le {zNW zW zSW zNE zE zSE m M dx : ℝ} (hdx : 0 < dx)
    (h1 : m ≤ zNW ∧ zNW ≤ M) (h2 : m ≤ zW ∧ zW ≤ M) (h3 : m ≤ zSW ∧ zSW ≤ M)
    (h4 : m ≤ zNE ∧ zNE ≤ M) (h5 : m ≤ zE ∧ zE ≤ M) (h6 : m ≤ zSE ∧ zSE ≤ M) :
    |hornDzDx zNW zW zSW zNE zE zSE dx| ≤ (M - m) / (2 * dx) := by
  rw [hornDzDx_real, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * dx),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hN : |zNE + 2 * zE + zSE - (zNW + 2 * zW + zSW)| ≤ 4 * (M - m) := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1,
      h5.2, h6.1, h6.2]
  nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ 2 * dx)]

/-- L: linear in the window. -/
theorem hornDzDx_linear (a b zNW zW zSW zNE zE zSE yNW yW ySW yNE yE ySE dx : ℝ) :
    hornDzDx (a * zNW + b * yNW) (a * zW + b * yW) (a * zSW + b * ySW) (a * zNE + b * yNE)
        (a * zE + b * yE) (a * zSE + b * ySE) dx =
      a * hornDzDx zNW zW zSW zNE zE zSE dx + b * hornDzDx yNW yW ySW yNE yE ySE dx := by
  simp only [hornDzDx_real]; ring

/-- L: invariant under adding a constant to every cell. -/
theorem hornDzDx_add_const (k zNW zW zSW zNE zE zSE dx : ℝ) :
    hornDzDx (zNW + k) (zW + k) (zSW + k) (zNE + k) (zE + k) (zSE + k) dx =
      hornDzDx zNW zW zSW zNE zE zSE dx := by
  simp only [hornDzDx_real]; ring

/-- L: scaling the cell size by `k` divides the gradient by `k`. -/
theorem hornDzDx_scale_dx (zNW zW zSW zNE zE zSE dx k : ℝ) :
    hornDzDx zNW zW zSW zNE zE zSE (k * dx) = hornDzDx zNW zW zSW zNE zE zSE dx / k := by
  simp only [hornDzDx_real]; ring

/-- L: the east-west mirror of the window changes the sign. -/
theorem hornDzDx_mirror_ew (zNW zW zSW zNE zE zSE dx : ℝ) :
    hornDzDx zNE zE zSE zNW zW zSW dx = -hornDzDx zNW zW zSW zNE zE zSE dx := by
  simp only [hornDzDx_real]; ring

/-- The Horn gradient as a quantity: elevations and cell size are lengths, the result is
dimensionless. -/
noncomputable def hornDzDxQ (zNW zW zSW zNE zE zSE dx : Units.Qty Units.Dim.length) :
    Units.Qty Units.Dim.one :=
  Units.Qty.cast (((zNE + (2 : ℝ) • zE + zSE) - (zNW + (2 : ℝ) • zW + zSW)) / ((8 : ℝ) • dx))

/-- U: elevations read in unit `u` and the cell size in unit `v` give the dimensionless gradient
`hornDzDx · (u/v)`: the zscale factor multiplies `p`, and it is 1 when both are in the same unit. -/
@[eemt_unit_bridge] theorem hornDzDx_units (u v : Units.Unit Units.Dim.length)
    (zNW zW zSW zNE zE zSE dx : ℝ) :
    (hornDzDxQ (.of zNW u) (.of zW u) (.of zSW u) (.of zNE u) (.of zE u) (.of zSE u)
        (.of dx v)).si = hornDzDx zNW zW zSW zNE zE zSE dx * (u.factor / v.factor) ∧
      (hornDzDxQ (.of zNW u) (.of zW u) (.of zSW u) (.of zNE u) (.of zE u) (.of zSE u)
        (.of dx u)).si = hornDzDx zNW zW zSW zNE zE zSE dx := by
  have hu := u.pos.ne'
  refine ⟨?_, ?_⟩ <;>
  · simp only [hornDzDxQ, Units.Qty.cast, Units.Qty.div_si, Units.Qty.sub_si, Units.Qty.add_si,
      Units.Qty.smul_si, Units.Qty.of_si, hornDzDx_real]
    field_simp

/-- X: GRASS r.slope.aspect `dx` (main.c:811, `H = 8 ew_res`) is `-p`. -/
theorem grass_dx_eq_neg_hornDzDx (c1 c3 c4 c6 c7 c9 ew : ℝ) :
    Grass.dx c1 c3 c4 c6 c7 c9 (8 * ew) = -hornDzDx c1 c4 c7 c3 c6 c9 ew := by
  rw [hornDzDx_real]; simp only [Grass.dx]; norm_num; ring

/-- X: rsun terrain.rs `dz_dx` (same terms, other order) is `p`. -/
theorem rsunDzDx_eq_hornDzDx (zNW zW zSW zNE zE zSE ew : ℝ) :
    Legacy.Terrain.rsunDzDx zNW zW zSW zNE zE zSE ew = hornDzDx zNW zW zSW zNE zE zSE ew := by
  rw [hornDzDx_real]; simp only [Legacy.Terrain.rsunDzDx]; norm_num; ring

/-- X: gdaldem's slope `dx` (west minus east over `ewres`, before the `1/8`) is `-8 p`. -/
theorem gdal_slopeDx_eq (c1 c3 c4 c6 c7 c9 ew : ℝ) :
    Gdal.slopeDx c1 c3 c4 c6 c7 c9 ew = -8 * hornDzDx c1 c4 c7 c3 c6 c9 ew := by
  rw [hornDzDx_real]; simp only [Gdal.slopeDx]; norm_num; ring

/-! ## `terrain.horn_dzdy` -/

/-- W: for `Δy > 0` the division is a true division. -/
theorem hornDzDy_mul_denom (zNW zN zNE zSW zS zSE : ℝ) {dy : ℝ} (hdy : 0 < dy) :
    hornDzDy zNW zN zNE zSW zS zSE dy * (8 * dy) =
      (zNW + 2 * zN + zNE) - (zSW + 2 * zS + zSE) := by
  rw [hornDzDy_real]; field_simp

/-- L: exact on quadratics: `hornDzDy` returns the coefficient `c` of `y`. -/
theorem hornDzDy_quadratic (a b c d e f dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0) :
    hornDzDy (quadSurface a b c d e f (-dx) dy) (quadSurface a b c d e f 0 dy)
      (quadSurface a b c d e f dx dy) (quadSurface a b c d e f (-dx) (-dy))
      (quadSurface a b c d e f 0 (-dy)) (quadSurface a b c d e f dx (-dy)) dy = c := by
  rw [hornDzDy_real]; simp only [quadSurface]; field_simp; ring

/-- E: `¼ c_W + ½ c_0 + ¼ c_E` of the three column central differences. -/
theorem hornDzDy_eq_weighted_central (zNW zN zNE zSW zS zSE dy : ℝ) :
    hornDzDy zNW zN zNE zSW zS zSE dy =
      1 / 4 * centralDiff zNW zSW dy + 1 / 2 * centralDiff zN zS dy +
        1 / 4 * centralDiff zNE zSE dy := by
  rw [hornDzDy_real, centralDiff_real, centralDiff_real, centralDiff_real]; ring

/-- B: if the six cells lie in `[m, M]` then `|q| ≤ (M - m) / (2 Δy)`. -/
theorem hornDzDy_abs_le {zNW zN zNE zSW zS zSE m M dy : ℝ} (hdy : 0 < dy)
    (h1 : m ≤ zNW ∧ zNW ≤ M) (h2 : m ≤ zN ∧ zN ≤ M) (h3 : m ≤ zNE ∧ zNE ≤ M)
    (h4 : m ≤ zSW ∧ zSW ≤ M) (h5 : m ≤ zS ∧ zS ≤ M) (h6 : m ≤ zSE ∧ zSE ≤ M) :
    |hornDzDy zNW zN zNE zSW zS zSE dy| ≤ (M - m) / (2 * dy) := by
  rw [hornDzDy_real, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * dy),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hN : |zNW + 2 * zN + zNE - (zSW + 2 * zS + zSE)| ≤ 4 * (M - m) := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1,
      h5.2, h6.1, h6.2]
  nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ 2 * dy)]

/-- L: linear in the window. -/
theorem hornDzDy_linear (a b zNW zN zNE zSW zS zSE yNW yN yNE ySW yS ySE dy : ℝ) :
    hornDzDy (a * zNW + b * yNW) (a * zN + b * yN) (a * zNE + b * yNE) (a * zSW + b * ySW)
        (a * zS + b * yS) (a * zSE + b * ySE) dy =
      a * hornDzDy zNW zN zNE zSW zS zSE dy + b * hornDzDy yNW yN yNE ySW yS ySE dy := by
  simp only [hornDzDy_real]; ring

/-- L: invariant under adding a constant to every cell. -/
theorem hornDzDy_add_const (k zNW zN zNE zSW zS zSE dy : ℝ) :
    hornDzDy (zNW + k) (zN + k) (zNE + k) (zSW + k) (zS + k) (zSE + k) dy =
      hornDzDy zNW zN zNE zSW zS zSE dy := by
  simp only [hornDzDy_real]; ring

/-- L: the north-south mirror of the window changes the sign. -/
theorem hornDzDy_mirror_ns (zNW zN zNE zSW zS zSE dy : ℝ) :
    hornDzDy zSW zS zSE zNW zN zNE dy = -hornDzDy zNW zN zNE zSW zS zSE dy := by
  simp only [hornDzDy_real]; ring

/-- L: stencil relation. The transposed window (reflection about the NW-SE diagonal: north row ↔
west column) gives `hornDzDy (zᵀ, d) = -hornDzDx (z, d)`; the antitransposed window gives
`+hornDzDx`. -/
theorem hornDzDy_transpose (zNW zNE zW zE zSW zSE d : ℝ) :
    hornDzDy zNW zW zSW zNE zE zSE d = -hornDzDx zNW zW zSW zNE zE zSE d ∧
      hornDzDy zSE zE zNE zSW zW zNW d = hornDzDx zNW zW zSW zNE zE zSE d := by
  constructor <;> simp only [hornDzDy_real, hornDzDx_real] <;> ring

/-- The Horn `q` as a quantity (dimensionless). -/
noncomputable def hornDzDyQ (zNW zN zNE zSW zS zSE dy : Units.Qty Units.Dim.length) :
    Units.Qty Units.Dim.one :=
  Units.Qty.cast (((zNW + (2 : ℝ) • zN + zNE) - (zSW + (2 : ℝ) • zS + zSE)) / ((8 : ℝ) • dy))

/-- U: elevations in unit `u`, cell size in unit `v`: `q · (u/v)`; dimensionless when `u = v`. -/
@[eemt_unit_bridge] theorem hornDzDy_units (u v : Units.Unit Units.Dim.length)
    (zNW zN zNE zSW zS zSE dy : ℝ) :
    (hornDzDyQ (.of zNW u) (.of zN u) (.of zNE u) (.of zSW u) (.of zS u) (.of zSE u)
        (.of dy v)).si = hornDzDy zNW zN zNE zSW zS zSE dy * (u.factor / v.factor) ∧
      (hornDzDyQ (.of zNW u) (.of zN u) (.of zNE u) (.of zSW u) (.of zS u) (.of zSE u)
        (.of dy u)).si = hornDzDy zNW zN zNE zSW zS zSE dy := by
  have hu := u.pos.ne'
  refine ⟨?_, ?_⟩ <;>
  · simp only [hornDzDyQ, Units.Qty.cast, Units.Qty.div_si, Units.Qty.sub_si, Units.Qty.add_si,
      Units.Qty.smul_si, Units.Qty.of_si, hornDzDy_real]
    field_simp

/-- X: GRASS `dy` (main.c:812, `V = 8 ns_res`) is `-q`; rsun `dz_dy` is `q`; the docs form
(topographic-analysis.md:395-396) is `-q`. -/
theorem hornDzDy_cross (c1 c2 c3 c7 c8 c9 ns : ℝ) :
    Grass.dy c1 c2 c3 c7 c8 c9 (8 * ns) = -hornDzDy c1 c2 c3 c7 c8 c9 ns ∧
      Legacy.Terrain.rsunDzDy c1 c2 c3 c7 c8 c9 ns = hornDzDy c1 c2 c3 c7 c8 c9 ns ∧
      Legacy.Terrain.docsDzDy c1 c2 c3 c7 c8 c9 ns = -hornDzDy c1 c2 c3 c7 c8 c9 ns := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [hornDzDy_real]
    simp only [Grass.dy, Legacy.Terrain.rsunDzDy, Legacy.Terrain.docsDzDy]
    norm_num
    try ring

/-! ## `terrain.central_difference_gradient` -/

/-- W: for `d > 0` the division is a true division. -/
theorem centralDiff_mul_denom (zHi zLo : ℝ) {d : ℝ} (hd : 0 < d) :
    centralDiff zHi zLo d * (2 * d) = zHi - zLo := by
  rw [centralDiff_real]; field_simp

/-- L: exact on quadratics: `p_c = b` and `q_c = c`. -/
theorem centralDiff_quadratic (a b c d e f : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    centralDiff (quadSurface a b c d e f dx 0) (quadSurface a b c d e f (-dx) 0) dx = b ∧
      centralDiff (quadSurface a b c d e f 0 dy) (quadSurface a b c d e f 0 (-dy)) dy = c := by
  constructor <;> rw [centralDiff_real] <;> simp only [quadSurface] <;> field_simp <;> ring

/-- E: `hornDzDx - p_c = ¼ (c_N - 2 c_0 + c_S)`: the estimators agree exactly when the cross-row
second difference of the row central differences vanishes. -/
theorem hornDzDx_sub_centralDiff (zNW zW zSW zNE zE zSE dx : ℝ) :
    hornDzDx zNW zW zSW zNE zE zSE dx - centralDiff zE zW dx =
      1 / 4 * (centralDiff zNE zNW dx - 2 * centralDiff zE zW dx + centralDiff zSE zSW dx) := by
  rw [hornDzDx_real, centralDiff_real, centralDiff_real, centralDiff_real]; ring

/-- X (SDR-035, divergence of the SAGA/notebook central difference from Horn): on the window
N→S (105, 103, 100), (104, 101, 99), (100, 98, 97) at 10 m, Horn gives `p = -0.225` and the
central difference `-0.25`. -/
@[eemt_divergence] theorem horn_ne_central_witness :
    hornDzDx 105 104 100 100 99 97 (10 : ℝ) = -0.225 ∧ centralDiff 99 104 (10 : ℝ) = -0.25 ∧
      hornDzDx 105 104 100 100 99 97 (10 : ℝ) ≠ centralDiff 99 104 10 := by
  simp only [hornDzDx_real, centralDiff_real]; norm_num

end EEMT.Terrain
