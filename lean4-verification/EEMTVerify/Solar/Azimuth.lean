-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Position
/-!
# Solar azimuth

Rows `solar.azimuth` (kernel `azimuthFromVector`, r.sun `solarAzimuth`, rsunlib.c:223-237) and
`solar.sun_azimuth_angle` (kernel `sunAzimuthAngle`), SDR-021 A and SDR-026 A: the canonical
solar azimuth is the compass azimuth `A_N` (`0 = North`, clockwise), computed as
`azimuthFromVector L_x L_north` with geographic latitude and declination (`solarAzimuth`), and the
East-origin angle handed to horizon lookups is `(π/2 - A_N) mod 2π`.

Legacy oracles (`EEMTKernel.Solar.Legacy`): rsun feeds astronomical signs into the GRASS formula,
so its azimuth is measured from South (`Legacy.Rsun.solarAzimuth`); GRASS `sunAzimuthAngle`
returns `2π` instead of `0` at `A_N = π/2` (`Legacy.Grass.sunAzimuthAngle`). Divergence theorems
for both are here.

Float/ℝ: at `L_x = L_y = 0` both implementations return 0 by a guard (`EPS = 1e-4`), while the
kernel over ℝ gives `arccos 0 = π/2`; such points are outside the domain and not in the vectors.
-/
namespace EEMT.Solar
open Real

/-! ## `solar.azimuth` -/

/-- For a non-zero horizontal vector the `arccos` argument lies in `[-1, 1]` (a clamp would be
the identity). -/
@[eemt_helper] theorem azimuth_acos_arg_mem {lx ly : ℝ} (h : 0 < lx ^ 2 + ly ^ 2) :
    -1 ≤ ly / √(lx ^ 2 + ly ^ 2) ∧ ly / √(lx ^ 2 + ly ^ 2) ≤ 1 := by
  have hr : 0 < √(lx ^ 2 + ly ^ 2) := sqrt_pos.mpr h
  have habs := abs_le.mp (abs_le_sqrt (x := ly) (y := lx ^ 2 + ly ^ 2) (by nlinarith [sq_nonneg lx]))
  constructor
  · rw [le_div_iff₀ hr]; linarith
  · rw [div_le_one hr]; linarith

/-- W: for a non-zero horizontal vector the kernel's `arccos` is applied inside `[-1, 1]`, so it
is undone exactly: `cos (azimuthAcos L_x L_y) = L_y / √(L_x² + L_y²)` (no clamping occurs; the
equation fails for an argument outside `[-1, 1]`, where `cos ∘ arccos` clamps). -/
theorem azimuthAcos_cos {lx ly : ℝ} (h : 0 < lx ^ 2 + ly ^ 2) :
    cos (azimuthAcos lx ly) = ly / √(lx ^ 2 + ly ^ 2) := by
  have hq := azimuth_acos_arg_mem h
  rw [azimuthAcos_real, ← sq, ← sq]
  exact cos_arccos hq.1 hq.2

/-- B: `0 ≤ A₀ < 2π` for a non-zero horizontal vector. -/
theorem azimuthFromVector_mem {lx ly : ℝ} (h : 0 < lx ^ 2 + ly ^ 2) :
    0 ≤ azimuthFromVector lx ly ∧ azimuthFromVector lx ly < 2 * π := by
  have hp := pi_pos
  have h1 := arccos_nonneg (ly / √(lx ^ 2 + ly ^ 2))
  have h2 := arccos_le_pi (ly / √(lx ^ 2 + ly ^ 2))
  rw [azimuthFromVector_real]
  split_ifs with hx
  · have hr : 0 < √(lx ^ 2 + ly ^ 2) := sqrt_pos.mpr h
    have hlt : |ly| < √(lx ^ 2 + ly ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; nlinarith
    have hq : ly / √(lx ^ 2 + ly ^ 2) < 1 := by
      rw [div_lt_one hr]; linarith [le_abs_self ly]
    have := arccos_pos.mpr hq
    constructor <;> linarith
  · constructor <;> linarith

/-- B: `A₀ ≤ π` when `L_x ≥ 0`. -/
theorem azimuthFromVector_le_pi {lx ly : ℝ} (hx : 0 ≤ lx) : azimuthFromVector lx ly ≤ π := by
  rw [azimuthFromVector_real]
  split_ifs with h
  · exfalso; linarith
  · exact arccos_le_pi _

/-- E: `A₀` is the angle of `(L_x, L_y)` measured from the `+L_y` axis toward the `+L_x` axis:
`cos A₀ = L_y/r`, `sin A₀ = L_x/r`. -/
theorem azimuthFromVector_cos_sin {lx ly : ℝ} (h : 0 < lx ^ 2 + ly ^ 2) :
    cos (azimuthFromVector lx ly) = ly / √(lx ^ 2 + ly ^ 2) ∧
      sin (azimuthFromVector lx ly) = lx / √(lx ^ 2 + ly ^ 2) := by
  have hr : 0 < √(lx ^ 2 + ly ^ 2) := sqrt_pos.mpr h
  have hq := azimuth_acos_arg_mem h
  have hc : cos (arccos (ly / √(lx ^ 2 + ly ^ 2))) = ly / √(lx ^ 2 + ly ^ 2) :=
    cos_arccos hq.1 hq.2
  have hs : sin (arccos (ly / √(lx ^ 2 + ly ^ 2))) = |lx| / √(lx ^ 2 + ly ^ 2) := by
    rw [sin_arccos]
    have e : 1 - (ly / √(lx ^ 2 + ly ^ 2)) ^ 2 = (|lx| / √(lx ^ 2 + ly ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, sq_abs, sq_sqrt h.le]
      field_simp
      ring
    rw [e, sqrt_sq (div_nonneg (abs_nonneg _) hr.le)]
  rw [azimuthFromVector_real]
  split_ifs with hx
  · rw [cos_two_pi_sub, sin_two_pi_sub, hc, hs, abs_of_neg hx, neg_div, neg_neg]
    exact ⟨rfl, rfl⟩
  · rw [hc, hs, abs_of_nonneg (not_lt.mp hx)]
    exact ⟨rfl, rfl⟩

/-- L: the four axis directions. -/
theorem azimuthFromVector_axes {a : ℝ} (ha : 0 < a) :
    azimuthFromVector 0 a = 0 ∧ azimuthFromVector 0 (-a) = π ∧
      azimuthFromVector a 0 = π / 2 ∧ azimuthFromVector (-a) 0 = 3 * π / 2 := by
  have hs : √(a ^ 2) = a := sqrt_sq ha.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [azimuthFromVector_real] <;> split_ifs with h
  · exfalso; linarith
  · rw [show (0 : ℝ) ^ 2 + a ^ 2 = a ^ 2 by ring, hs, div_self ha.ne', arccos_one]
  · exfalso; linarith
  · rw [show (0 : ℝ) ^ 2 + (-a) ^ 2 = a ^ 2 by ring, hs, neg_div, div_self ha.ne',
      arccos_neg_one]
  · exfalso; linarith
  · rw [zero_div, arccos_zero]
  · rw [zero_div, arccos_zero]; ring
  · exfalso; linarith

/-- X (SDR-021 A, the two sign conventions): r.sun's own azimuth computation
(`azimuthFromVector` of `(L_x, L_y)`, rsunlib.c:223-237) fed GRASS-internal signs
(`AstroAngles.toGrass`: latitude and declination negated, main.c:1935-1936 and 2126) equals the
canonical compass azimuth `solarAzimuth` of the astronomical angles. With astronomical signs the
same computation is `Legacy.Rsun.solarAzimuth` (see `rsun_solarAzimuth_divergence`). -/
theorem grassSigns_solarAzimuth (a : AstroAngles ℝ) (T : ℝ) :
    azimuthFromVector (sunDirX a.toGrass.decl T) (sunDirY a.toGrass.lat a.toGrass.decl T) =
      solarAzimuth a.lat a.decl T := by
  rw [AstroAngles.toGrass_real', solarAzimuth_real', (sunDir_neg_neg a.lat a.decl T).1,
    (sunDir_neg_neg a.lat a.decl T).2, sunDirNorth_real, sunDirY_real]
  congr 1
  ring

/-- L: mirror symmetry about the meridian. -/
theorem azimuthFromVector_mirror {lx ly : ℝ} (hx : lx ≠ 0) :
    azimuthFromVector (-lx) ly = 2 * π - azimuthFromVector lx ly := by
  rw [azimuthFromVector_real, azimuthFromVector_real, neg_sq]
  rcases lt_or_gt_of_ne hx with h | h <;> split_ifs <;> first | (exfalso; linarith) | ring

/-- X (`solar.azimuth_compass_bridge`): reversing `L_y` turns the angle from `+L_y` into the
angle from `-L_y`: `A(L_x, -L_y) = π - A(L_x, L_y)` for `L_x ≥ 0`, `3π - A(L_x, L_y)` for
`L_x < 0`. -/
theorem azimuthFromVector_neg_ly (lx ly : ℝ) :
    azimuthFromVector lx (-ly) =
      if lx < 0 then 3 * π - azimuthFromVector lx ly else π - azimuthFromVector lx ly := by
  rw [azimuthFromVector_real, azimuthFromVector_real, neg_sq, neg_div, arccos_neg]
  split_ifs <;> ring

/-- X (SDR-021 divergence): the canonical compass azimuth and the rsun South-origin azimuth are
related by `A_N = π - A_S` (`L_x ≥ 0`) or `3π - A_S` (`L_x < 0`) for every input. -/
@[eemt_divergence] theorem rsun_solarAzimuth_divergence (φ δ T : ℝ) :
    solarAzimuth φ δ T = if sunDirX δ T < 0 then 3 * π - Legacy.Rsun.solarAzimuth φ δ T
      else π - Legacy.Rsun.solarAzimuth φ δ T := by
  rw [solarAzimuth_real', Legacy.Rsun.solarAzimuth_real']
  exact azimuthFromVector_neg_ly _ _

/-- X: at solar noon with the sun south of the zenith (`sin(φ - δ) > 0`) the compass azimuth is
`π` (South) and the rsun azimuth is `0`. -/
theorem solarAzimuth_noon {φ δ : ℝ} (h : 0 < sin (φ - δ)) :
    solarAzimuth φ δ 0 = π ∧ Legacy.Rsun.solarAzimuth φ δ 0 = 0 := by
  have hx : sunDirX δ 0 = 0 := (sunDirX_noon_morning δ).1
  have hy : sunDirY φ δ 0 = sin (φ - δ) := by rw [sunDirY_real, cos_zero, sin_sub]; ring
  have hn : sunDirNorth φ δ 0 = -sin (φ - δ) := by
    show -(sunDirY φ δ 0) = _
    rw [hy]
  have ax := azimuthFromVector_axes h
  constructor
  · rw [solarAzimuth_real', hx, hn]; exact ax.2.1
  · rw [Legacy.Rsun.solarAzimuth_real', hx, hy]; exact ax.1

/-- X (SDR-021 witness): the rsun azimuth differs from the compass azimuth (φ = 0.5 rad,
δ = 0, noon: `π` vs `0`). -/
@[eemt_divergence] theorem rsun_solarAzimuth_ne :
    solarAzimuth (0.5 : ℝ) 0 0 ≠ Legacy.Rsun.solarAzimuth (0.5 : ℝ) 0 0 := by
  have h : 0 < sin ((0.5 : ℝ) - 0) := by
    rw [sub_zero]; exact sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  rw [(solarAzimuth_noon h).1, (solarAzimuth_noon h).2]
  exact pi_ne_zero

/-! ## `solar.sun_azimuth_angle` -/

/-- B (restated for the SDR-021 A form): for `A ∈ [0, 2π)` the East-origin angle lies in
`[0, 2π)`. -/
theorem sunAzimuthAngle_mem {A : ℝ} (h0 : 0 ≤ A) (h1 : A < 2 * π) :
    0 ≤ sunAzimuthAngle A ∧ sunAzimuthAngle A < 2 * π := by
  have := pi_pos
  rw [sunAzimuthAngle_real]
  split_ifs <;> constructor <;> linarith

/-- E: `(cos s, sin s) = (sin A, cos A)`: the (east, north) components of the horizontal sun
direction when `A` is the compass azimuth. -/
theorem sunAzimuthAngle_cos_sin (A : ℝ) :
    cos (sunAzimuthAngle A) = sin A ∧ sin (sunAzimuthAngle A) = cos A := by
  rw [sunAzimuthAngle_real]
  split_ifs
  · exact ⟨cos_pi_div_two_sub A, sin_pi_div_two_sub A⟩
  · rw [show 5 / 2 * π - A = (π / 2 - A) + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]
    exact ⟨cos_pi_div_two_sub A, sin_pi_div_two_sub A⟩

/-- L: North, South, West, East (East gives `0` in the SDR-021 A form). -/
theorem sunAzimuthAngle_values :
    sunAzimuthAngle (0 : ℝ) = π / 2 ∧ sunAzimuthAngle π = 3 * π / 2 ∧
      sunAzimuthAngle (3 * π / 2) = π ∧ sunAzimuthAngle (π / 2) = 0 := by
  have := pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sunAzimuthAngle_real] <;> split_ifs <;>
    first | (exfalso; linarith) | ring

/-- The GRASS form (rsunlib.c:239-242) takes values in `(0, 2π]` on `[0, 2π)`. -/
theorem grass_sunAzimuthAngle_mem {A : ℝ} (h0 : 0 ≤ A) (h1 : A < 2 * π) :
    0 < Legacy.Grass.sunAzimuthAngle A ∧ Legacy.Grass.sunAzimuthAngle A ≤ 2 * π := by
  have := pi_pos
  rw [Legacy.Grass.sunAzimuthAngle_real]
  split_ifs <;> constructor <;> linarith

/-- The GRASS form returns `2π` for the sun due East. -/
theorem grass_sunAzimuthAngle_east : Legacy.Grass.sunAzimuthAngle (π / 2) = 2 * π := by
  rw [Legacy.Grass.sunAzimuthAngle_real]
  split_ifs with h
  · exfalso; linarith
  · ring

/-- X (SDR-021 A / SDR-026 A divergence): the GRASS form equals the canonical form except at
`A = π/2`, where it is larger by `2π`. -/
@[eemt_divergence] theorem grass_sunAzimuthAngle_divergence (A : ℝ) :
    Legacy.Grass.sunAzimuthAngle A =
      if A = π / 2 then sunAzimuthAngle A + 2 * π else sunAzimuthAngle A := by
  rw [Legacy.Grass.sunAzimuthAngle_real, sunAzimuthAngle_real]
  split_ifs <;> first
    | (exfalso; linarith)
    | ring1
    | (exfalso; exact ‹¬A = π / 2› (le_antisymm ‹A ≤ π / 2› (not_lt.mp ‹¬A < π / 2›)))

/-- X (witness, restated at noon): the angle rsun passes to its horizon lookup is not this
quantity; at noon with `sin(φ - δ) > 0` GRASS uses `3π/2` (South) and rsun `0`. -/
theorem sunAzimuthAngle_rsun_noon {φ δ : ℝ} (h : 0 < sin (φ - δ)) :
    sunAzimuthAngle (solarAzimuth φ δ 0) = 3 * π / 2 ∧ Legacy.Rsun.solarAzimuth φ δ 0 = 0 := by
  rw [(solarAzimuth_noon h).1]
  exact ⟨sunAzimuthAngle_values.2.1, (solarAzimuth_noon h).2⟩

end EEMT.Solar
