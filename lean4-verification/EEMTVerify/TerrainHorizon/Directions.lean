-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.TerrainHorizon.Horizon
/-!
# Horizon directions, lookup azimuth, interpolation and step length

Rows `horizon.direction_vector`, `horizon.lookup_azimuth_frame`, `horizon.interpolate`,
`horizon.step_distance` (all tier 1). Kernels `EEMT.Horizon.dirAngle`, `compassDirEast/North`,
`rasterStepCol/Row`, `lookupAzimuth`, `lerp`, `lerpGrass`, `stepLength`, `rayDistance`
(EEMTKernel.TerrainHorizon); r.horizon's direction `EEMT.Horizon.Grass.dirEast/North`
(EEMTKernel.TerrainHorizonExt); the WGSL direction and the unconverted rsun lookup are
`EEMT.Legacy.Horizon.*`.

The horizon index `⌊u⌋ mod N` needs a floor, which `Elem` does not have: the interpolation model
over ℝ (`horizonU`, `horizonI0`, `horizonI1`, `horizonT`, `horizonInterp`) is defined here, and the
reference vectors cover the scalar kernel `lerp` only.
-/
namespace EEMT.Horizon
open Real EEMT.Terrain

/-! ## `horizon.direction_vector` -/

@[eemt_bridge] theorem dirAngle_real' (d N : ℝ) : dirAngle d N = 2.0 * π * d / N := rfl

@[eemt_bridge] theorem dirAngle_real (d N : ℝ) : dirAngle d N = 2 * π * d / N := by
  rw [dirAngle_real']; norm_num

@[eemt_bridge] theorem compassDirEast_real (c : ℝ) : compassDirEast c = Real.sin c := rfl

@[eemt_bridge] theorem compassDirNorth_real (c : ℝ) : compassDirNorth c = Real.cos c := rfl

@[eemt_bridge] theorem rasterStepCol_real (c s dx : ℝ) :
    rasterStepCol c s dx = s * Real.sin c / dx := rfl

@[eemt_bridge] theorem rasterStepRow_real (c s dy : ℝ) :
    rasterStepRow c s dy = -(s * Real.cos c) / dy := rfl

/-- W: `N > 0` makes the angular step `2π/N` a true, positive division. -/
theorem dirAngle_step_pos {N : ℝ} (hN : 0 < N) (d : ℝ) :
    dirAngle (d + 1) N - dirAngle d N = 2 * π / N ∧ 0 < 2 * π / N := by
  rw [dirAngle_real, dirAngle_real]
  exact ⟨by field_simp; ring, by positivity⟩

/-- B: `|u_d| = 1`. -/
theorem compassDir_unit (c : ℝ) : compassDirEast c ^ 2 + compassDirNorth c ^ 2 = 1 := by
  rw [compassDirEast_real, compassDirNorth_real]; exact Real.sin_sq_add_cos_sq c

/-- E: the raster step `(Δcol, Δrow)` has ground length `s`. -/
theorem rasterStep_length (c : ℝ) {s dx dy : ℝ} (hs : 0 ≤ s) (hx : dx ≠ 0) (hy : dy ≠ 0) :
    Real.sqrt ((rasterStepCol c s dx * dx) ^ 2 + (rasterStepRow c s dy * dy) ^ 2) = s := by
  rw [rasterStepCol_real, rasterStepRow_real, div_mul_cancel₀ _ hx, div_mul_cancel₀ _ hy]
  have e : (s * Real.sin c) ^ 2 + (-(s * Real.cos c)) ^ 2 = s ^ 2 := by
    have := Real.sin_sq_add_cos_sq c
    linear_combination s ^ 2 * this
  rw [e, Real.sqrt_sq hs]

/-- X (SDR-021, the WGSL frame): the WGSL direction for angle `a` is the compass direction at
`a + π/2` (WGSL indexes 0 = east, clockwise). -/
@[eemt_divergence] theorem wgslDir_eq_compassDir (a : ℝ) :
    Legacy.Horizon.wgslDirEast a = compassDirEast (a + π / 2) ∧
      Legacy.Horizon.wgslDirNorth a = compassDirNorth (a + π / 2) := by
  show Real.cos a = Real.sin (a + π / 2) ∧ -Real.sin a = Real.cos (a + π / 2)
  exact ⟨(Real.sin_add_pi_div_two a).symm, (Real.cos_add_pi_div_two a).symm⟩

/-- Compass directions are periodic in the index with period `N`. -/
theorem compassDir_index_periodic (j : ℝ) {N : ℝ} (hN : N ≠ 0) :
    compassDirEast (dirAngle (j + N) N) = compassDirEast (dirAngle j N) ∧
      compassDirNorth (dirAngle (j + N) N) = compassDirNorth (dirAngle j N) := by
  have e : dirAngle (j + N) N = dirAngle j N + 2 * π := by
    rw [dirAngle_real, dirAngle_real]; field_simp
  rw [e, compassDirEast_real, compassDirNorth_real, compassDirEast_real, compassDirNorth_real,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
  exact ⟨rfl, rfl⟩

/-- X (SDR-021): with `N = 4m`, WGSL index `d` is compass index `d + m` (mod `N`, by
`compassDir_index_periodic`). -/
@[eemt_divergence] theorem wgsl_index (d : ℝ) {m : ℝ} (hm : 0 < m) :
    Legacy.Horizon.wgslDirEast (dirAngle d (4 * m)) = compassDirEast (dirAngle (d + m) (4 * m)) ∧
      Legacy.Horizon.wgslDirNorth (dirAngle d (4 * m)) =
        compassDirNorth (dirAngle (d + m) (4 * m)) := by
  have e : dirAngle (d + m) (4 * m) = dirAngle d (4 * m) + π / 2 := by
    rw [dirAngle_real, dirAngle_real]; field_simp; ring
  rw [e]; exact wgslDir_eq_compassDir _

/-- Two reals with equal sine and cosine are equal as angles. -/
@[eemt_helper] theorem angle_eq_of_sin_cos {x y : ℝ} (hs : Real.sin x = Real.sin y)
    (hc : Real.cos x = Real.cos y) : (x : Real.Angle) = y := by
  have hs' : Real.Angle.sin (x : Real.Angle) = Real.Angle.sin (y : Real.Angle) := by
    simpa using hs
  have hc' : Real.Angle.cos (x : Real.Angle) = Real.Angle.cos (y : Real.Angle) := by
    simpa using hc
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hc' with h | h
  · exact h
  · rcases Real.Angle.sin_eq_iff_eq_or_add_eq_pi.mp hs' with h' | h'
    · exact h'
    · rw [h, neg_add_cancel] at h'
      exact absurd h'.symm Real.Angle.pi_ne_zero

/-- X (SDR-021): an index bijection between the WGSL and compass grids needs `4 ∣ N`: if the
compass direction of some index `j` equals the WGSL direction of index `d`, then `4 ∣ N`. -/
@[eemt_divergence] theorem wgsl_index_needs_four_dvd {N d j : ℕ} (hN : 0 < N)
    (hE : compassDirEast (dirAngle (j : ℝ) N) = Legacy.Horizon.wgslDirEast (dirAngle (d : ℝ) N))
    (hNo : compassDirNorth (dirAngle (j : ℝ) N) =
      Legacy.Horizon.wgslDirNorth (dirAngle (d : ℝ) N)) :
    4 ∣ N := by
  obtain ⟨hE', hN'⟩ := wgslDir_eq_compassDir (dirAngle (d : ℝ) N)
  rw [hE', compassDirEast_real, compassDirEast_real] at hE
  rw [hN', compassDirNorth_real, compassDirNorth_real] at hNo
  have ha := angle_eq_of_sin_cos hE hNo
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp ha
  rw [dirAngle_real, dirAngle_real] at hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  -- 2π j/N - (2π d/N + π/2) = 2π k  ⟹  4 j - 4 d - N = 4 k N
  have hz : (4 * (j : ℝ) - 4 * d - N) = 4 * k * N := by
    have := hk
    field_simp at this
    nlinarith [this]
  have hzi : (4 * (j : ℤ) - 4 * d - N) = 4 * k * N := by exact_mod_cast hz
  have : (N : ℤ) = 4 * (j - d - k * N) := by linarith
  exact Int.natCast_dvd_natCast.mp ⟨j - d - k * N, by push_cast; exact this⟩

/-- X: r.horizon's direction for angle `t` counter-clockwise from east is the compass direction at
`π/2 - t`. -/
theorem grassDir_eq_compassDir (t : ℝ) :
    Grass.dirEast t = compassDirEast (π / 2 - t) ∧ Grass.dirNorth t = compassDirNorth (π / 2 - t) := by
  show Real.cos t = Real.sin (π / 2 - t) ∧ Real.sin t = Real.cos (π / 2 - t)
  exact ⟨(Real.sin_pi_div_two_sub t).symm, (Real.cos_pi_div_two_sub t).symm⟩

/-- X: with `N = 4m`, r.horizon map `k` is compass index `m - k` (mod `N`, by
`compassDir_index_periodic`). -/
theorem grass_index (k : ℝ) {m : ℝ} (hm : 0 < m) :
    Grass.dirEast (dirAngle k (4 * m)) = compassDirEast (dirAngle (m - k) (4 * m)) ∧
      Grass.dirNorth (dirAngle k (4 * m)) = compassDirNorth (dirAngle (m - k) (4 * m)) := by
  have e : dirAngle (m - k) (4 * m) = π / 2 - dirAngle k (4 * m) := by
    rw [dirAngle_real, dirAngle_real]; field_simp; ring
  rw [e]; exact grassDir_eq_compassDir _

/-- L: cardinals for `N = 4m`: index 0 north, `m` east, `2m` south, `3m` west; the raster step at
index 0 moves one row up (`Δrow = -s/Δy`, `Δcol = 0`) and at index `m` one column right. -/
theorem compassDir_cardinals {m : ℝ} (hm : 0 < m) (s dx dy : ℝ) :
    (compassDirEast (dirAngle 0 (4 * m)) = 0 ∧ compassDirNorth (dirAngle 0 (4 * m)) = 1) ∧
    (compassDirEast (dirAngle m (4 * m)) = 1 ∧ compassDirNorth (dirAngle m (4 * m)) = 0) ∧
    (compassDirEast (dirAngle (2 * m) (4 * m)) = 0 ∧
      compassDirNorth (dirAngle (2 * m) (4 * m)) = -1) ∧
    (compassDirEast (dirAngle (3 * m) (4 * m)) = -1 ∧
      compassDirNorth (dirAngle (3 * m) (4 * m)) = 0) ∧
    (rasterStepCol (dirAngle 0 (4 * m)) s dx = 0 ∧ rasterStepRow (dirAngle 0 (4 * m)) s dy = -s / dy) ∧
    (rasterStepCol (dirAngle m (4 * m)) s dx = s / dx ∧ rasterStepRow (dirAngle m (4 * m)) s dy = 0) := by
  have hm' : m ≠ 0 := hm.ne'
  have e0 : dirAngle 0 (4 * m) = 0 := by rw [dirAngle_real]; simp
  have e1 : dirAngle m (4 * m) = π / 2 := by rw [dirAngle_real]; field_simp; ring
  have e2 : dirAngle (2 * m) (4 * m) = π := by rw [dirAngle_real]; field_simp; ring
  have e3 : dirAngle (3 * m) (4 * m) = π / 2 + π := by rw [dirAngle_real]; field_simp; ring
  simp only [e0, e1, e2, e3, compassDirEast_real, compassDirNorth_real, rasterStepCol_real,
    rasterStepRow_real, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi, Real.cos_pi, Real.sin_add_pi, Real.cos_add_pi]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | trivial | ring

/-! ## `horizon.lookup_azimuth_frame` -/

@[eemt_bridge] theorem lookupAzimuth_real' (aS : ℝ) : lookupAzimuth aS = wrapTwoPi (π - aS) := rfl

@[eemt_bridge] theorem lookupAzimuth_real (aS : ℝ) :
    lookupAzimuth aS = if π - aS < 0 then π - aS + 2 * π else π - aS := by
  rw [lookupAzimuth_real', wrapTwoPi_real]

/-- E (range part; the solar family owns the azimuth kernels themselves): for `A_S ∈ [0, 2π)` the
lookup azimuth is in `[0, 2π)`. -/
theorem lookupAzimuth_range {aS : ℝ} (h0 : 0 ≤ aS) (h1 : aS < 2 * π) :
    0 ≤ lookupAzimuth aS ∧ lookupAzimuth aS < 2 * π := by
  rw [lookupAzimuth_real']
  exact wrapTwoPi_range (by linarith) (by linarith)

/-- E (congruence part): the lookup azimuth is `π - A_S` modulo `2π`. -/
theorem lookupAzimuth_coe (aS : ℝ) : ((lookupAzimuth aS : ℝ) : Real.Angle) = (π - aS : ℝ) := by
  rw [lookupAzimuth_real']; exact wrapTwoPi_coe _

/-- X (SDR-021): the legacy rsun lookup direction is the north-south mirror of the canonical one:
same east component, opposite north component. -/
@[eemt_divergence] theorem lookupRsun_mirror (aS : ℝ) :
    compassDirEast (Legacy.Horizon.lookupAzimuthRsun aS) = compassDirEast (lookupAzimuth aS) ∧
      compassDirNorth (Legacy.Horizon.lookupAzimuthRsun aS) =
        -compassDirNorth (lookupAzimuth aS) := by
  show Real.sin aS = Real.sin (lookupAzimuth aS) ∧ Real.cos aS = -Real.cos (lookupAzimuth aS)
  rw [lookupAzimuth_real', sin_wrapTwoPi, cos_wrapTwoPi, Real.sin_pi_sub, Real.cos_pi_sub, neg_neg]
  exact ⟨rfl, rfl⟩

/-- X (SDR-021): legacy and canonical lookup directions agree iff `cos c_sun = 0` (sun due east or
due west). -/
@[eemt_divergence] theorem lookupRsun_eq_iff (aS : ℝ) :
    (compassDirEast (Legacy.Horizon.lookupAzimuthRsun aS) = compassDirEast (lookupAzimuth aS) ∧
      compassDirNorth (Legacy.Horizon.lookupAzimuthRsun aS) = compassDirNorth (lookupAzimuth aS)) ↔
      Real.cos (lookupAzimuth aS) = 0 := by
  obtain ⟨hE, hN⟩ := lookupRsun_mirror aS
  rw [hN, compassDirNorth_real]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨hE, by rw [h, neg_zero]⟩

/-- L (witness, SDR-021): at solar noon `A_S = 0` the canonical lookup is south (`π`, north
component `-1`); the legacy lookup samples north (north component `1`). -/
@[eemt_divergence] theorem lookupRsun_noon_witness :
    lookupAzimuth (0 : ℝ) = π ∧ compassDirNorth (lookupAzimuth (0 : ℝ)) = -1 ∧
      compassDirNorth (Legacy.Horizon.lookupAzimuthRsun (0 : ℝ)) = 1 := by
  have h : lookupAzimuth (0 : ℝ) = π := by
    rw [lookupAzimuth_real, sub_zero, ite_eq_right (not_lt.mpr Real.pi_pos.le)]
  refine ⟨h, ?_, ?_⟩
  · rw [h, compassDirNorth_real, Real.cos_pi]
  · show Real.cos 0 = 1
    exact Real.cos_zero

/-! ## `horizon.interpolate` -/

@[eemt_bridge] theorem lerp_real' (a0 a1 t : ℝ) : lerp a0 a1 t = a0 + t * (a1 - a0) := rfl

@[eemt_bridge] theorem lerp_real (a0 a1 t : ℝ) : lerp a0 a1 t = a0 + t * (a1 - a0) := by
  rw [lerp_real']

@[eemt_bridge] theorem lerpGrass_real' (a0 a1 t : ℝ) :
    lerpGrass a0 a1 t = (1.0 - t) * a0 + t * a1 := rfl

@[eemt_bridge] theorem lerpGrass_real (a0 a1 t : ℝ) : lerpGrass a0 a1 t = (1 - t) * a0 + t * a1 := by
  rw [lerpGrass_real']; norm_num

/-- E: the rsun form `a₀ + t (a₁ - a₀)` equals the GRASS form `(1 - t) a₀ + t a₁`. -/
theorem lerp_eq_lerpGrass (a0 a1 t : ℝ) : lerp a0 a1 t = lerpGrass a0 a1 t := by
  rw [lerp_real, lerpGrass_real]; ring

/-- `lerp` stays between its end values for `t ∈ [0, 1]`. -/
theorem lerp_mem {a0 a1 t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a0 a1 ≤ lerp a0 a1 t ∧ lerp a0 a1 t ≤ max a0 a1 := by
  rw [lerp_real]
  rcases le_total a0 a1 with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- Fractional horizon index `u = (φ mod 2π) / (2π/N) = fract(φ / 2π) · N`. -/
noncomputable def horizonU (N : ℕ) (φ : ℝ) : ℝ := Int.fract (φ / (2 * π)) * N

/-- Lower index `i₀ = ⌊u⌋ mod N`. -/
noncomputable def horizonI0 (N : ℕ) (φ : ℝ) : ℕ := ⌊horizonU N φ⌋₊ % N

/-- Upper index `i₁ = (i₀ + 1) mod N`. -/
noncomputable def horizonI1 (N : ℕ) (φ : ℝ) : ℕ := (horizonI0 N φ + 1) % N

/-- Weight `t = u - ⌊u⌋`. -/
noncomputable def horizonT (N : ℕ) (φ : ℝ) : ℝ := Int.fract (horizonU N φ)

/-- `H(φ) = lerp(H_{i₀}, H_{i₁}, t)` over the stored horizon heights `Hs`. -/
noncomputable def horizonInterp (Hs : ℕ → ℝ) (N : ℕ) (φ : ℝ) : ℝ :=
  lerp (Hs (horizonI0 N φ)) (Hs (horizonI1 N φ)) (horizonT N φ)

/-- The fractional index is the documented `(φ mod 2π) / (2π/N)`, with
`φ mod 2π = φ - 2π ⌊φ/2π⌋`. -/
theorem horizonU_eq {N : ℕ} (hN : 0 < N) (φ : ℝ) :
    horizonU N φ = (φ - 2 * π * ⌊φ / (2 * π)⌋) / (2 * π / N) := by
  have hpi := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [horizonU, Int.fract]
  field_simp

/-- W: `N ≥ 1` gives a positive step, `0 ≤ t < 1`, and valid indices. -/
theorem horizonInterp_wellDefined {N : ℕ} (hN : 0 < N) (φ : ℝ) :
    0 < 2 * π / N ∧ 0 ≤ horizonT N φ ∧ horizonT N φ < 1 ∧ horizonI0 N φ < N ∧
      horizonI1 N φ < N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨by have := Real.pi_pos; positivity, Int.fract_nonneg _, Int.fract_lt_one _,
    Nat.mod_lt _ hN, Nat.mod_lt _ hN⟩

/-- B: `H(φ)` lies between its two neighbours ... -/
theorem horizonInterp_between (Hs : ℕ → ℝ) (N : ℕ) (φ : ℝ) :
    min (Hs (horizonI0 N φ)) (Hs (horizonI1 N φ)) ≤ horizonInterp Hs N φ ∧
      horizonInterp Hs N φ ≤ max (Hs (horizonI0 N φ)) (Hs (horizonI1 N φ)) :=
  lerp_mem (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- B: ... hence `0 ≤ H(φ) < π/2` when every stored `H_i` is. -/
theorem horizonInterp_range (Hs : ℕ → ℝ) (N : ℕ) (hH : ∀ i, 0 ≤ Hs i ∧ Hs i < π / 2) (φ : ℝ) :
    0 ≤ horizonInterp Hs N φ ∧ horizonInterp Hs N φ < π / 2 := by
  obtain ⟨h1, h2⟩ := horizonInterp_between Hs N φ
  obtain ⟨a0, a1⟩ := hH (horizonI0 N φ)
  obtain ⟨b0, b1⟩ := hH (horizonI1 N φ)
  exact ⟨(le_min a0 b0).trans h1, h2.trans_lt (max_lt a1 b1)⟩

/-- L: exact at the nodes: `H(2πk/N) = H_k` for `k < N`. -/
theorem horizonInterp_node (Hs : ℕ → ℝ) {N k : ℕ} (hk : k < N) :
    horizonInterp Hs N (2 * π * k / N) = Hs k := by
  have hpi := Real.pi_pos
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkN : (k : ℝ) < N := by exact_mod_cast hk
  have hu : horizonU N (2 * π * k / N) = k := by
    rw [horizonU]
    have e : 2 * π * (k : ℝ) / N / (2 * π) = k / N := by field_simp
    rw [e, Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hNr).mpr hkN⟩]
    field_simp
  have h0 : horizonI0 N (2 * π * k / N) = k := by
    rw [horizonI0, hu, Nat.floor_natCast, Nat.mod_eq_of_lt hk]
  have ht : horizonT N (2 * π * k / N) = 0 := by
    rw [horizonT, hu, Int.fract_natCast]
  rw [horizonInterp, h0, ht, lerp_real]; ring

/-- L: periodic, `H(φ + 2π) = H(φ)`. -/
theorem horizonInterp_periodic (Hs : ℕ → ℝ) (N : ℕ) (φ : ℝ) :
    horizonInterp Hs N (φ + 2 * π) = horizonInterp Hs N φ := by
  have hpi := Real.pi_pos
  have hu : horizonU N (φ + 2 * π) = horizonU N φ := by
    rw [horizonU, horizonU]
    have e : (φ + 2 * π) / (2 * π) = φ / (2 * π) + 1 := by field_simp
    rw [e, Int.fract_add_one]
  simp only [horizonInterp, horizonI1, horizonI0, horizonT, hu]

/-- M: non-decreasing in each stored height (weights `1 - t` and `t` are non-negative). -/
theorem horizonInterp_mono {Hs Hs' : ℕ → ℝ} (h : ∀ i, Hs i ≤ Hs' i) (N : ℕ) (φ : ℝ) :
    horizonInterp Hs N φ ≤ horizonInterp Hs' N φ := by
  have t0 := Int.fract_nonneg (horizonU N φ)
  have t1 := Int.fract_lt_one (horizonU N φ)
  simp only [horizonInterp, lerp_eq_lerpGrass, lerpGrass_real, horizonT]
  have := h (horizonI0 N φ)
  have := h (horizonI1 N φ)
  nlinarith

/-- L (cell identity): for `u = horizonU N φ ∈ [k, k+1)`, `k < N`, the interpolant is
`lerp(H_k, H_{(k+1) mod N}, u - k)`. -/
theorem horizonInterp_cell (Hs : ℕ → ℝ) {N k : ℕ} (hk : k < N) {φ : ℝ}
    (hu : (k : ℝ) ≤ horizonU N φ) (hu' : horizonU N φ < k + 1) :
    horizonInterp Hs N φ = lerp (Hs k) (Hs ((k + 1) % N)) (horizonU N φ - k) := by
  have hu0 : 0 ≤ horizonU N φ := le_trans (Nat.cast_nonneg k) hu
  have hfl : ⌊horizonU N φ⌋₊ = k := (Nat.floor_eq_iff hu0).mpr ⟨hu, hu'⟩
  have h0 : horizonI0 N φ = k := by rw [horizonI0, hfl, Nat.mod_eq_of_lt hk]
  have ht : horizonT N φ = horizonU N φ - k := by
    rw [horizonT, Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, ⟨k, by push_cast; ring⟩⟩
  rw [horizonInterp, horizonI1, h0, ht]

/-- On `[0, 2π)` the fractional index is `φ N / 2π`. -/
@[eemt_helper] theorem horizonU_of_mem (N : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 2 * π) :
    horizonU N φ = φ / (2 * π) * N := by
  have hpi := Real.pi_pos
  rw [horizonU, Int.fract_eq_self.mpr ⟨div_nonneg h0 (by positivity),
    (div_lt_one (by positivity)).mpr h1⟩]

/-- On the closed cell `[2πk/N, 2π(k+1)/N]` the interpolant is the affine function
`lerp(H_k, H_{(k+1) mod N}, φN/2π - k)` (the right end included, through the node value and,
for `k = N - 1`, periodicity). -/
@[eemt_helper] theorem horizonInterp_piece (Hs : ℕ → ℝ) {N k : ℕ} (hk : k < N) {φ : ℝ}
    (h0 : 2 * π * k / N ≤ φ) (h1 : φ ≤ 2 * π * (k + 1) / N) :
    horizonInterp Hs N φ = lerp (Hs k) (Hs ((k + 1) % N)) (φ / (2 * π) * N - k) := by
  have hpi := Real.pi_pos
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  rcases lt_or_eq_of_le h1 with h1 | h1
  · have hφ0 : 0 ≤ φ := le_trans (by positivity) h0
    have hφ1 : φ < 2 * π := by
      refine lt_of_lt_of_le h1 ?_
      rw [div_le_iff₀ hNr]; nlinarith
    have hu := horizonU_of_mem N hφ0 hφ1
    have hA : (k : ℝ) ≤ φ / (2 * π) * N := by
      rw [div_le_iff₀ hNr] at h0
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have hB : φ / (2 * π) * N < k + 1 := by
      rw [lt_div_iff₀ hNr] at h1
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    rw [horizonInterp_cell Hs hk (by rw [hu]; exact hA) (by rw [hu]; exact hB), hu]
  · subst h1
    have e : 2 * π * ((k : ℝ) + 1) / N / (2 * π) * N - k = 1 := by field_simp; ring
    rw [e, lerp_real, one_mul, add_sub_cancel]
    rcases Nat.lt_or_ge (k + 1) N with hlt | hge
    · have := horizonInterp_node Hs hlt
      push_cast at this
      rw [this, Nat.mod_eq_of_lt hlt]
    · have hkN : k + 1 = N := le_antisymm hk hge
      have hkNr : (k : ℝ) + 1 = N := by exact_mod_cast hkN
      have e2 : 2 * π * ((k : ℝ) + 1) / N = 0 + 2 * π := by rw [hkNr]; field_simp; ring
      rw [e2, horizonInterp_periodic, hkN, Nat.mod_self]
      have := horizonInterp_node Hs (k := 0) hN
      simpa using this

/-- L: for `N ≥ 1` the interpolant `φ ↦ H(φ)` is continuous on all of ℝ, across every node and
the wrap from index `N - 1` to `0`. -/
theorem horizonInterp_continuous (Hs : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    Continuous (horizonInterp Hs N) := by
  have hpi := Real.pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcell : ∀ k < N,
      ContinuousOn (horizonInterp Hs N) (Set.Icc (2 * π * k / N) (2 * π * (k + 1) / N)) := by
    intro k hk
    have hc : Continuous
        (fun φ : ℝ => lerp (Hs k) (Hs ((k + 1) % N)) (φ / (2 * π) * N - k)) := by
      simp only [lerp_real]; fun_prop
    exact hc.continuousOn.congr (fun φ hφ => horizonInterp_piece Hs hk hφ.1 hφ.2)
  have hupto : ∀ k ≤ N, ContinuousOn (horizonInterp Hs N) (Set.Icc 0 (2 * π * k / N)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, mul_zero, zero_div, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      have hU := (ih hk'.le).union_of_isClosed (hcell k hk') isClosed_Icc isClosed_Icc
      rw [Set.Icc_union_Icc_eq_Icc (by positivity)
        (div_le_div_of_nonneg_right (by nlinarith) hNr.le)] at hU
      push_cast
      exact hU
  have h02 : ContinuousOn (horizonInterp Hs N) (Set.Icc 0 (2 * π)) := by
    have := hupto N le_rfl
    rwa [show 2 * π * (N : ℝ) / N = 2 * π by field_simp] at this
  have hper : Function.Periodic (horizonInterp Hs N) (2 * π) := horizonInterp_periodic Hs N
  have hleft : ContinuousOn (horizonInterp Hs N) (Set.Icc (-(2 * π / N)) 0) := by
    have hlast := hcell (N - 1) (Nat.sub_lt hN one_pos)
    have hcast : ((N - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN.ne'), Nat.cast_one]
    rw [hcast] at hlast
    have hcomp : ContinuousOn (fun φ => horizonInterp Hs N (φ + 2 * π))
        (Set.Icc (-(2 * π / N)) 0) := by
      refine hlast.comp (continuous_id.add continuous_const).continuousOn ?_
      intro φ hφ
      obtain ⟨ha, hb⟩ := hφ
      constructor
      · have e : 2 * π * ((N : ℝ) - 1) / N = -(2 * π / N) + 2 * π := by field_simp; ring
        rw [e]; linarith
      · have e : 2 * π * ((N : ℝ) - 1 + 1) / N = 0 + 2 * π := by field_simp; ring
        rw [e]; linarith
    exact hcomp.congr (fun φ _ => (hper φ).symm)
  have hall : ContinuousOn (horizonInterp Hs N) (Set.Icc (-(2 * π / N)) (2 * π)) := by
    have := hleft.union_of_isClosed h02 isClosed_Icc isClosed_Icc
    rwa [Set.Icc_union_Icc_eq_Icc (by have : 0 < 2 * π / N := by positivity
                                      linarith) (by positivity)] at this
  rw [continuous_iff_continuousAt]
  intro x
  set m : ℤ := ⌊x / (2 * π)⌋
  have hx' : x - m * (2 * π) = 2 * π * Int.fract (x / (2 * π)) := by
    rw [Int.fract]; field_simp; ring
  have hf0 := Int.fract_nonneg (x / (2 * π))
  have hf1 := Int.fract_lt_one (x / (2 * π))
  have hlo : -(2 * π / N) < x - m * (2 * π) := by
    rw [hx']; have : 0 < 2 * π / N := by positivity
    nlinarith
  have hhi : x - m * (2 * π) < 2 * π := by rw [hx']; nlinarith
  have hca : ContinuousAt (horizonInterp Hs N) (x - m * (2 * π)) :=
    hall.continuousAt (Icc_mem_nhds hlo hhi)
  have heq : horizonInterp Hs N = fun y => horizonInterp Hs N (y - m * (2 * π)) :=
    funext fun y => (hper.sub_int_mul_eq m).symm
  rw [heq]
  exact ContinuousAt.comp (g := horizonInterp Hs N) (f := fun y : ℝ => y - m * (2 * π)) hca
    (continuous_id.sub continuous_const).continuousAt

/-- L: with one direction (`N = 1`) the horizon is constant, `H(φ) = H_0`. -/
theorem horizonInterp_one (Hs : ℕ → ℝ) (φ : ℝ) : horizonInterp Hs 1 φ = Hs 0 := by
  simp only [horizonInterp, horizonI1, horizonI0, Nat.mod_one, lerp_real, sub_self, mul_zero,
    add_zero]

/-! ## `horizon.step_distance` -/

@[eemt_bridge] theorem stepLength_real' (dist dx dy : ℝ) :
    stepLength dist dx dy = dist * (0.5 * (dx + dy)) := rfl

@[eemt_bridge] theorem stepLength_real (dist dx dy : ℝ) :
    stepLength dist dx dy = dist * ((dx + dy) / 2) := by
  have h : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [stepLength_real', h]; ring

@[eemt_bridge] theorem rayDistance_real' (k s : ℝ) : rayDistance k s = k * s := rfl

@[eemt_bridge] theorem rayDistance_real (k s : ℝ) : rayDistance k s = k * s := by
  rw [rayDistance_real']

/-- B: for `dist = 1`, `s > 0` and `min(Δx, Δy) ≤ s ≤ max(Δx, Δy)` ... -/
theorem stepLength_bounds {dx dy : ℝ} (hx : 0 < dx) (hy : 0 < dy) :
    0 < stepLength 1 dx dy ∧ min dx dy ≤ stepLength 1 dx dy ∧ stepLength 1 dx dy ≤ max dx dy := by
  rw [stepLength_real, one_mul]
  refine ⟨by positivity, ?_, ?_⟩
  · rcases le_total dx dy with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rcases le_total dx dy with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

/-- B: ... and the rsun sample distance `L_k = k s` is positive for `k > 0` and strictly increasing
in `k`. -/
theorem rayDistance_pos_strictMono {s : ℝ} (hs : 0 < s) :
    (∀ k : ℝ, 0 < k → 0 < rayDistance k s) ∧ StrictMono (fun k : ℝ => rayDistance k s) := by
  refine ⟨fun k hk => by rw [rayDistance_real]; positivity, fun a b hab => ?_⟩
  simp only [rayDistance_real]
  exact mul_lt_mul_of_pos_right hab hs

/-- Helper for `ray_centre_distance` (any `L ≥ 0`, triangle inequality): the sample point is
`p = p₀ + L (sin c, cos c)` with `p₀` the centre of the origin cell and `L = k s ≥ 0`; the centre of
its (nearest) cell is `p + (e_x, e_y)` with `|e_x| ≤ Δx/2`, `|e_y| ≤ Δy/2`. Then the GRASS
centre-to-centre distance differs from `L` by at most half the cell diagonal. -/
@[eemt_helper] theorem ray_centre_distance_aux {L ex ey dx dy : ℝ} (c : ℝ) (hL : 0 ≤ L)
    (hex : |ex| ≤ dx / 2)
    (hey : |ey| ≤ dy / 2) :
    |Real.sqrt ((L * Real.sin c + ex) ^ 2 + (L * Real.cos c + ey) ^ 2) - L| ≤
      Real.sqrt (dx ^ 2 + dy ^ 2) / 2 := by
  set a : ℂ := ⟨L * Real.sin c + ex, L * Real.cos c + ey⟩ with ha_def
  set b : ℂ := ⟨L * Real.sin c, L * Real.cos c⟩ with hb_def
  have ha : ‖a‖ = Real.sqrt ((L * Real.sin c + ex) ^ 2 + (L * Real.cos c + ey) ^ 2) := by
    rw [ha_def, norm_mk]; congr 1; ring
  have hb : ‖b‖ = L := by
    rw [hb_def, norm_mk]
    have e : L * Real.sin c * (L * Real.sin c) + L * Real.cos c * (L * Real.cos c) = L ^ 2 := by
      linear_combination L ^ 2 * Real.sin_sq_add_cos_sq c
    rw [e, Real.sqrt_sq hL]
  have hab : ‖a - b‖ = Real.sqrt (ex * ex + ey * ey) := by
    have e : a - b = ⟨ex, ey⟩ := by
      apply Complex.ext <;> simp [ha_def, hb_def]
    rw [e, norm_mk]
  have htri := abs_norm_sub_norm_le a b
  rw [ha, hb, hab] at htri
  refine htri.trans ?_
  have hdx : 0 ≤ dx := by linarith [abs_nonneg ex]
  have hdy : 0 ≤ dy := by linarith [abs_nonneg ey]
  have hR : Real.sqrt (dx ^ 2 + dy ^ 2) / 2 = Real.sqrt ((dx ^ 2 + dy ^ 2) / 4) := by
    have hq : (dx ^ 2 + dy ^ 2) / 4 = (Real.sqrt (dx ^ 2 + dy ^ 2) / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [hq, Real.sqrt_sq (by positivity)]
  rw [hR]
  apply Real.sqrt_le_sqrt
  have h1 : ex * ex ≤ (dx / 2) ^ 2 := by
    have := abs_mul_abs_self ex
    nlinarith [abs_nonneg ex]
  have h2 : ey * ey ≤ (dy / 2) ^ 2 := by
    have := abs_mul_abs_self ey
    nlinarith [abs_nonneg ey]
  nlinarith

/-- X (ray distance vs cell-centre distance, triangle inequality) for the rsun sample distance
`L = rayDistance k s = k s` (`k, s ≥ 0`): the sample point is `p = p₀ + L (sin c, cos c)` with `p₀`
the centre of the origin cell; the centre of its (nearest) cell is `p + (e_x, e_y)` with
`|e_x| ≤ Δx/2`, `|e_y| ≤ Δy/2`. The GRASS centre-to-centre distance differs from `L` by at most
half the cell diagonal. -/
theorem ray_centre_distance {k s ex ey dx dy : ℝ} (c : ℝ) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hex : |ex| ≤ dx / 2) (hey : |ey| ≤ dy / 2) :
    |Real.sqrt ((rayDistance k s * Real.sin c + ex) ^ 2 + (rayDistance k s * Real.cos c + ey) ^ 2) -
        rayDistance k s| ≤ Real.sqrt (dx ^ 2 + dy ^ 2) / 2 :=
  ray_centre_distance_aux c (by rw [rayDistance_real]; positivity) hex hey

/-- The step length as a quantity: `dist · ½(Δx + Δy)`. -/
noncomputable def stepLengthQ (dist : ℝ) (dx dy : Units.Qty Units.Dim.length) :
    Units.Qty Units.Dim.length :=
  dist • ((0.5 : ℝ) • (dx + dy))

/-- U: the step is a length (metres when the cell sizes are in metres). -/
@[eemt_unit_bridge] theorem stepLength_units (u : Units.Unit Units.Dim.length) (dist dx dy : ℝ) :
    (stepLengthQ dist (.of dx u) (.of dy u)).si = stepLength dist (dx * u.factor) (dy * u.factor) ∧
      (stepLengthQ dist (.of dx Units.meter) (.of dy Units.meter)).valIn Units.meter =
        stepLength dist dx dy := by
  constructor
  · simp only [stepLengthQ, Units.Qty.smul_si, Units.Qty.add_si, Units.Qty.of_si, stepLength_real']
  · simp only [stepLengthQ, Units.Qty.valIn, Units.Qty.smul_si, Units.Qty.add_si, Units.Qty.of_si,
      Units.meter, stepLength_real', mul_one, div_one]

end EEMT.Horizon
