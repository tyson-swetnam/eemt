-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
/-!
# Statistics and documentation-example conventions

Rows `support.validation_metrics`, `support.outlier_3sigma`, `support.sensitivity_index`,
`support.ndvi`, `support.aspect_sector_masks`, `support.daymet_monthly_cdo_monmean` and the legacy
form of `support.examples_pseudo_hargreaves_pet` (tier 2; SDR-065 A, SDR-041 A).

Sums of lists are left folds in the kernels and `List.sum` over ℝ (bridges in
`EEMTVerify.BiomassSupport.Common`). Sample statistics over a finite index type use the population
convention of the documentation (`np.nanstd`, ddof = 0) where the row says so.
-/
namespace EEMT.Support
open Set Filter Topology

/-! ## List helpers -/

@[eemt_helper] theorem list_abs_sum_le (l : List ℝ) : |l.sum| ≤ (l.map fun d => |d|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le x l.sum).trans (by linarith)

@[eemt_helper] theorem list_sq_sum_le (l : List ℝ) :
    l.sum ^ 2 ≤ l.length * (l.map fun d => d ^ 2).sum := by
  have := Multiset.sq_sum_le_card_mul_sum_sq (l : Multiset ℝ)
  simpa using this

@[eemt_helper] theorem list_eq_zero_of_sum_eq_zero (l : List ℝ) (h0 : ∀ x ∈ l, 0 ≤ x)
    (h : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.sum_cons] at h
    have hy := h0 y List.mem_cons_self
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx => h0 x (List.mem_cons_of_mem y hx)
    have hs := List.sum_nonneg hl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · linarith
    · exact ih hl (by linarith) x hx

/-! ## `support.validation_metrics` (kernel `errRmse`; also `errMae`, `errBias`, `errRelRmse`,
`errRelBias`) -/

/-- Bridge 1. -/
@[eemt_bridge] theorem errRmse_real' (o c : List ℝ) :
    errRmse o c = Real.sqrt (listMean ((errDiffs o c).map fun d => d * d)) := rfl

/-- Bridge 2: `√(Σ (c_i − o_i)² / n)` over the paired values. -/
@[eemt_bridge] theorem errRmse_real (o c : List ℝ) :
    errRmse o c = Real.sqrt (((errDiffs o c).map fun d => d ^ 2).sum / (errDiffs o c).length) := by
  rw [errRmse_real', listMean_real, List.length_map]
  simp only [sq]

/-- Bridge (companion kernel `errMae`). -/
@[eemt_bridge] theorem errMae_real (o c : List ℝ) :
    errMae o c = ((errDiffs o c).map fun d => |d|).sum / (errDiffs o c).length := by
  show listMean _ = _
  rw [listMean_real, List.length_map]; rfl

/-- Bridge (companion kernel `errBias`). -/
@[eemt_bridge] theorem errBias_real (o c : List ℝ) :
    errBias o c = (errDiffs o c).sum / (errDiffs o c).length := listMean_real _

/-- B: `|bias| ≤ MAE ≤ RMSE` for every finite sample (triangle inequality, then the power-mean
inequality `(Σ|d|)² ≤ n Σ d²`). -/
theorem errMetrics_bounds (o c : List ℝ) :
    |errBias o c| ≤ errMae o c ∧ errMae o c ≤ errRmse o c := by
  rw [errBias_real, errMae_real, errRmse_real]
  set d := errDiffs o c
  have hn : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have habs : 0 ≤ (d.map fun x => |x|).sum := List.sum_nonneg (by simp)
  constructor
  · rw [abs_div, abs_of_nonneg hn]
    exact div_le_div_of_nonneg_right (list_abs_sum_le d) hn
  · apply Real.le_sqrt_of_sq_le
    rcases hn.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hsq := list_sq_sum_le (d.map fun x => |x|)
      simp only [List.length_map, List.map_map, Function.comp_def, sq_abs] at hsq
      rw [div_pow, div_le_div_iff₀ (by positivity) hpos]
      nlinarith

/-- L: `RMSE = 0` iff every pair agrees (`c_i = o_i`). -/
theorem errRmse_eq_zero_iff (o c : List ℝ) :
    errRmse o c = 0 ↔ ∀ d ∈ errDiffs o c, d = 0 := by
  rw [errRmse_real]
  set d := errDiffs o c
  have hs : 0 ≤ (d.map fun x => x ^ 2).sum := List.sum_nonneg (by simp [sq_nonneg])
  constructor
  · intro h x hx
    rcases (Nat.eq_zero_or_pos d.length) with h0 | hpos
    · exact absurd hx (by simp [List.length_eq_zero_iff.mp h0])
    · have hpos' : (0 : ℝ) < d.length := by exact_mod_cast hpos
      rw [Real.sqrt_eq_zero (div_nonneg hs hpos'.le), div_eq_zero_iff] at h
      rcases h with h | h
      · have := list_eq_zero_of_sum_eq_zero _ (by simp [sq_nonneg]) h (x ^ 2)
          (List.mem_map_of_mem hx)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      · linarith
  · intro h
    have : (d.map fun x => x ^ 2).sum = 0 := by
      rw [List.sum_eq_zero]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simp [h x hx]
    rw [this]; simp

/-- `errDiffs` lists `c_i − o_i` for the pairs of `List.zip o c`, so `RMSE = 0` iff `c_i = o_i`
for every pair. -/
theorem errDiffs_eq_map_zip (o c : List ℝ) :
    errDiffs o c = (List.zip o c).map fun p => p.2 - p.1 := by
  show List.zipWith _ o c = _
  induction o generalizing c with
  | nil => simp
  | cons x o ih => cases c with
    | nil => simp
    | cons y c => simp [List.zipWith_cons_cons, List.zip_cons_cons, ih]

/-! ## `support.outlier_3sigma` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem outlierFlag_real' (x mean sd : ℝ) :
    outlierFlag x mean sd = if 3.0 * sd < |x - mean| then 1.0 else 0.0 := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem outlierFlag_real (x mean sd : ℝ) :
    outlierFlag x mean sd = if 3 * sd < |x - mean| then 1 else 0 := by
  rw [outlierFlag_real']; norm_num

@[eemt_helper] theorem outlierFlag_eq_one_iff (x mean sd : ℝ) :
    outlierFlag x mean sd = 1 ↔ 3 * sd < |x - mean| := by
  rw [outlierFlag_real]; split_ifs with h <;> simp [h]

section Population
variable {n : ℕ} (x : Fin n → ℝ)

/-- Population mean of `n` values. -/
noncomputable def popMean : ℝ := (∑ i, x i) / n

/-- Sum of squared deviations from the population mean. -/
noncomputable def popSS : ℝ := ∑ i, (x i - popMean x) ^ 2

/-- Population standard deviation (ddof = 0, `np.nanstd`). -/
noncomputable def popSD : ℝ := Real.sqrt (popSS x / n)

@[eemt_helper] theorem sum_dev_zero (hn : 0 < n) : ∑ i, (x i - popMean x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    popMean]
  field_simp
  ring

@[eemt_helper] theorem popSD_sq (hn : 0 < n) : popSD x ^ 2 = popSS x / n := by
  have : 0 ≤ popSS x := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [popSD, Real.sq_sqrt (div_nonneg this (by positivity))]

/-- Samuelson's inequality: `n (x_j − μ)² ≤ (n − 1) Σ (x_i − μ)²`, i.e.
`|x_j − μ| ≤ √(n − 1) σ` with the population SD. -/
theorem samuelson (hn : 0 < n) (j : Fin n) :
    (n : ℝ) * (x j - popMean x) ^ 2 ≤ (n - 1) * popSS x := by
  set y := fun i => x i - popMean x with hy
  have hs : ∑ i, y i = 0 := sum_dev_zero x hn
  have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
  have hsplit2 := Finset.add_sum_erase Finset.univ (fun i => y i ^ 2) (Finset.mem_univ j)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase j) (f := y)
  have hcard : ((Finset.univ.erase j).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  rw [hcard] at hcs
  have hrest : ∑ i ∈ Finset.univ.erase j, y i = -y j := by linarith
  rw [hrest, neg_sq] at hcs
  have hSS : popSS x = y j ^ 2 + ∑ i ∈ Finset.univ.erase j, y i ^ 2 := by
    rw [popSS]; exact hsplit2.symm
  rw [hSS]
  show (n : ℝ) * y j ^ 2 ≤ _
  nlinarith

/-- B (Samuelson): `|x_j − μ| ≤ √(n − 1) · σ` for every sample value (population SD). -/
theorem samuelson_abs (hn : 0 < n) (j : Fin n) :
    |x j - popMean x| ≤ Real.sqrt (n - 1) * popSD x := by
  have h := samuelson x hn j
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hss : 0 ≤ popSS x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [popSD, ← Real.sqrt_mul hn1, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [mul_div_assoc', le_div_iff₀ hn']
  linarith

/-- B (Samuelson, consequence): with at most 10 values no value can be flagged by the strict
`|x − μ| > 3σ` rule. -/
theorem outlier_none_small_sample (hn : 0 < n) (h10 : n ≤ 10) (j : Fin n) :
    outlierFlag (x j) (popMean x) (popSD x) = 0 := by
  rw [outlierFlag_real]
  split_ifs with hlt
  swap; · rfl
  exfalso
  have hs := samuelson x hn j
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h10' : (n : ℝ) ≤ 10 := by exact_mod_cast h10
  have hsd : 0 ≤ popSD x := Real.sqrt_nonneg _
  have hsq : (3 * popSD x) ^ 2 < (x j - popMean x) ^ 2 := by
    rw [← sq_abs (x j - popMean x)]
    exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  rw [mul_pow, popSD_sq x hn] at hsq
  have hss : 0 ≤ popSS x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : 9 * popSS x < (n : ℝ) * (x j - popMean x) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hsq hn'
    have e : (n : ℝ) * (3 ^ 2 * (popSS x / n)) = 9 * popSS x := by field_simp; ring
    linarith
  nlinarith

/-- B (Chebyshev): at most one ninth of the values can be flagged (population SD):
`9 · #{i : flagged} ≤ n`. -/
theorem outlier_chebyshev (hn : 0 < n) :
    9 * (Finset.univ.filter fun i => outlierFlag (x i) (popMean x) (popSD x) = 1).card ≤ n := by
  set F := Finset.univ.filter fun i => outlierFlag (x i) (popMean x) (popSD x) = 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hss : 0 ≤ popSS x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsd : 0 ≤ popSD x := Real.sqrt_nonneg _
  have hmem : ∀ i ∈ F, 9 * (popSS x / n) < (x i - popMean x) ^ 2 := by
    intro i hi
    have hlt := (outlierFlag_eq_one_iff _ _ _).mp (Finset.mem_filter.mp hi).2
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
    rw [sq_abs, mul_pow, popSD_sq x hn] at this
    linarith
  have hsub : ∑ i ∈ F, (x i - popMean x) ^ 2 ≤ popSS x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun i _ _ => sq_nonneg _
  have hcard : (F.card : ℝ) * (9 * (popSS x / n)) ≤ ∑ i ∈ F, (x i - popMean x) ^ 2 := by
    have := Finset.card_nsmul_le_sum F (fun i => (x i - popMean x) ^ 2) (9 * (popSS x / n))
      fun i hi => (hmem i hi).le
    simpa [nsmul_eq_mul] using this
  rcases hss.eq_or_lt with h0 | hpos
  · -- no spread: nothing is flagged
    have hF : F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have h1 := hmem i hi
      have h2 : (x i - popMean x) ^ 2 ≤ popSS x :=
        Finset.single_le_sum (f := fun i => (x i - popMean x) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [← h0] at h1 h2
      simp at h1
      linarith
    simp [hF]
  · have h9 : (F.card : ℝ) * 9 * popSS x ≤ n * popSS x := by
      have h1 := hcard.trans hsub
      have e : (F.card : ℝ) * (9 * (popSS x / n)) * n = F.card * 9 * popSS x := by field_simp
      have h2 := mul_le_mul_of_nonneg_right h1 hn'.le
      linarith
    have : (F.card : ℝ) * 9 ≤ n := le_of_mul_le_mul_right h9 hpos
    exact_mod_cast (by linarith : (9 : ℝ) * F.card ≤ n)

end Population

/-! ## `support.sensitivity_index` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem sensitivityIndex_real' (eh el eb ph pl pb : ℝ) :
    sensitivityIndex eh el eb ph pl pb = ((eh - el) / eb) / ((ph - pl) / pb) := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem sensitivityIndex_real (eh el eb ph pl pb : ℝ) :
    sensitivityIndex eh el eb ph pl pb = ((eh - el) / eb) / ((ph - pl) / pb) :=
  sensitivityIndex_real' eh el eb ph pl pb

/-- L: for a linear response `EEMT = k p` (with `EEMT_base = k p_base`) the index is exactly 1
for any `p_low ≠ p_high`. -/
theorem sensitivityIndex_linear {k ph pl pb : ℝ} (hk : k ≠ 0) (hb : pb ≠ 0) (hne : ph ≠ pl) :
    sensitivityIndex (k * ph) (k * pl) (k * pb) ph pl pb = 1 := by
  rw [sensitivityIndex_real]
  have : ph - pl ≠ 0 := sub_ne_zero.mpr hne
  field_simp

/-- L (restated: `p_low = p_base` held fixed and `p_high = p_base + h`, `h → 0`): for a power-law
response `EEMT = k p^m` the index tends to the elasticity `m`. -/
theorem sensitivityIndex_power_tendsto {k m pb : ℝ} (hk : k ≠ 0) (hb : 0 < pb) :
    Tendsto (fun h => sensitivityIndex (k * (pb + h) ^ m) (k * pb ^ m) (k * pb ^ m) (pb + h) pb pb)
      (𝓝[≠] 0) (𝓝 m) := by
  have hd := (Real.hasDerivAt_rpow_const (p := m) (Or.inl hb.ne')).tendsto_slope_zero
  have hpm : 0 < pb ^ m := Real.rpow_pos_of_pos hb m
  have hlim := hd.mul_const (pb / pb ^ m)
  have hval : m * pb ^ (m - 1) * (pb / pb ^ m) = m := by
    rw [Real.rpow_sub_one hb.ne']
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [sensitivityIndex_real]
  simp only [smul_eq_mul]
  have hh' : h ≠ 0 := hh
  rw [show pb + h - pb = h by ring]
  field_simp

/-! ## `support.ndvi` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem ndvi_real' (nir red : ℝ) : ndvi nir red = (nir - red) / (nir + red) := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem ndvi_real (nir red : ℝ) : ndvi nir red = (nir - red) / (nir + red) :=
  ndvi_real' nir red

/-- W: with `ρ_NIR + ρ_red ≠ 0` the division is a true division; at `(0, 0)` the ℝ kernel returns
0 where Float returns NaN (kept out of the vectors). -/
theorem ndvi_wellDefined :
    (∀ nir red : ℝ, nir + red ≠ 0 → ndvi nir red * (nir + red) = nir - red) ∧
      ndvi (0 : ℝ) 0 = 0 := by
  refine ⟨fun nir red h => ?_, ?_⟩
  · rw [ndvi_real]; field_simp
  · rw [ndvi_real]; simp

/-- B: on the domain (`ρ ≥ 0`, `ρ_NIR + ρ_red > 0`), `−1 ≤ NDVI ≤ 1`. -/
theorem ndvi_bounds {nir red : ℝ} (hn : 0 ≤ nir) (hr : 0 ≤ red) (hs : 0 < nir + red) :
    -1 ≤ ndvi nir red ∧ ndvi nir red ≤ 1 := by
  rw [ndvi_real]
  constructor
  · rw [le_div_iff₀ hs]; linarith
  · rw [div_le_iff₀ hs]; linarith

/-- L (restated: `ρ_NIR ≠ ρ_red` and non-zero denominators added; at equal bands both forms are
0): NDVI is invariant under a common positive scaling of both bands but not under a common
offset `b ≠ 0`, which is why the Collection 2 offset must be applied first. -/
theorem ndvi_scale_offset {nir red a b : ℝ} :
    (0 < a → nir + red ≠ 0 → ndvi (a * nir) (a * red) = ndvi nir red) ∧
      (b ≠ 0 → nir ≠ red → nir + red ≠ 0 → a * nir + b + (a * red + b) ≠ 0 →
        ndvi (a * nir + b) (a * red + b) ≠ ndvi nir red) := by
  constructor
  · intro ha hs
    rw [ndvi_real, ndvi_real]
    rw [show a * nir - a * red = a * (nir - red) by ring,
      show a * nir + a * red = a * (nir + red) by ring, mul_div_mul_left _ _ ha.ne']
  · intro hb hne hs hs' heq
    rw [ndvi_real, ndvi_real, div_eq_div_iff hs' hs] at heq
    have : 2 * b * (nir - red) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hb (by linarith)
    · exact hne (sub_eq_zero.mp h)

/-- Bridge for the legacy unsigned 16-bit form (docs/data-sources/index.md:473). -/
@[eemt_bridge] theorem ndviUint16_real (nir red : ℝ) :
    Legacy.Support.ndviUint16 nir red =
      (if nir < red then 65536.0 + nir - red else nir - red) /
        (if nir + red < 65536.0 then nir + red else nir + red - 65536.0) := rfl

/-- X: unsigned 16-bit arithmetic of the documented example. For `0 ≤ n < r` with
`n + r ≤ 65535` the wrapped numerator is `65536 + n − r`, and the result exceeds 1 iff
`r < 32768`. Witness `n = 8000`, `r = 9000`: `64536/17000` (> 3.79, outside [−1, 1]) where the
signed formula gives `−1000/17000` (≈ −0.0588). -/
@[eemt_divergence] theorem ndvi_uint16_divergence :
    (∀ n r : ℝ, 0 ≤ n → n < r → n + r ≤ 65535 →
      Legacy.Support.ndviUint16 n r = (65536 + n - r) / (n + r) ∧
        (1 < Legacy.Support.ndviUint16 n r ↔ r < 32768)) ∧
      Legacy.Support.ndviUint16 (8000 : ℝ) 9000 = 64536 / 17000 ∧
      ndvi (8000 : ℝ) 9000 = -1000 / 17000 ∧
      3.79 < Legacy.Support.ndviUint16 (8000 : ℝ) 9000 := by
  have key : ∀ n r : ℝ, n < r → n + r ≤ 65535 →
      Legacy.Support.ndviUint16 n r = (65536 + n - r) / (n + r) := by
    intro n r h1 h2
    have h3 : n + r < (65536.0 : ℝ) := by norm_num; linarith
    rw [ndviUint16_real]
    simp only [h1, h3, ↓reduceIte]
    norm_num
  refine ⟨fun n r h0 h1 h2 => ⟨key n r h1 h2, ?_⟩, ?_, ?_, ?_⟩
  · rw [key n r h1 h2, one_lt_div (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [key 8000 9000 (by norm_num) (by norm_num)]; norm_num
  · rw [ndvi_real]; norm_num
  · rw [key 8000 9000 (by norm_num) (by norm_num)]; norm_num

/-! ## `support.aspect_sector_masks` (kernel `northSector`, with `southSector`) -/

/-- Bridge 1. -/
@[eemt_bridge] theorem northSector_real' (a : ℝ) :
    northSector a = if 315.0 ≤ a then 1.0 else if a ≤ 45.0 then 1.0 else 0.0 := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem northSector_real (a : ℝ) :
    northSector a = if 315 ≤ a then 1 else if a ≤ 45 then 1 else 0 := by
  rw [northSector_real']; norm_num

/-- Bridge 1 (companion kernel). -/
@[eemt_bridge] theorem southSector_real' (a : ℝ) :
    southSector a = if 135.0 ≤ a then (if a ≤ 225.0 then 1.0 else 0.0) else 0.0 := rfl

/-- Bridge 2 (companion kernel). -/
@[eemt_bridge] theorem southSector_real (a : ℝ) :
    southSector a = if 135 ≤ a then (if a ≤ 225 then 1 else 0) else 0 := by
  rw [southSector_real']; norm_num

@[eemt_helper] theorem northSector_eq_one_iff (a : ℝ) : northSector a = 1 ↔ 315 ≤ a ∨ a ≤ 45 := by
  rw [northSector_real]; split_ifs with h1 h2 <;> simp_all

@[eemt_helper] theorem southSector_eq_one_iff (a : ℝ) : southSector a = 1 ↔ 135 ≤ a ∧ a ≤ 225 := by
  rw [southSector_real]; split_ifs with h1 h2 <;> simp_all

/-- W: on `[0, 360)` the two sectors are disjoint and each spans 90 degrees (Lebesgue measure):
north is `[0, 45] ∪ [315, 360)`, a closed 90-degree arc through 0, south is `[135, 225]`. -/
theorem aspectSectors_wellDefined :
    (∀ a : ℝ, ¬ (northSector a = 1 ∧ southSector a = 1)) ∧
      MeasureTheory.volume {a ∈ Ico (0 : ℝ) 360 | northSector a = 1} = ENNReal.ofReal 90 ∧
      MeasureTheory.volume {a ∈ Ico (0 : ℝ) 360 | southSector a = 1} = ENNReal.ofReal 90 := by
  refine ⟨fun a ⟨hn, hs⟩ => ?_, ?_, ?_⟩
  · rw [northSector_eq_one_iff] at hn
    rw [southSector_eq_one_iff] at hs
    rcases hn with h | h <;> linarith [hs.1, hs.2]
  · have e : {a ∈ Ico (0 : ℝ) 360 | northSector a = 1} = Icc 0 45 ∪ Ico 315 360 := by
      ext a
      simp only [mem_ofPred_eq, mem_Ico, mem_union, mem_Icc, northSector_eq_one_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, h | h⟩
        · exact Or.inr ⟨h, h1⟩
        · exact Or.inl ⟨h0, h⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨⟨h0, by linarith⟩, Or.inr h1⟩
        · exact ⟨⟨by linarith, h1⟩, Or.inl h0⟩
    rw [e, MeasureTheory.measure_union _ measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    · norm_num
    · rw [Set.disjoint_left]
      intro a h1 h2
      simp only [mem_Icc, mem_Ico] at h1 h2
      linarith
  · have e : {a ∈ Ico (0 : ℝ) 360 | southSector a = 1} = Icc 135 225 := by
      ext a
      simp only [mem_ofPred_eq, mem_Ico, mem_Icc, southSector_eq_one_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h0, h1⟩; exact ⟨⟨by linarith, by linarith⟩, h0, h1⟩
    rw [e, Real.volume_Icc]; norm_num

/-! ## `support.daymet_monthly_cdo_monmean` (kernel `monthlyTotal`) -/

/-- Bridge 1. -/
@[eemt_bridge] theorem monthlyTotal_real' (xs : List ℝ) : monthlyTotal xs = listSum xs := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem monthlyTotal_real (xs : List ℝ) : monthlyTotal xs = xs.sum := by
  rw [monthlyTotal_real', listSum_real]

/-- Bridge for the legacy `cdo -monmean` (docs/data-sources/index.md:560-569). -/
@[eemt_bridge] theorem cdoMonmean_real (xs : List ℝ) :
    Legacy.Support.cdoMonmean xs = xs.sum / xs.length := by
  show xs.foldl (· + ·) 0.0 / xs.foldl (fun c _ => c + 1.0) 0.0 = _
  rw [← listSum_real', ← listCount_real', listSum_real, listCount_real]

/-- X: the monthly total is `D_m` times the monthly mean, so for a month of `D_m ≥ 2`
non-negative daily values the documented `cdo -monmean` product equals the total only when the
month is dry. -/
@[eemt_divergence] theorem monthlyTotal_vs_monmean (xs : List ℝ) :
    (xs ≠ [] → monthlyTotal xs = xs.length * Legacy.Support.cdoMonmean xs) ∧
      (2 ≤ xs.length → (∀ x ∈ xs, 0 ≤ x) →
        (Legacy.Support.cdoMonmean xs = monthlyTotal xs ↔ ∀ x ∈ xs, x = 0)) := by
  rw [monthlyTotal_real, cdoMonmean_real]
  constructor
  · intro hne
    have : (xs.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hne).ne'
    field_simp
  · intro h2 h0
    have hn : (2 : ℝ) ≤ xs.length := by exact_mod_cast h2
    constructor
    · intro heq
      have hs : xs.sum = 0 := by
        rw [div_eq_iff (by linarith)] at heq
        have : xs.sum * (xs.length - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · linarith
      exact list_eq_zero_of_sum_eq_zero xs h0 hs
    · intro hz
      have : xs.sum = 0 := List.sum_eq_zero hz
      rw [this]; simp

/-! ## Legacy form of `support.examples_pseudo_hargreaves_pet` (docs/examples/index.md:400-424) -/

/-- Unfolding of the legacy `np.maximum(0, x)` (helper: the row support.examples_pseudo_hargreaves_pet
has no ported kernel, so this is not a counted bridge). -/
@[eemt_helper] theorem examplesMax0_real (x : ℝ) :
    Legacy.Support.max0 x = if (0.0 : ℝ) < x then x else 0.0 := rfl

/-- Unfolding of the legacy Lieth line (docs/examples/index.md:413-415); helper, as above. -/
@[eemt_helper] theorem examplesNpp_real (T : ℝ) :
    Legacy.Support.examplesNpp T =
      if (0.0 : ℝ) < T - 273.15 then
        3000.0 * (1.0 / (1.0 - Real.exp (1.315 - 0.119 * (T - 273.15)))) else 0.0 := rfl

@[eemt_helper] theorem examples_tc_nonpos {T : ℝ} (hT : T < 273.15) :
    ¬ ((0.0 : ℝ) < T - 273.15) := by
  norm_num; linarith

@[eemt_helper] theorem examplesMax0_tc {T : ℝ} (hT : T < 273.15) :
    Legacy.Support.max0 (Legacy.Support.examplesTempC T) = 0 := by
  show Legacy.Support.max0 (T - 273.15) = 0
  rw [examplesMax0_real]
  simp only [examples_tc_nonpos hT, ↓reduceIte]
  norm_num

@[eemt_helper] theorem examplesPet_zero {T : ℝ} (hT : T < 273.15) :
    Legacy.Support.examplesPet T = 0 := by
  show 0.0023 * (Legacy.Support.examplesTempC T + 17.8) *
    Real.sqrt (Legacy.Support.max0 (Legacy.Support.examplesTempC T)) * 58.93 = 0
  rw [examplesMax0_tc hT, Real.sqrt_zero, mul_zero, zero_mul]

@[eemt_helper] theorem examplesNpp_zero {T : ℝ} (hT : T < 273.15) :
    Legacy.Support.examplesNpp T = 0 := by
  rw [examplesNpp_real]
  simp only [examples_tc_nonpos hT, ↓reduceIte]
  norm_num

/-- X: as written, the example subtracts 273.15 from Daymet temperatures that are already °C.
For every input below 273.15 (every Daymet value) the PET term, the Lieth branch, the `E_PPT`
temperature factor and hence the example's EEMT are all 0, whatever the precipitation. -/
@[eemt_divergence] theorem examplesEemt_identically_zero {T P : ℝ} (hT : T < 273.15) :
    Legacy.Support.examplesPet T = 0 ∧ Legacy.Support.examplesNpp T = 0 ∧
      Legacy.Support.examplesEemt T P = 0 := by
  refine ⟨examplesPet_zero hT, examplesNpp_zero hT, ?_⟩
  show (Legacy.Support.examplesNpp T / 1000.0 * 22000000.0 / (365.0 * 24.0 * 3600.0) +
      Legacy.Support.max0 (P - Legacy.Support.examplesPet T) / 1000.0 * 4180.0 *
        Legacy.Support.max0 (Legacy.Support.examplesTempC T) / (365.0 * 24.0 * 3600.0)) *
      365.0 * 24.0 * 3600.0 / 1000000.0 = 0
  rw [examplesNpp_zero hT, examplesMax0_tc hT]
  simp

end EEMT.Support
