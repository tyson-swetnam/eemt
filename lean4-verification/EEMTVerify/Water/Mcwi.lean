-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Peff
/-!
# MCWI weight, redistributed flux and the related documentation forms

Rows `water.mcwi_alpha`, `water.redistributed_flux`, `water.mcwi_docs_scaled`,
`water.redistribution_minmax`, `water.flow_routing_docs`, `water.twi_taudem_opentopo`
(SDR-011 A, SDR-016 A, SDR-024 A). Lists of cells are `List ℝ`; sums over a catchment of `N`
cells are also stated over `Fin N`.

Float/ℝ differences: the mean of an empty list is `0/0` (`NaN` in Float, `0` over ℝ); the
kernels are only evaluated on non-empty lists. The Float list sum is a right fold, so it can
differ from numpy's pairwise sum by rounding (vector tolerance, not a theorem).
-/
namespace EEMT
open Real

/-! ## `water.mcwi_alpha` -/

@[eemt_helper] theorem mcwiMean_ne_zero_imp {l : List ℝ} (h : mcwiMean l ≠ 0) :
    l.sum ≠ 0 ∧ (l.length : ℝ) ≠ 0 := by
  rw [mcwiMean_real] at h
  refine ⟨fun h0 => h (by rw [h0, zero_div]), fun h0 => h (by rw [h0, div_zero])⟩

/-- W (canonical clamped kernel, SDR-011 A): if some `λ_j > 0`, the mean of the clamped values
`m = mean_j max(0, λ_j)` is positive, so every weight of `mcwiAlpha` is a true division:
`α_i · m = max(0, λ_i)`. If every `λ_j ≤ 0` that mean is `0` (outside the domain; Float `0/0`). -/
theorem mcwiAlpha_wellDefined {l : List ℝ} :
    ((∃ x ∈ l, 0 < x) → 0 < mcwiMean (l.map fun x => max 0 x) ∧
        (mcwiAlpha l).map (· * mcwiMean (l.map fun x => max 0 x)) = l.map fun x => max 0 x) ∧
      ((∀ x ∈ l, x ≤ 0) → mcwiMean (l.map fun x => max 0 x) = 0) := by
  refine ⟨fun hex => ?_, fun hle => ?_⟩
  · obtain ⟨x0, hx0, hx0p⟩ := hex
    set l' := l.map fun x => max 0 x with hl'
    have hnn : ∀ y ∈ l', 0 ≤ y := by
      intro y hy; rw [hl', List.mem_map] at hy; obtain ⟨x, _, rfl⟩ := hy; exact le_max_left _ _
    have hmem : max 0 x0 ∈ l' := List.mem_map_of_mem hx0
    have hsum : 0 < l'.sum := lt_of_lt_of_le (by rw [max_eq_right hx0p.le]; exact hx0p)
      (List.single_le_sum hnn _ hmem)
    have hn : (0 : ℝ) < l'.length := by
      rw [hl', List.length_map]; exact_mod_cast List.length_pos_of_ne_nil (List.ne_nil_of_mem hx0)
    have hm : 0 < mcwiMean l' := by rw [mcwiMean_real]; positivity
    refine ⟨hm, ?_⟩
    rw [mcwiAlpha_real, ← hl', mcwiAlphaEq9_real', List.map_map]
    conv_rhs => rw [← List.map_id l']
    exact List.map_congr_left fun x _ => div_mul_cancel₀ x hm.ne'
  · have h0 : (l.map fun x => max 0 x) = l.map fun _ => (0 : ℝ) :=
      List.map_congr_left fun x hx => max_eq_left (hle x hx)
    rw [mcwiMean_real, h0]
    simp

/-- B (VZJ Eq. 9): `Σ α_i = N` for the mean normalisation (`mean ≠ 0`). -/
theorem mcwiAlphaEq9_sum {l : List ℝ} (hm : mcwiMean l ≠ 0) :
    (mcwiAlphaEq9 l).sum = l.length := by
  obtain ⟨hs, hn⟩ := mcwiMean_ne_zero_imp hm
  rw [mcwiAlphaEq9_real]
  simp_rw [div_eq_mul_inv]
  rw [List.sum_map_mul_right, List.map_id']
  field_simp

/-- B: if every `λ_j > 0` then `0 < α_i ≤ N`. -/
theorem mcwiAlphaEq9_mem_bounds {l : List ℝ} (hpos : ∀ x ∈ l, 0 < x) :
    ∀ y ∈ mcwiAlphaEq9 l, 0 < y ∧ y ≤ l.length := by
  intro y hy
  rw [mcwiAlphaEq9_real, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hne : l ≠ [] := List.ne_nil_of_mem hx
  have hs : 0 < l.sum := List.sum_pos l hpos hne
  have hl : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hne
  have hxs : x ≤ l.sum := List.single_le_sum (fun y hy => (hpos y hy).le) x hx
  have hx0 := hpos x hx
  rw [div_div_eq_mul_div]
  constructor
  · positivity
  · rw [div_le_iff₀ hs]; nlinarith

/-- L: on a constant field (`c ≠ 0`) every weight is 1. -/
theorem mcwiAlphaEq9_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ≠ 0) :
    mcwiAlphaEq9 (List.replicate n c) = List.replicate n 1 := by
  rw [mcwiAlphaEq9_real, List.map_replicate, List.sum_replicate, List.length_replicate,
    nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 1
  field_simp

/-- U: scale invariant: `α(c λ) = α(λ)` for `c ≠ 0`. -/
theorem mcwiAlphaEq9_scale {l : List ℝ} {c : ℝ} (hc : c ≠ 0) :
    mcwiAlphaEq9 (l.map (c * ·)) = mcwiAlphaEq9 l := by
  rw [mcwiAlphaEq9_real, mcwiAlphaEq9_real, List.map_map, List.length_map,
    List.sum_map_mul_left, List.map_id']
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  by_cases hs : l.sum = 0
  · simp [hs]
  by_cases hn : (l.length : ℝ) = 0
  · simp [hn]
  field_simp

/-- U: not shift invariant: the mean shifts with `λ ↦ λ + k`, and each weight moves towards 1:
`α'_i − 1 = (λ_i − λ̄)/(λ̄ + k)`, so `|α'_i − 1| < |α_i − 1|` for `λ̄ > 0`, `k > 0`, `λ_i ≠ λ̄`. -/
theorem mcwiAlphaEq9_shift {l : List ℝ} (hl : l ≠ []) (k : ℝ) :
    mcwiMean (l.map (· + k)) = mcwiMean l + k ∧
      ∀ x : ℝ, 0 < mcwiMean l → 0 < k → x ≠ mcwiMean l →
        (x + k) / (mcwiMean l + k) - 1 = (x - mcwiMean l) / (mcwiMean l + k) ∧
        |(x + k) / (mcwiMean l + k) - 1| < |x / mcwiMean l - 1| := by
  have hn : (l.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hl).ne'
  refine ⟨?_, fun x hm hk hx => ?_⟩
  · rw [mcwiMean_real, mcwiMean_real, List.length_map, List.sum_map_add, List.map_id',
      List.map_const', List.sum_replicate, nsmul_eq_mul]
    field_simp
  · set m := mcwiMean l
    have hmk : 0 < m + k := by linarith
    have e1 : (x + k) / (m + k) - 1 = (x - m) / (m + k) := by field_simp; ring
    have e2 : x / m - 1 = (x - m) / m := by field_simp
    refine ⟨e1, ?_⟩
    rw [e1, e2, abs_div, abs_div, abs_of_pos hmk, abs_of_pos hm]
    have hxm : 0 < |x - m| := abs_pos.mpr (sub_ne_zero.mpr hx)
    exact div_lt_div_of_pos_left hxm hm (by linarith)

/-- X: median normalisation (legacy Python) sums to `N · mean / median`, which is `N` iff
`mean = median`. -/
@[eemt_divergence] theorem mcwiMedian_sum {l : List ℝ} (hl : l ≠ []) {med : ℝ} (hmed : med ≠ 0) :
    (l.map fun x => Legacy.Python.mcwiAlphaMedian x med).sum = l.length * mcwiMean l / med ∧
      ((l.map fun x => Legacy.Python.mcwiAlphaMedian x med).sum = l.length ↔ mcwiMean l = med) := by
  have hn : (l.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hl).ne'
  have e : (l.map fun x => Legacy.Python.mcwiAlphaMedian x med).sum = l.length * mcwiMean l / med := by
    simp only [Legacy.Python.mcwiAlphaMedian_real, ite_eq_right hmed, mcwiMean_real]
    simp_rw [div_eq_mul_inv]
    rw [List.sum_map_mul_right, List.map_id']
    field_simp
  refine ⟨e, ?_⟩
  rw [e, div_eq_iff hmed]
  constructor
  · intro h; exact mul_left_cancel₀ hn h
  · intro h; rw [h]

/-- X witness: `λ = [1, 1, 4]`: the mean weights `[1/2, 1/2, 2]` sum to 3 = N; the median weights
(median 1) are `[1, 1, 4]` and sum to 6. -/
@[eemt_divergence] theorem mcwiMedian_witness :
    mcwiAlphaEq9 ([1, 1, 4] : List ℝ) = [1 / 2, 1 / 2, 2] ∧
      ([1, 1, 4] : List ℝ).map (fun x => Legacy.Python.mcwiAlphaMedian x 1) = [1, 1, 4] ∧
      (([1, 1, 4] : List ℝ).map (fun x => Legacy.Python.mcwiAlphaMedian x 1)).sum = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mcwiAlphaEq9_real]; norm_num
  · simp only [Legacy.Python.mcwiAlphaMedian_real]; norm_num
  · simp only [Legacy.Python.mcwiAlphaMedian_real]; norm_num

/-- X (legacy shell): r.mapcalc `median(twi)` is `twi`, so `a_i = twi/twi = 1` wherever
`twi ≠ 0`, and `F = a_i P_eff = P_eff`: no redistribution at all. -/
@[eemt_divergence] theorem mcwiReemt_one {x P : ℝ} (hx : x ≠ 0) :
    Legacy.Reemt.mcwiAlpha x = 1 ∧ redistributedFlux (Legacy.Reemt.mcwiAlpha x) P = P := by
  have h : Legacy.Reemt.mcwiAlpha x = 1 := by rw [Legacy.Reemt.mcwiAlpha_real']; exact div_self hx
  exact ⟨h, by rw [h, redistributedFlux_real']; ring⟩

/-- B (SDR-011 A rule for `λ ≤ 0`, the canonical kernel): if some `λ_j > 0`, the clamped weights
`max(0, λ_i) / mean max(0, λ)` are `≥ 0` and sum to `N`; with every `λ_j > 0` they are the Eq. 9
weights. -/
theorem mcwiAlpha_clamped {l : List ℝ} (hex : ∃ x ∈ l, 0 < x) :
    (∀ y ∈ mcwiAlpha l, 0 ≤ y) ∧ (mcwiAlpha l).sum = l.length ∧
      ((∀ x ∈ l, 0 < x) → mcwiAlpha l = mcwiAlphaEq9 l) := by
  obtain ⟨x0, hx0, hx0p⟩ := hex
  set l' := l.map fun x => max 0 x with hl'
  have hnn : ∀ y ∈ l', 0 ≤ y := by
    intro y hy; rw [hl', List.mem_map] at hy; obtain ⟨x, _, rfl⟩ := hy; exact le_max_left _ _
  have hmem : max 0 x0 ∈ l' := List.mem_map_of_mem hx0
  have hsum : 0 < l'.sum := lt_of_lt_of_le (by rw [max_eq_right hx0p.le]; exact hx0p)
    (List.single_le_sum hnn _ hmem)
  have hne : l ≠ [] := List.ne_nil_of_mem hx0
  have hlen : l'.length = l.length := List.length_map _
  have hn : (0 : ℝ) < l'.length := by
    rw [hlen]; exact_mod_cast List.length_pos_of_ne_nil hne
  have hmean : mcwiMean l' ≠ 0 := by rw [mcwiMean_real]; positivity
  refine ⟨?_, ?_, fun hpos => ?_⟩
  · intro y hy
    rw [mcwiAlpha_real, ← hl', mcwiAlphaEq9_real, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact div_nonneg (hnn x hx) (by positivity)
  · rw [mcwiAlpha_real, ← hl', mcwiAlphaEq9_sum hmean, hlen]
  · rw [mcwiAlpha_real]
    congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx => max_eq_right (hpos x hx).le

/-! ## `water.redistributed_flux` -/

/-- B: `α ≥ 0`, `P ≥ 0` give `F ≥ 0`. -/
theorem redistributedFlux_nonneg {a P : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P) :
    0 ≤ redistributedFlux a P := by
  rw [redistributedFlux_real']; positivity

/-- B (exact conservation statement): with `Σ α_i = N`,
`Σ F_i = Σ P_i + Σ (α_i − 1)(P_i − P̄)`; for uniform `P` the sum is `Σ P_i`. -/
theorem redistributedFlux_conservation {N : ℕ} (hN : 0 < N) (a p : Fin N → ℝ)
    (ha : ∑ i, a i = N) :
    ∑ i, redistributedFlux (a i) (p i) = ∑ i, p i + ∑ i, (a i - 1) * (p i - (∑ j, p j) / N) ∧
      ((∀ i, p i = p ⟨0, hN⟩) → ∑ i, redistributedFlux (a i) (p i) = ∑ i, p i) := by
  have h := Water.sum_mul_eq_sum_add_cov hN a p ha
  simp only [redistributedFlux_real']
  refine ⟨h, fun hc => ?_⟩
  have : ∀ i, (a i - 1) * (p i - (∑ j, p j) / N) = (a i - 1) * 0 := by
    intro i
    congr 1
    have hs : ∑ j, p j = N * p ⟨0, hN⟩ := by
      rw [Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hs, hc i]; field_simp; ring
  rw [h, Finset.sum_congr rfl (fun i _ => this i)]; simp

/-- X: conservation fails in general: `α = [1/2, 1/2, 2]` (sums to 3), `P = [5, 10, 15]`:
`Σ F = 37.5` against `Σ P = 30`. -/
theorem redistributedFlux_counterexample :
    (∑ i : Fin 3, ![(1 / 2 : ℝ), 1 / 2, 2] i) = 3 ∧
      (∑ i : Fin 3, redistributedFlux (![(1 / 2 : ℝ), 1 / 2, 2] i) (![(5 : ℝ), 10, 15] i)) =
        75 / 2 ∧ (∑ i : Fin 3, ![(5 : ℝ), 10, 15] i) = 30 := by
  simp only [redistributedFlux_real', Fin.sum_univ_three]
  norm_num

/-- E: the legacy guard `if(prcp > 0, a_i P_eff, 0)` (reemt.sh:197) is redundant on canonical
inputs: whenever `P = 0` forces `P_eff = 0` (true for `water.peff_budyko`), the guarded and
unguarded products agree for every `α` and `P ≥ 0`. -/
@[eemt_divergence] theorem fGuarded_redundant {P a peff : ℝ} (hP : 0 ≤ P)
    (h0 : P = 0 → peff = 0) : Legacy.Reemt.fGuarded P a peff = redistributedFlux a peff := by
  rw [Legacy.Reemt.fGuarded_real, redistributedFlux_real']
  split_ifs with h
  · rfl
  · rw [h0 (le_antisymm (not_lt.mp h) hP)]; ring

theorem fGuarded_peffBudyko {P E a : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    Legacy.Reemt.fGuarded P a (peffBudyko P E) = redistributedFlux a (peffBudyko P E) :=
  fGuarded_redundant hP fun h => by
    subst h; rw [peffBudyko_real]; exact (peffBudykoW_limits le_rfl hE (by norm_num)).2

/-! ## `water.mcwi_docs_scaled` (docs only) -/

/-- B: the docs' conservation law: `Σ_i λ_i P̄ / λ̄ = Σ_i P_i` for lists of equal length with
`λ̄ ≠ 0`. -/
theorem mcwiDocs_sum {lam P : List ℝ} (hlen : lam.length = P.length) (hm : mcwiMean lam ≠ 0) :
    (lam.map fun x => mcwiDocs x (mcwiMean P) (mcwiMean lam)).sum = P.sum := by
  obtain ⟨hs, hn⟩ := mcwiMean_ne_zero_imp hm
  simp only [mcwiDocs_real', mcwiMean_real]
  rw [List.sum_map_mul_right, List.map_id', hlen] at *
  rw [hlen] at hn
  field_simp

/-- E: the docs quantity is the paper's weight times the mean precipitation. -/
theorem mcwiDocs_eq_alpha (lam : List ℝ) (pbar : ℝ) :
    lam.map (fun x => mcwiDocs x pbar (mcwiMean lam)) = (mcwiAlphaEq9 lam).map (· * pbar) := by
  rw [mcwiAlphaEq9_real', List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, mcwiDocs_real']
  ring

/-- M: strictly increasing in the cell value for fixed positive means (the means are treated as
independent of the cell, which they are not; caveat recorded). -/
theorem mcwiDocs_strictMono {pbar lbar : ℝ} (hp : 0 < pbar) (hl : 0 < lbar) :
    StrictMono fun x : ℝ => mcwiDocs x pbar lbar := by
  intro a b h
  simp only [mcwiDocs_real']
  exact mul_lt_mul_of_pos_right h (div_pos hp hl)

/-! ## `water.redistribution_minmax` (docs only) -/

/-- W (restated): on `m_min < m_max` the denominator is non-zero and the weights lie in
`[1 − c, 1]` for `m ∈ [m_min, m_max]`, `c ≥ 0` (the docs use `c ∈ [0, 1]`); the cell with `m = m_min` gets `1 − c`, i.e.
`0` at the default `c = 1`. On a constant field (`m_max = m_min`) the denominator is `0`. -/
theorem minmaxWeight_wellDefined {m mmin mmax c : ℝ} (hlt : mmin < mmax) (h1 : mmin ≤ m)
    (h2 : m ≤ mmax) (hc0 : 0 ≤ c) :
    mmax - mmin ≠ 0 ∧ 1 - c ≤ minmaxWeight m mmin mmax c ∧ minmaxWeight m mmin mmax c ≤ 1 ∧
      minmaxWeight mmin mmin mmax c = 1 - c := by
  have hd : 0 < mmax - mmin := by linarith
  have hq0 : 0 ≤ (m - mmin) / (mmax - mmin) := div_nonneg (by linarith) hd.le
  have hq1 : (m - mmin) / (mmax - mmin) ≤ 1 := by rw [div_le_one hd]; linarith
  refine ⟨hd.ne', ?_, ?_, ?_⟩
  · rw [minmaxWeight_real]; nlinarith
  · rw [minmaxWeight_real]; nlinarith
  · rw [minmaxWeight_real]; simp

/-- B (restated; true by construction): with the min-max weights
`w_i = minmaxWeight m_i m_min m_max c` and `Σ P_i w_i ≠ 0`, the rescaled redistribution
`R_i = P_i w_i (Σ P / Σ P w)` sums to `Σ P`. The identity holds for arbitrary weights, so it says
nothing specific about the min-max weight; it is stated on the kernel only to name the row. -/
theorem minmax_conservation {N : ℕ} (p m : Fin N → ℝ) (mmin mmax c : ℝ)
    (h : ∑ i, p i * minmaxWeight (m i) mmin mmax c ≠ 0) :
    ∑ i, p i * minmaxWeight (m i) mmin mmax c *
        ((∑ j, p j) / ∑ j, p j * minmaxWeight (m j) mmin mmax c) = ∑ i, p i := by
  rw [← Finset.sum_mul]; field_simp

/-! ## `water.flow_routing_docs` -/

/-- Positivity of a sum of real powers of positive numbers (infrastructure for the MFD rows). -/
@[eemt_helper] theorem mfdDen_pos {all : List ℝ} (hne : all ≠ []) (hpos : ∀ x ∈ all, 0 < x) (p : ℝ) :
    0 < (all.map fun x => x ^ p).sum :=
  List.sum_pos _ (by
    intro y hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    exact Real.rpow_pos_of_pos (hpos x hx) p) (by simpa using hne)

/-- W: `all` lists the drops (`> 0`) of the strictly lower neighbours. The denominator
`Σ_m s_m^p` of the kernel is non-zero iff the cell has at least one strictly lower neighbour
(`all ≠ []`); then it is positive and `f · Σ_m s_m^p = s^p` (a true division). With no lower
neighbour it is the empty sum `0` (Float `x/0`; outside the domain). -/
theorem mfdFraction_wellDefined {all : List ℝ} (hpos : ∀ x ∈ all, 0 < x) (s p : ℝ) :
    ((all.map fun x => x ^ p).sum ≠ 0 ↔ all ≠ []) ∧
      (all ≠ [] → 0 < (all.map fun x => x ^ p).sum ∧
        mfdFraction s all p * (all.map fun x => x ^ p).sum = s ^ p) := by
  refine ⟨⟨fun h hnil => h (by simp [hnil]), fun hne => (mfdDen_pos hne hpos p).ne'⟩,
    fun hne => ⟨mfdDen_pos hne hpos p, ?_⟩⟩
  rw [mfdFraction_real]; exact div_mul_cancel₀ _ (mfdDen_pos hne hpos p).ne'

/-- B: each fraction is in `(0, 1]` and the fractions of a cell sum to 1. -/
theorem mfdFraction_bounds {all : List ℝ} (hpos : ∀ x ∈ all, 0 < x) (p : ℝ) :
    (∀ s ∈ all, 0 < mfdFraction s all p ∧ mfdFraction s all p ≤ 1) ∧
      (all ≠ [] → (all.map fun s => mfdFraction s all p).sum = 1) := by
  constructor
  · intro s hs
    have hne : all ≠ [] := List.ne_nil_of_mem hs
    have hD := mfdDen_pos hne hpos p
    have hsp : 0 < s ^ p := Real.rpow_pos_of_pos (hpos s hs) p
    have hle : s ^ p ≤ (all.map fun x => x ^ p).sum :=
      List.single_le_sum (by
        intro y hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
        exact (Real.rpow_pos_of_pos (hpos x hx) p).le) _ (List.mem_map_of_mem hs)
    rw [mfdFraction_real]
    exact ⟨div_pos hsp hD, by rw [div_le_one hD]; exact hle⟩
  · intro hne
    have hD := mfdDen_pos hne hpos p
    simp only [mfdFraction_real]
    simp_rw [div_eq_mul_inv]
    rw [List.sum_map_mul_right]
    field_simp

/-- L: one lower neighbour: the fraction is 1 (MFD reduces to single-direction routing). -/
theorem mfdFraction_single {s : ℝ} (hs : 0 < s) (p : ℝ) : mfdFraction s [s] p = 1 := by
  rw [mfdFraction_real]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact div_self (Real.rpow_pos_of_pos hs p).ne'

/-- E (refutation of the D8 labels as coded): every neighbour tuple of the docs code is the
diagram's direction for its code rotated 90° clockwise (`(r, c) ↦ (c, −r)`), never the
diagram's own direction; e.g. code 64 ("N" in the diagram) is applied to the east neighbour
`(0, 1)`. -/
@[eemt_divergence] theorem d8Docs_rotated :
    (∀ e ∈ Legacy.Docs.d8Neighbors,
        ((e.1, e.2.1) : Int × Int) = ((Legacy.Docs.d8Diagram e.2.2).2,
          -(Legacy.Docs.d8Diagram e.2.2).1) ∧
        ((e.1, e.2.1) : Int × Int) ≠ Legacy.Docs.d8Diagram e.2.2) ∧
      ((0, 1, 64) : Int × Int × Nat) ∈ Legacy.Docs.d8Neighbors ∧
      Legacy.Docs.d8Diagram 64 = (-1, 0) := by
  decide

/-! ## `water.twi_taudem_opentopo` -/

/-- B: bilinear resampling is a convex combination: no new extremes. -/
theorem bilinear_bounds {fx fy l00 l10 l01 l11 : ℝ} (hx0 : 0 ≤ fx) (hx1 : fx ≤ 1) (hy0 : 0 ≤ fy)
    (hy1 : fy ≤ 1) :
    min (min l00 l10) (min l01 l11) ≤ bilinear fx fy l00 l10 l01 l11 ∧
      bilinear fx fy l00 l10 l01 l11 ≤ max (max l00 l10) (max l01 l11) := by
  set m := min (min l00 l10) (min l01 l11)
  set M := max (max l00 l10) (max l01 l11)
  have a1 : m ≤ l00 := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : m ≤ l10 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : m ≤ l01 := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : m ≤ l11 := (min_le_right _ _).trans (min_le_right _ _)
  have b1 : l00 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have b2 : l10 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have b3 : l01 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have b4 : l11 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hx' : 0 ≤ 1 - fx := by linarith
  have hy' : 0 ≤ 1 - fy := by linarith
  rw [bilinear_real]
  constructor
  · have e : (1 - fy) * ((1 - fx) * l00 + fx * l10) + fy * ((1 - fx) * l01 + fx * l11) - m =
        (1 - fy) * ((1 - fx) * (l00 - m) + fx * (l10 - m)) +
          fy * ((1 - fx) * (l01 - m) + fx * (l11 - m)) := by ring
    have : 0 ≤ (1 - fy) * ((1 - fx) * (l00 - m) + fx * (l10 - m)) +
        fy * ((1 - fx) * (l01 - m) + fx * (l11 - m)) := by
      apply add_nonneg <;> apply mul_nonneg (by assumption) <;> apply add_nonneg <;>
        apply mul_nonneg (by assumption) <;> linarith
    linarith
  · have e : M - ((1 - fy) * ((1 - fx) * l00 + fx * l10) + fy * ((1 - fx) * l01 + fx * l11)) =
        (1 - fy) * ((1 - fx) * (M - l00) + fx * (M - l10)) +
          fy * ((1 - fx) * (M - l01) + fx * (M - l11)) := by ring
    have : 0 ≤ (1 - fy) * ((1 - fx) * (M - l00) + fx * (M - l10)) +
        fy * ((1 - fx) * (M - l01) + fx * (M - l11)) := by
      apply add_nonneg <;> apply mul_nonneg (by assumption) <;> apply add_nonneg <;>
        apply mul_nonneg (by assumption) <;> linarith
    linarith

@[eemt_helper] theorem log_convex_comb {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.log a + t * Real.log b ≤ Real.log ((1 - t) * a + t * b) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)
    (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (show 1 - t + t = 1 by ring)
  simpa [smul_eq_mul] using h

/-- X: interpolating the logarithmic index gives at most the log of the interpolated ratio
(weighted AM-GM / concavity of `log`), so the warped index never exceeds the index of the
interpolated ratio. -/
theorem bilinear_log_le {fx fy q00 q10 q01 q11 : ℝ} (hx0 : 0 ≤ fx) (hx1 : fx ≤ 1) (hy0 : 0 ≤ fy)
    (hy1 : fy ≤ 1) (h00 : 0 < q00) (h10 : 0 < q10) (h01 : 0 < q01) (h11 : 0 < q11) :
    bilinear fx fy (Real.log q00) (Real.log q10) (Real.log q01) (Real.log q11) ≤
      Real.log (bilinear fx fy q00 q10 q01 q11) := by
  rw [bilinear_real, bilinear_real]
  have hu : 0 < (1 - fx) * q00 + fx * q10 := by
    rcases eq_or_lt_of_le hx1 with h | h
    · rw [h]; simp [h10]
    · have : 0 < 1 - fx := by linarith
      positivity
  have hv : 0 < (1 - fx) * q01 + fx * q11 := by
    rcases eq_or_lt_of_le hx1 with h | h
    · rw [h]; simp [h11]
    · have : 0 < 1 - fx := by linarith
      positivity
  have i1 := log_convex_comb h00 h10 hx0 hx1
  have i2 := log_convex_comb h01 h11 hx0 hx1
  have i3 := log_convex_comb hu hv hy0 hy1
  have hy' : 0 ≤ 1 - fy := by linarith
  calc (1 - fy) * ((1 - fx) * Real.log q00 + fx * Real.log q10) +
        fy * ((1 - fx) * Real.log q01 + fx * Real.log q11)
      ≤ (1 - fy) * Real.log ((1 - fx) * q00 + fx * q10) +
          fy * Real.log ((1 - fx) * q01 + fx * q11) := by
        gcongr
    _ ≤ _ := i3

end EEMT
