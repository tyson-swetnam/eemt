-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
/-!
# Tree-top detection: plateau ties (`biomass.treetop_local_maxima`)

The notebook rule (notebooks/energetics.ipynb cell 11 lines 16-35), on an `nr × nc` grid of the
smoothed CHM `C̃` (pixels `(row, col)`, zero-based):

```
for h_min, h_max, win_size in [(3,6,6), (6,10,10), (10,15,14), (15,20,18), (20,35,22)]:
    local_max = maximum_filter(chm_smooth, size=win_size) == chm_smooth
    height_mask = (chm_smooth >= h_min) & (chm_smooth < h_max)
    tree_tops |= (local_max & height_mask)
tree_tops[:4, :] = tree_tops[-4:, :] = tree_tops[:, :4] = tree_tops[:, -4:] = False
```

is modelled here concretely: the five height classes (`heightWindowMap`), the `w × w` window of
`scipy.ndimage.maximum_filter` with origin 0 (offsets `−⌊w/2⌋ … w − 1 − ⌊w/2⌋` on each axis) and
its default boundary mode `'reflect'` (`reflectIdx`), and the 4-pixel border mask. The window
contains the pixel itself, so `max_window C̃ = C̃(p)` is `∀ q ∈ window, C̃ q ≤ C̃ p`
(`isWindowMax_iff_sup'`). Ties are not broken.

Not modelled: the Gaussian smoothing (`C̃ = gaussian_filter(chm, sigma = 2)` is the input), the
replacement of -9999 by 0, Float rounding of `==`, and the reading of heights from the raw CHM.

There is no `EEMTKernel` kernel for this row: an image filter is tested on fixtures (a constant
plateau, a single peak, a peak on the 4-pixel border), not by reference vectors.
-/
namespace EEMT.Biomass

/-- `scipy.ndimage` boundary mode `'reflect'` (`d c b a | a b c d | d c b a`) on an axis of length
`n`: with `m = k mod 2n`, index `k` reads `m` if `m < n`, else `2n − 1 − m`. -/
def reflectIdx (n : ℕ) (k : ℤ) : ℤ :=
  if k % (2 * (n : ℤ)) < n then k % (2 * (n : ℤ)) else 2 * (n : ℤ) - 1 - k % (2 * (n : ℤ))

/-- Indices read along one axis of length `n` by `maximum_filter(size = w)` (origin 0) at index
`i`: offsets `−⌊w/2⌋ … w − 1 − ⌊w/2⌋`, reflected into the axis. -/
def window1 (n w : ℕ) (i : ℤ) : Finset ℤ :=
  (Finset.Icc (i - ((w / 2 : ℕ) : ℤ)) (i + ((w - 1 - w / 2 : ℕ) : ℤ))).image (reflectIdx n)

/-- The `w × w` window of pixel `p` on an `nr × nc` grid. -/
def window (nr nc w : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) := window1 nr w p.1 ×ˢ window1 nc w p.2

/-- The grid's pixels. -/
def grid (nr nc : ℕ) : Finset (ℤ × ℤ) := Finset.Ico 0 (nr : ℤ) ×ˢ Finset.Ico 0 (nc : ℤ)

/-- Outside the 4-pixel border that the notebook masks (`[:4]`, `[-4:]` on both axes). -/
def notBorder (nr nc : ℕ) (p : ℤ × ℤ) : Prop :=
  4 ≤ p.1 ∧ p.1 + 4 < nr ∧ 4 ≤ p.2 ∧ p.2 + 4 < nc

/-- The notebook's `height_window_map`: `(h_min, h_max, win_size)`, heights in m, windows in px. -/
noncomputable def heightWindowMap : List (ℝ × ℝ × ℕ) :=
  [(3, 6, 6), (6, 10, 10), (10, 15, 14), (15, 20, 18), (20, 35, 22)]

/-- The notebook's detection rule at pixel `p`: outside the border, and for some height class,
`h_min ≤ C̃ p < h_max` and no pixel of the class's window is higher than `p`. -/
def isTreeTop (nr nc : ℕ) (C : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : Prop :=
  notBorder nr nc p ∧ ∃ c ∈ heightWindowMap, c.1 ≤ C p ∧ C p < c.2.1 ∧
    ∀ q ∈ window nr nc c.2.2 p, C q ≤ C p

open Classical in
/-- The set of detected tree tops (`np.where(tree_tops)`). -/
noncomputable def treeTops (nr nc : ℕ) (C : ℤ × ℤ → ℝ) : Finset (ℤ × ℤ) :=
  (grid nr nc).filter (isTreeTop nr nc C)

@[eemt_helper] theorem reflectIdx_of_mem {n : ℕ} {i : ℤ} (h0 : 0 ≤ i) (h1 : i < n) :
    reflectIdx n i = i := by
  have hm : i % (2 * (n : ℤ)) = i := Int.emod_eq_of_lt h0 (by omega)
  simp only [reflectIdx, hm, h1, ↓reduceIte]

@[eemt_helper] theorem self_mem_window1 {n w : ℕ} {i : ℤ} (h0 : 0 ≤ i) (h1 : i < n) :
    i ∈ window1 n w i := by
  refine Finset.mem_image.mpr ⟨i, ?_, reflectIdx_of_mem h0 h1⟩
  rw [Finset.mem_Icc]; omega

/-- A grid pixel lies in its own window, so the notebook's `maximum_filter(C̃) == C̃` at `p` is
`∀ q ∈ window, C̃ q ≤ C̃ p`. -/
@[eemt_helper] theorem isWindowMax_iff_sup' {nr nc w : ℕ} (C : ℤ × ℤ → ℝ) {p : ℤ × ℤ}
    (hp : p ∈ grid nr nc) :
    (∀ q ∈ window nr nc w p, C q ≤ C p) ↔
      (window nr nc w p).sup' ⟨p, by
        simp only [grid, Finset.mem_product, Finset.mem_Ico] at hp
        exact Finset.mem_product.mpr ⟨self_mem_window1 hp.1.1 hp.1.2,
          self_mem_window1 hp.2.1 hp.2.2⟩⟩ C = C p := by
  have hmem : p ∈ window nr nc w p := by
    simp only [grid, Finset.mem_product, Finset.mem_Ico] at hp
    exact Finset.mem_product.mpr ⟨self_mem_window1 hp.1.1 hp.1.2, self_mem_window1 hp.2.1 hp.2.2⟩
  constructor
  · intro h
    exact le_antisymm (Finset.sup'_le _ _ h) (Finset.le_sup' C hmem)
  · intro h q hq
    rw [← h]
    exact Finset.le_sup' C hq

@[eemt_helper] theorem notBorder_mem_grid {nr nc : ℕ} {p : ℤ × ℤ} (h : notBorder nr nc p) :
    p ∈ grid nr nc := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [grid, Finset.mem_product, Finset.mem_Ico]
  omega

@[eemt_helper] theorem heightWindowMap_lo {c : ℝ × ℝ × ℕ} (hc : c ∈ heightWindowMap) :
    3 ≤ c.1 := by
  simp only [heightWindowMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h <;> subst h <;> norm_num

/-- Every height in `[3, 35)` falls in one of the five classes. -/
@[eemt_helper] theorem heightWindowMap_cover {h : ℝ} (h3 : 3 ≤ h) (h35 : h < 35) :
    ∃ c ∈ heightWindowMap, c.1 ≤ h ∧ h < c.2.1 := by
  simp only [heightWindowMap, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  rcases lt_or_ge h 6 with a | a
  · exact Or.inl ⟨h3, a⟩
  rcases lt_or_ge h 10 with b | b
  · exact Or.inr (Or.inl ⟨a, b⟩)
  rcases lt_or_ge h 15 with c | c
  · exact Or.inr (Or.inr (Or.inl ⟨b, c⟩))
  rcases lt_or_ge h 20 with d | d
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, h35⟩)))

/-- X (plateau ties, notebook rule on a finite grid): let `C̃` be constant `h` on a block `B` of
pixels outside the 4-pixel border, with `h` in the height class `(h_min, h_max, w)`, and let no
pixel in the `w × w` window of any pixel of `B` exceed `h`. Then every pixel of `B` is a detected
tree top: `B ⊆ treeTops` and the detections in `B` number `|B| = k`, not one. -/
@[eemt_divergence] theorem treeTops_plateau_block (nr nc : ℕ) (C : ℤ × ℤ → ℝ)
    (B : Finset (ℤ × ℤ)) (h hmin hmax : ℝ) (w : ℕ) (hc : (hmin, hmax, w) ∈ heightWindowMap)
    (hlo : hmin ≤ h) (hhi : h < hmax) (hB : ∀ p ∈ B, notBorder nr nc p)
    (hC : ∀ p ∈ B, C p = h) (hW : ∀ p ∈ B, ∀ q ∈ window nr nc w p, C q ≤ h) :
    B ⊆ treeTops nr nc C ∧ ((treeTops nr nc C).filter (· ∈ B)).card = B.card := by
  have hsub : B ⊆ treeTops nr nc C := by
    intro p hp
    simp only [treeTops, Finset.mem_filter]
    refine ⟨notBorder_mem_grid (hB p hp), hB p hp, (hmin, hmax, w), hc, ?_, ?_, ?_⟩
    · rw [hC p hp]; exact hlo
    · rw [hC p hp]; exact hhi
    · intro q hq; rw [hC p hp]; exact hW p hp q hq
  refine ⟨hsub, ?_⟩
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

/-- X (isolated plateau, exact count): if `C̃ = h` on a block `B` outside the border with
`3 ≤ h < 35`, and `C̃ < 3` everywhere else, the detections are exactly `B`, so `|treeTops| = |B|`:
a flat crown of `k` pixels gives `k` trees. -/
@[eemt_divergence] theorem treeTops_isolated_plateau (nr nc : ℕ) (C : ℤ × ℤ → ℝ)
    (B : Finset (ℤ × ℤ)) (h : ℝ) (h3 : 3 ≤ h) (h35 : h < 35) (hB : ∀ p ∈ B, notBorder nr nc p)
    (hC : ∀ p ∈ B, C p = h) (hout : ∀ q, q ∉ B → C q < 3) :
    treeTops nr nc C = B ∧ (treeTops nr nc C).card = B.card := by
  have hle : ∀ q, C q ≤ h := by
    intro q
    by_cases hq : q ∈ B
    · exact (hC q hq).le
    · linarith [hout q hq]
  have heq : treeTops nr nc C = B := by
    ext p
    simp only [treeTops, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, c, hc, hlo, _, _⟩
      by_contra hp
      have := heightWindowMap_lo hc
      linarith [hout p hp]
    · intro hp
      obtain ⟨c, hc, hlo, hhi⟩ := heightWindowMap_cover h3 h35
      refine ⟨notBorder_mem_grid (hB p hp), hB p hp, c, hc, ?_, ?_, ?_⟩
      · rw [hC p hp]; exact hlo
      · rw [hC p hp]; exact hhi
      · intro q _; rw [hC p hp]; exact hle q
  exact ⟨heq, by rw [heq]⟩

/-- The first two rows of the published census (CyVerse `gordongulch_tree_census_05m.csv`) are
adjacent pixels at the same height 3.092 m. Placed on a 32 × 32 grid, zero elsewhere. -/
noncomputable def plateauWitness : ℤ × ℤ → ℝ := fun q =>
  if q = (10, 10) ∨ q = (11, 10) then 3.092 else 0

/-- X (witness): on the 32 × 32 grid the notebook rule detects exactly the two plateau pixels, so
one two-pixel plateau at 3.092 m gives two tree tops. -/
@[eemt_divergence] theorem plateauWitness_two_tops :
    treeTops 32 32 plateauWitness = {(10, 10), (11, 10)} ∧
      (treeTops 32 32 plateauWitness).card = 2 := by
  have hB : ∀ p ∈ ({(10, 10), (11, 10)} : Finset (ℤ × ℤ)), notBorder 32 32 p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> (simp only [notBorder]; norm_num)
  have hC : ∀ p ∈ ({(10, 10), (11, 10)} : Finset (ℤ × ℤ)), plateauWitness p = 3.092 := by
    intro p hp
    have hp' : p = (10, 10) ∨ p = (11, 10) := by simpa using hp
    simp only [plateauWitness, hp', ↓reduceIte]
  have hout : ∀ q, q ∉ ({(10, 10), (11, 10)} : Finset (ℤ × ℤ)) → plateauWitness q < 3 := by
    intro q hq
    have hq' : ¬ (q = (10, 10) ∨ q = (11, 10)) := by simpa using hq
    simp only [plateauWitness, hq', ↓reduceIte]; norm_num
  obtain ⟨h1, h2⟩ := treeTops_isolated_plateau 32 32 plateauWitness _ 3.092 (by norm_num)
    (by norm_num) hB hC hout
  exact ⟨h1, by rw [h2]; decide⟩

end EEMT.Biomass
