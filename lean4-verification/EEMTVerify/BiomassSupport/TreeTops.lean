-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
/-!
# Tree-top detection: plateau ties (`biomass.treetop_local_maxima`)

The notebook (notebooks/energetics.ipynb cell 11 lines 16-29) detects a tree top at pixel `p` when
`maximum_filter(chm_smooth, size = w)[p] == chm_smooth[p]`, i.e. when no pixel of the window around
`p` is higher. Ties are not broken. This module states the rule for an arbitrary window (a set of
pixels containing `p`; the notebook's square `w × w` windows are one instance) on the infinite
grid `ℤ × ℤ`, and proves that every pixel of a flat plateau is detected (SDR-060 A: one detection
per connected plateau, or a strict maximum).

There is no `EEMTKernel` kernel for this row: an image filter is tested on fixtures (a constant
plateau, a single peak, a peak on the 4-pixel border), not by reference vectors.
-/
namespace EEMT.Biomass

/-- The notebook's detection rule: `p` is a top when no pixel of its window is higher. -/
def isWindowMax (C : ℤ × ℤ → ℝ) (W : ℤ × ℤ → Set (ℤ × ℤ)) (p : ℤ × ℤ) : Prop :=
  ∀ q ∈ W p, C q ≤ C p

/-- X (plateau ties): if the smoothed height is constant `h` on a set `P` of pixels and no pixel
within the window of any pixel of `P` exceeds `h`, then every pixel of `P` is detected: a plateau
of `k` pixels yields `k` detections, not one. -/
@[eemt_divergence] theorem plateau_all_detected (C : ℤ × ℤ → ℝ) (W : ℤ × ℤ → Set (ℤ × ℤ))
    (P : Set (ℤ × ℤ)) (h : ℝ) (hP : ∀ p ∈ P, C p = h) (hW : ∀ p ∈ P, ∀ q ∈ W p, C q ≤ h) :
    ∀ p ∈ P, isWindowMax C W p := by
  intro p hp q hq
  rw [hP p hp]
  exact hW p hp q hq

/-- The first two rows of the published census (CyVerse `gordongulch_tree_census_05m.csv`) are
adjacent pixels at the same height 3.092 m: a two-pixel plateau, zero elsewhere. -/
noncomputable def plateauWitness : ℤ × ℤ → ℝ := fun q =>
  if q = (0, 0) ∨ q = (1, 0) then 3.092 else 0

/-- X (witness): for every window rule (in particular the notebook's), both pixels of the
two-pixel plateau at 3.092 m are detected, so one plateau gives two distinct tree tops. -/
@[eemt_divergence] theorem plateauWitness_two_tops (W : ℤ × ℤ → Set (ℤ × ℤ)) :
    isWindowMax plateauWitness W (0, 0) ∧ isWindowMax plateauWitness W (1, 0) ∧
      ((0, 0) : ℤ × ℤ) ≠ (1, 0) := by
  have hle : ∀ q, plateauWitness q ≤ 3.092 := by
    intro q; unfold plateauWitness; split_ifs <;> norm_num
  have hP : ∀ p ∈ ({(0, 0), (1, 0)} : Set (ℤ × ℤ)), plateauWitness p = 3.092 := by
    intro p hp
    have hp' : p = (0, 0) ∨ p = (1, 0) := by simpa using hp
    unfold plateauWitness
    simp only [hp', ↓reduceIte]
  have h := plateau_all_detected plateauWitness W {(0, 0), (1, 0)} 3.092 hP
    (fun _ _ q _ => hle q)
  refine ⟨h _ (by simp), h _ (by simp), by decide⟩

end EEMT.Biomass
