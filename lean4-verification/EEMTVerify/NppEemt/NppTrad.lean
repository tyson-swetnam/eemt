-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.LiethTemp
/-!
# `npp_eemt.npp_trad_annual`: masked, day-weighted Lieth NPP (SDR-002 A)

Kernel `EEMT.nppTradAnnual` over period records `(T_i, PPT_i, PET_i, d_i)`:
`Σ_i 1[PPT_i > PET_i] nppTemp T_i · d_i / 365`. The period length `d_i` is an input (SDR-015 C):
months of a 365-day year by default, days in the daily driver.

The month lengths are hypotheses where a statement needs them (`0 ≤ d_i`, `Σ d_i ≤ 365` or
`= 365`); they are the row's domain ("the month lengths of a 365-day year").

The function is NOT continuous in `PPT_i` or `PET_i`: the mask jumps by `nppTemp T_i d_i / 365`
at `PPT_i = PET_i` (`nppTradMonth_jump`).
-/
namespace EEMT
open NppEemt

/-- A period record is wet when `PET < PPT`. -/
def NppEemt.Wet (m : ℝ × ℝ × ℝ × ℝ) : Prop := m.2.2.1 < m.2.1

@[eemt_bridge] theorem nppTradMonth_real' (T ppt pet d : ℝ) :
    nppTradMonth T ppt pet d = if pet < ppt then nppTemp T * (d / 365.0) else 0.0 := rfl

@[eemt_bridge] theorem nppTradMonth_real (T ppt pet d : ℝ) :
    nppTradMonth T ppt pet d = if pet < ppt then nppTemp T * (d / 365) else 0 := by
  show (if pet < ppt then nppTemp T * (d / 365.0) else (0.0 : ℝ)) = _
  norm_num

@[eemt_bridge] theorem nppTradAnnual_real' (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    nppTradAnnual ms = sumL (ms.map fun m => nppTradMonth m.1 m.2.1 m.2.2.1 m.2.2.2) := rfl

@[eemt_bridge] theorem nppTradAnnual_real (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    nppTradAnnual ms =
      (ms.map fun m => if m.2.2.1 < m.2.1 then nppTemp m.1 * (m.2.2.2 / 365) else 0).sum := by
  rw [nppTradAnnual_real', sumL_real]
  exact sum_map_congr fun m _ => nppTradMonth_real _ _ _ _

@[eemt_bridge] theorem Legacy.nppTradNoMask_real (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    Legacy.nppTradNoMask ms =
      (ms.map fun m => if 0 < m.1 then nppTemp m.1 * (m.2.2.2 / 365) else 0).sum := by
  unfold Legacy.nppTradNoMask
  rw [sumL_real]
  apply sum_map_congr
  intro m _
  show (if (0.0 : ℝ) < m.1 then nppTemp m.1 * (m.2.2.2 / 365.0) else (0.0 : ℝ)) = _
  norm_num

/-- The canonical period term over ℝ. -/
private noncomputable def term (m : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  if m.2.2.1 < m.2.1 then nppTemp m.1 * (m.2.2.2 / 365) else 0

/-- The legacy (unmasked, guarded) period term over ℝ. -/
private noncomputable def termNoMask (m : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  if 0 < m.1 then nppTemp m.1 * (m.2.2.2 / 365) else 0

@[eemt_helper] private theorem annual_eq (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    nppTradAnnual ms = (ms.map term).sum :=
  nppTradAnnual_real ms

@[eemt_helper] private theorem noMask_eq (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    Legacy.nppTradNoMask ms = (ms.map termNoMask).sum :=
  Legacy.nppTradNoMask_real ms

@[eemt_helper] private theorem share_nonneg {d : ℝ} (T : ℝ) (hd : 0 ≤ d) :
    0 ≤ nppTemp T * (d / 365) :=
  mul_nonneg (nppTemp_pos T).le (by positivity)

@[eemt_helper] private theorem share_pos {d : ℝ} (T : ℝ) (hd : 0 < d) : 0 < nppTemp T * (d / 365) :=
  mul_pos (nppTemp_pos T) (by positivity)

@[eemt_helper] private theorem term_nonneg {m : ℝ × ℝ × ℝ × ℝ} (hd : 0 ≤ m.2.2.2) : 0 ≤ term m := by
  unfold term; split_ifs
  · exact share_nonneg _ hd
  · exact le_rfl

@[eemt_helper] private theorem termNoMask_nonneg {m : ℝ × ℝ × ℝ × ℝ} (hd : 0 ≤ m.2.2.2) :
    0 ≤ termNoMask m := by
  unfold termNoMask; split_ifs
  · exact share_nonneg _ hd
  · exact le_rfl

@[eemt_helper] private theorem term_le {m : ℝ × ℝ × ℝ × ℝ} (hd : 0 ≤ m.2.2.2) :
    term m ≤ m.2.2.2 * (3000 / 365) := by
  have h3 := nppTemp_lt_3000 m.1
  unfold term; split_ifs
  · rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right (by norm_num)]
    nlinarith
  · positivity

@[eemt_helper] private theorem term_lt {m : ℝ × ℝ × ℝ × ℝ} (hd : 0 < m.2.2.2) :
    term m < m.2.2.2 * (3000 / 365) := by
  have h3 := nppTemp_lt_3000 m.1
  unfold term; split_ifs
  · rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right (by norm_num)]
    nlinarith
  · positivity

/-- B (part): `nppTradAnnual ≥ 0` whenever every period length is `≥ 0`. -/
theorem nppTradAnnual_nonneg {ms : List (ℝ × ℝ × ℝ × ℝ)} (hd : ∀ m ∈ ms, 0 ≤ m.2.2.2) :
    0 ≤ nppTradAnnual ms := by
  rw [annual_eq]; exact sum_map_nonneg fun m hm => term_nonneg (hd m hm)

/-- B (restated: under the domain hypotheses `d_i ≥ 0` and `Σ d_i ≤ 365`, which "for all
inputs" omits): `0 ≤ nppTradAnnual < 3000`. -/
theorem nppTradAnnual_bounds {ms : List (ℝ × ℝ × ℝ × ℝ)} (hd : ∀ m ∈ ms, 0 ≤ m.2.2.2)
    (hsum : (ms.map fun m => m.2.2.2).sum ≤ 365) :
    0 ≤ nppTradAnnual ms ∧ nppTradAnnual ms < 3000 := by
  rw [annual_eq]
  refine ⟨sum_map_nonneg fun m hm => term_nonneg (hd m hm), ?_⟩
  by_cases hex : ∃ m ∈ ms, 0 < m.2.2.2
  · have hlt : (ms.map term).sum < (ms.map fun m => m.2.2.2 * (3000 / 365)).sum :=
      sum_map_lt (fun m hm => term_le (hd m hm))
        (by obtain ⟨m, hm, h⟩ := hex; exact ⟨m, hm, term_lt h⟩)
    rw [sum_map_mul_right] at hlt
    have : (ms.map fun m => m.2.2.2).sum * (3000 / 365) ≤ 3000 := by
      have := mul_le_mul_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 3000 / 365)
      linarith
    linarith
  · simp only [not_exists, not_and, not_lt] at hex
    have h0 : ∀ m ∈ ms, term m = 0 := by
      intro m hm
      have hdm : m.2.2.2 = 0 := le_antisymm (hex m hm) (hd m hm)
      unfold term; split_ifs <;> simp [hdm]
    rw [sum_map_congr h0]; simp

/-- B: with positive period lengths, `nppTradAnnual = 0` iff no period is wet. -/
theorem nppTradAnnual_eq_zero_iff {ms : List (ℝ × ℝ × ℝ × ℝ)} (hd : ∀ m ∈ ms, 0 < m.2.2.2) :
    nppTradAnnual ms = 0 ↔ ∀ m ∈ ms, ¬ Wet m := by
  rw [annual_eq, sum_map_eq_zero_iff fun m hm => term_nonneg (hd m hm).le]
  refine forall₂_congr fun m hm => ?_
  unfold term Wet
  split_ifs with h
  · exact ⟨fun h0 => absurd h0 (share_pos _ (hd m hm)).ne', fun hn => absurd h hn⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- M: monotone in every `T_i` and in the set of wet periods: if, period by period, the
temperature does not decrease, the length is the same (and `≥ 0`) and a wet period stays wet,
then `nppTradAnnual` does not decrease. -/
theorem nppTradAnnual_mono {ms ms' : List (ℝ × ℝ × ℝ × ℝ)}
    (h : List.Forall₂ (fun m m' : ℝ × ℝ × ℝ × ℝ =>
      m.1 ≤ m'.1 ∧ m.2.2.2 = m'.2.2.2 ∧ 0 ≤ m.2.2.2 ∧ (Wet m → Wet m')) ms ms') :
    nppTradAnnual ms ≤ nppTradAnnual ms' := by
  rw [annual_eq, annual_eq]
  induction h with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hT, hd, hd0, hw⟩ := hab
    have hterm : term a ≤ term b := by
      unfold term
      split_ifs with h1 h2 h2
      · rw [← hd]
        exact mul_le_mul_of_nonneg_right (nppTemp_strictMono.monotone hT) (by positivity)
      · exact absurd (hw h1) h2
      · exact share_nonneg _ (hd ▸ hd0)
      · exact le_rfl
    linarith

/-- L: if every period is wet, every `T_i = T` and the lengths sum to 365 days, then
`nppTradAnnual = nppTemp T` (the shares sum to one). -/
theorem nppTradAnnual_const {ms : List (ℝ × ℝ × ℝ × ℝ)} (T : ℝ)
    (hw : ∀ m ∈ ms, m.1 = T ∧ Wet m) (hsum : (ms.map fun m => m.2.2.2).sum = 365) :
    nppTradAnnual ms = nppTemp T := by
  rw [annual_eq]
  have h : ∀ m ∈ ms, term m = m.2.2.2 * (nppTemp T / 365) := by
    intro m hm
    obtain ⟨hT, hwet⟩ := hw m hm
    have hw' : m.2.2.1 < m.2.1 := hwet
    unfold term
    simp only [hw', ↓reduceIte, hT]; ring
  rw [sum_map_congr h, sum_map_mul_right, hsum]
  ring

/-- X (a, SDR-002): if every wet period has `T_i > 0`, the legacy unmasked form (guard `T > 0`)
is at least the canonical value. -/
@[eemt_divergence] theorem nppTradNoMask_ge {ms : List (ℝ × ℝ × ℝ × ℝ)}
    (hd : ∀ m ∈ ms, 0 ≤ m.2.2.2) (hw : ∀ m ∈ ms, Wet m → 0 < m.1) :
    nppTradAnnual ms ≤ Legacy.nppTradNoMask ms := by
  rw [annual_eq, noMask_eq]
  apply sum_map_le
  intro m hm
  unfold term termNoMask
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hw m hm h1) h2
  · exact share_nonneg _ (hd m hm)
  · exact le_rfl

/-- X (a, SDR-002): under the same hypothesis and positive lengths, equality holds iff every
period with `T_i > 0` is wet. -/
@[eemt_divergence] theorem nppTradNoMask_eq_iff {ms : List (ℝ × ℝ × ℝ × ℝ)}
    (hd : ∀ m ∈ ms, 0 < m.2.2.2) (hw : ∀ m ∈ ms, Wet m → 0 < m.1) :
    nppTradAnnual ms = Legacy.nppTradNoMask ms ↔ ∀ m ∈ ms, 0 < m.1 → Wet m := by
  have hle : ∀ m ∈ ms, term m ≤ termNoMask m := by
    intro m hm
    unfold term termNoMask
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hw m hm h1) h2
    · exact share_nonneg _ (hd m hm).le
    · exact le_rfl
  rw [annual_eq, noMask_eq, sum_map_eq_iff hle]
  refine forall₂_congr fun m hm => ?_
  unfold term termNoMask Wet
  split_ifs with h1 h2 h2
  · exact ⟨fun _ _ => h1, fun _ => rfl⟩
  · exact absurd (hw m hm h1) h2
  · exact ⟨fun h0 => absurd h0.symm (share_pos _ (hd m hm)).ne', fun h => absurd (h h2) h1⟩
  · exact ⟨fun _ h => absurd h h2, fun _ => rfl⟩

/-- X (b, SDR-002): if every period with `T_i > 0` is wet and some wet period has `T_i ≤ 0`
(positive lengths), the legacy form is strictly below the canonical value. -/
@[eemt_divergence] theorem nppTradNoMask_lt {ms : List (ℝ × ℝ × ℝ × ℝ)}
    (hd : ∀ m ∈ ms, 0 < m.2.2.2) (hw : ∀ m ∈ ms, 0 < m.1 → Wet m)
    (hex : ∃ m ∈ ms, Wet m ∧ m.1 ≤ 0) :
    Legacy.nppTradNoMask ms < nppTradAnnual ms := by
  rw [annual_eq, noMask_eq]
  apply sum_map_lt
  · intro m hm
    unfold term termNoMask
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hw m hm h1) h2
    · exact share_nonneg _ (hd m hm).le
    · exact le_rfl
  · obtain ⟨m, hm, hwet, hT⟩ := hex
    refine ⟨m, hm, ?_⟩
    have hw' : m.2.2.1 < m.2.1 := hwet
    have hn : ¬ (0 < m.1) := not_lt.mpr hT
    unfold term termNoMask
    simp only [hw', hn, ↓reduceIte]
    exact share_pos _ (hd m hm)

/-- X (no continuity in PPT or PET): at `PPT = PET` the period term is 0, and for every
`PPT > PET` it is `nppTemp T · d / 365 > 0`: the mask jumps by that amount. -/
theorem nppTradMonth_jump (T p d : ℝ) {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    nppTradMonth T p p d = 0 ∧ nppTradMonth T (p + ε) p d = nppTemp T * (d / 365) ∧
      0 < nppTemp T * (d / 365) := by
  have h1 : ¬ (p < p) := lt_irrefl p
  have h2 : p < p + ε := lt_add_of_pos_right p hε
  rw [nppTradMonth_real, nppTradMonth_real]
  simp only [h1, h2, ↓reduceIte]
  exact ⟨trivial, trivial, share_pos T hd⟩

end EEMT
