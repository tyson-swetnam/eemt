-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Bridges
/-!
# `water.rain_fraction`, `water.rain_snow_amounts` (documentation only)

SDR-067 A keeps the published model (no phase partition): these kernels describe a documented
form that no pipeline computes (SDR-024 A labels it background, not used by EEMT). The theorems
are properties of that documented ramp; they verify nothing the software does. The rain + snow
identity holds by construction (snow is defined from the same fraction).
-/
namespace EEMT

/-- E: the branch form equals the clamp form `max 0 (min 1 ((T + 1) / 4))` for every real `T`. -/
theorem rainFraction_eq_clamp (T : ℝ) : rainFraction T = max 0 (min 1 ((T + 1) / 4)) := by
  rw [rainFraction_real]
  split_ifs with h1 h2
  · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · push Not at h1 h2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- B: `0 ≤ f_rain(T) ≤ 1` for every real `T`. -/
theorem rainFraction_bounds (T : ℝ) : 0 ≤ rainFraction T ∧ rainFraction T ≤ 1 := by
  rw [rainFraction_eq_clamp]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- M: monotone on ℝ, strictly increasing on `(-1, 3)`. -/
theorem rainFraction_mono :
    Monotone (rainFraction : ℝ → ℝ) ∧ StrictMonoOn (rainFraction : ℝ → ℝ) (Set.Ioo (-1) 3) := by
  constructor
  · intro a b h
    simp only [rainFraction_eq_clamp]
    gcongr
  · intro a ha b hb h
    simp only [rainFraction_real]
    rw [ite_eq_right (by linarith [ha.1]), ite_eq_right (by linarith [ha.2]),
      ite_eq_right (by linarith [hb.1]), ite_eq_right (by linarith [hb.2])]
    linarith

/-- L: continuous; `f(1) = 1/2`; `1` for `T ≥ 3`; `0` for `T ≤ -1`. -/
theorem rainFraction_limits :
    Continuous (rainFraction : ℝ → ℝ) ∧ rainFraction (1 : ℝ) = 1 / 2 ∧
      (∀ T : ℝ, 3 ≤ T → rainFraction T = 1) ∧ (∀ T : ℝ, T ≤ -1 → rainFraction T = 0) := by
  refine ⟨?_, by rw [rainFraction_real]; norm_num, fun T h => ?_, fun T h => ?_⟩
  · have e : (rainFraction : ℝ → ℝ) = fun T => max 0 (min 1 ((T + 1) / 4)) :=
      funext rainFraction_eq_clamp
    rw [e]; fun_prop
  · rw [rainFraction_real, ite_eq_right (by linarith), ite_eq_left h]
  · rw [rainFraction_real, ite_eq_left h]

/-- B: `rain + snow = P` for all real `T`, `P` (by construction). -/
theorem rainSnow_partition (T P : ℝ) :
    (rainSnowAmounts T P).1 + (rainSnowAmounts T P).2 = P := by
  rw [rainSnowAmounts_real]; ring

/-- B: for `P ≥ 0`: `0 ≤ rain ≤ P` and `0 ≤ snow ≤ P`. -/
theorem rainSnow_bounds {T P : ℝ} (hP : 0 ≤ P) :
    0 ≤ (rainSnowAmounts T P).1 ∧ (rainSnowAmounts T P).1 ≤ P ∧
      0 ≤ (rainSnowAmounts T P).2 ∧ (rainSnowAmounts T P).2 ≤ P := by
  obtain ⟨h0, h1⟩ := rainFraction_bounds T
  rw [rainSnowAmounts_real]
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith⟩

/-- L: all rain for `T ≥ 3`, all snow for `T ≤ -1`. -/
theorem rainSnow_limits (P : ℝ) :
    (∀ T : ℝ, 3 ≤ T → rainSnowAmounts T P = (P, 0)) ∧
      (∀ T : ℝ, T ≤ -1 → rainSnowAmounts T P = (0, P)) := by
  refine ⟨fun T h => ?_, fun T h => ?_⟩
  · rw [rainSnowAmounts_real, rainFraction_limits.2.2.1 T h]; simp
  · rw [rainSnowAmounts_real, rainFraction_limits.2.2.2 T h]; simp

/-- M: for `P ≥ 0`, rain is non-decreasing and snow non-increasing in `T`. -/
theorem rainSnow_mono {P : ℝ} (hP : 0 ≤ P) :
    Monotone (fun T : ℝ => (rainSnowAmounts T P).1) ∧
      Antitone (fun T : ℝ => (rainSnowAmounts T P).2) := by
  constructor
  · intro a b h
    simp only [rainSnowAmounts_real]
    exact mul_le_mul_of_nonneg_right (rainFraction_mono.1 h) hP
  · intro a b h
    simp only [rainSnowAmounts_real]
    exact mul_le_mul_of_nonneg_right (by linarith [rainFraction_mono.1 h]) hP

end EEMT
