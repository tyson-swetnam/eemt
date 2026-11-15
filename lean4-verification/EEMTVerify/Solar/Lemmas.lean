-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Solar.Bridges
/-!
# Helper lemmas for the `solar` family

Infrastructure only (`@[eemt_helper]`, never counted as theorems): a dot-product bound used for
`|sin h₀| ≤ 1`, Taylor bounds for `cos` and `sin` beyond what Mathlib v4.35.0 provides
(Mathlib has `x - x³/6 ≤ sin x` for `x ≥ 0` but no fifth-order upper bound), and the algebra of
the kernel `clampUnit`.
-/
namespace EEMT.Solar
open Real

/-- `|a c + b d| ≤ 1` when `(a, b)` is a unit vector and `(c, d)` lies in the unit disc. -/
@[eemt_helper] theorem abs_dot_le_one {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1)
    (h2 : c ^ 2 + d ^ 2 ≤ 1) : |a * c + b * d| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have e : (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * d - b * c) ^ 2 := by
    ring
  rw [e, h1]
  nlinarith [sq_nonneg (a * d - b * c)]

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for `x ≥ 0` (derivative argument from `x - x³/6 ≤ sin x`). -/
@[eemt_helper] theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
          (-y + y ^ 3 / 6 + sin y) y := by
        have h := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)
        convert h using 1
        push_cast
        ring
      rw [hd.deriv]
      have := Real.sin_ge_sub_cube (le_of_lt (Set.mem_Ioi.mp hy))
      linarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [cos_zero] at h
  norm_num at h
  linarith

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0`. -/
@[eemt_helper] theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (by fun_prop)
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
          (1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) y := by
        have h := (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y)
        convert h using 1
        push_cast
        ring
      rw [hd.deriv]
      have := cos_le_quartic (le_of_lt (Set.mem_Ioi.mp hy))
      linarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [sin_zero] at h
  norm_num at h
  linarith

/-- For `y ∈ [0, 1]`, `y ≤ arcsin y`. -/
@[eemt_helper] theorem le_arcsin_self {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y ≤ arcsin y := by
  have ha : 0 ≤ arcsin y := arcsin_nonneg.mpr h0
  have := Real.sin_le ha
  rwa [sin_arcsin (by linarith) h1] at this

/-! ## `clampUnit` -/

@[eemt_helper] theorem clampUnit_mem (x : ℝ) : -1 ≤ clampUnit x ∧ clampUnit x ≤ 1 := by
  rw [clampUnit_real]
  split_ifs <;> constructor <;> linarith

@[eemt_helper] theorem clampUnit_of_mem {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : clampUnit x = x := by
  rw [clampUnit_real]
  split_ifs <;> linarith

@[eemt_helper] theorem clampUnit_of_le_neg_one {x : ℝ} (h : x ≤ -1) : clampUnit x = -1 := by
  rw [clampUnit_real]
  split_ifs <;> linarith

@[eemt_helper] theorem clampUnit_of_one_le {x : ℝ} (h : 1 ≤ x) : clampUnit x = 1 := by
  rw [clampUnit_real]
  split_ifs <;> linarith

@[eemt_helper] theorem clampUnit_neg (x : ℝ) : clampUnit (-x) = -clampUnit x := by
  rw [clampUnit_real, clampUnit_real]
  split_ifs <;> linarith

@[eemt_helper] theorem clampUnit_mono : Monotone (clampUnit : ℝ → ℝ) := by
  intro a b hab
  rw [clampUnit_real, clampUnit_real]
  split_ifs <;> linarith

/-- `arccos ∘ clampUnit = arccos` over ℝ: Mathlib's `arccos` is already constant outside
`[-1, 1]`. -/
@[eemt_helper] theorem arccos_clampUnit (x : ℝ) : arccos (clampUnit x) = arccos x := by
  rcases le_or_gt x (-1) with h | h
  · rw [clampUnit_of_le_neg_one h, arccos_neg_one, arccos_of_le_neg_one h]
  · rcases le_or_gt 1 x with h' | h'
    · rw [clampUnit_of_one_le h', arccos_one, arccos_of_one_le h']
    · rw [clampUnit_of_mem h.le h'.le]

end EEMT.Solar
