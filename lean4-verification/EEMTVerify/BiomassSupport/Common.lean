-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTVerify.Units.SI
/-!
# Shared lemmas for the biomass and support families

* List kernels (`EEMT.Support.listSum`, `listCount`, `listMean`) at ℝ, with their bridges.
* The area and specific-energy units the biomass rows need (hectare, km², MJ kg⁻¹).
* Rational-exponent comparisons: `y < x ^ (p/q)` from `y ^ q < x ^ p` (and the mirror). These
  reduce numeric checks of `rpow` kernels (exponents 0.6, 1.79, 3.22) to exact rational
  arithmetic that `norm_num` decides.
* Exponential bounds used by the numeric checks.
-/
namespace EEMT

namespace Support

@[eemt_helper] theorem foldl_add_eq_sum (xs : List ℝ) (a : ℝ) :
    xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.sum_cons]; ring

@[eemt_helper] theorem foldl_count_eq_length (xs : List ℝ) (a : ℝ) :
    xs.foldl (fun c _ => c + 1) a = a + xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.length_cons]; push_cast; ring

/-- Bridge 1. -/
@[eemt_bridge] theorem listSum_real' (xs : List ℝ) : listSum xs = xs.foldl (· + ·) 0.0 := rfl

/-- Bridge 2: the left fold is `List.sum`. -/
@[eemt_bridge] theorem listSum_real (xs : List ℝ) : listSum xs = xs.sum := by
  rw [listSum_real', foldl_add_eq_sum]; norm_num

/-- Bridge 1. -/
@[eemt_bridge] theorem listCount_real' (xs : List ℝ) :
    listCount xs = xs.foldl (fun c _ => c + 1.0) 0.0 := rfl

/-- Bridge 2: the count is the length. -/
@[eemt_bridge] theorem listCount_real (xs : List ℝ) : listCount xs = xs.length := by
  rw [listCount_real']
  have h : (fun (c : ℝ) (_ : ℝ) => c + 1.0) = fun c _ => c + 1 := by
    funext c _; norm_num
  rw [h, foldl_count_eq_length]; norm_num

/-- Bridge 1. -/
@[eemt_bridge] theorem listMean_real' (xs : List ℝ) : listMean xs = listSum xs / listCount xs :=
  rfl

/-- Bridge 2: `List.sum / length`. -/
@[eemt_bridge] theorem listMean_real (xs : List ℝ) : listMean xs = xs.sum / xs.length := by
  rw [listMean_real', listSum_real, listCount_real]

/-- `lo · n ≤ Σ xs` when every element is at least `lo`. -/
@[eemt_helper] theorem mul_length_le_sum (xs : List ℝ) (lo : ℝ) (h : ∀ x ∈ xs, lo ≤ x) :
    lo * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_succ]
    have hx := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    linarith

/-- `Σ xs ≤ hi · n` when every element is at most `hi`. -/
@[eemt_helper] theorem sum_le_mul_length (xs : List ℝ) (hi : ℝ) (h : ∀ x ∈ xs, x ≤ hi) :
    xs.sum ≤ hi * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_succ]
    have hx := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    linarith

end Support

namespace Biomass

/-- hectare, 10⁴ m² -/
noncomputable def hectare : Units.Unit Units.Dim.area := ⟨10000, by norm_num⟩
/-- square kilometre, 10⁶ m² -/
noncomputable def km2 : Units.Unit Units.Dim.area := ⟨1000000, by norm_num⟩
/-- square metre -/
noncomputable def m2 : Units.Unit Units.Dim.area := ⟨1, one_pos⟩
/-- MJ kg⁻¹ -/
noncomputable def mjPerKg : Units.Unit Units.Dim.specificEnergy :=
  Units.megajoule / Units.kilogram
/-- J ha⁻¹ -/
noncomputable def jPerHa : Units.Unit Units.Dim.energyPerArea := Units.joule / hectare
/-- J km⁻² -/
noncomputable def jPerKm2 : Units.Unit Units.Dim.energyPerArea := Units.joule / km2
/-- MJ ha⁻¹ -/
noncomputable def mjPerHa : Units.Unit Units.Dim.energyPerArea := Units.megajoule / hectare

end Biomass

/-! ## Rational exponents -/

@[eemt_helper] theorem rpow_natDiv_eq {x : ℝ} (hx : 0 ≤ x) (p q : ℕ) :
    x ^ ((p : ℝ) / q) = (x ^ p) ^ ((q : ℝ)⁻¹) := by
  rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]

/-- `y < x ^ (p/q)` from `y ^ q < x ^ p`. -/
@[eemt_helper] theorem lt_rpow_natDiv {x y : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : q ≠ 0) (h : y ^ q < x ^ p) : y < x ^ ((p : ℝ) / q) := by
  have hq' : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hq)
  rw [rpow_natDiv_eq hx]
  calc y = (y ^ q) ^ ((q : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hq).symm
    _ < (x ^ p) ^ ((q : ℝ)⁻¹) := Real.rpow_lt_rpow (pow_nonneg hy q) h hq'

/-- `x ^ (p/q) < y` from `x ^ p < y ^ q`. -/
@[eemt_helper] theorem rpow_natDiv_lt {x y : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : q ≠ 0) (h : x ^ p < y ^ q) : x ^ ((p : ℝ) / q) < y := by
  have hq' : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hq)
  rw [rpow_natDiv_eq hx]
  calc (x ^ p) ^ ((q : ℝ)⁻¹) < (y ^ q) ^ ((q : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (pow_nonneg hx p) h hq'
    _ = y := Real.pow_rpow_inv_natCast hy hq

/-! ## Exponential bounds -/

/-- `exp 0.020808` (the Jucker back-transformation factor) to six digits. -/
@[eemt_helper] theorem exp_0_020808_bounds :
    1.021024486432 ≤ Real.exp 0.020808 ∧ Real.exp 0.020808 < 1.0212501737 := by
  constructor
  · have h := Real.quadratic_le_exp_of_nonneg (x := 0.020808) (by norm_num)
    norm_num at h ⊢; linarith
  · have h := Real.exp_bound_div_one_sub_of_interval' (x := 0.020808) (by norm_num) (by norm_num)
    norm_num at h ⊢; linarith

/-- `exp 2.216 < 9.1706` (from `exp 1 < 2.7182818286` and a 5-term series for `exp 0.216`). -/
@[eemt_helper] theorem exp_2_216_lt : Real.exp 2.216 < 9.1706 := by
  have e : Real.exp 2.216 = Real.exp 1 * Real.exp 1 * Real.exp 0.216 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := (Real.exp_pos 1).le
  have h2 := Real.exp_bound' (x := 0.216) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : 0 < Real.exp 0.216 := Real.exp_pos _
  rw [e]
  have h4 : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 := by nlinarith
  nlinarith

/-- `9.1797 < exp 2.217` (from `2.7182818283 < exp 1` and a 5-term series for `exp 0.217`). -/
@[eemt_helper] theorem exp_2_217_gt : 9.1797 < Real.exp 2.217 := by
  have e : Real.exp 2.217 = Real.exp 1 * Real.exp 1 * Real.exp 0.217 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := 0.217) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  rw [e]
  have h4 : 2.7182818283 * 2.7182818283 < Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith

end EEMT
