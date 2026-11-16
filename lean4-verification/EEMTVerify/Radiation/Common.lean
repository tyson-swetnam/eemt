-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTVerify.Units.SI
/-!
# Radiation family: shared definitions for the proofs

* `Rounding ℝ` (`Int.floor`, `Int.ceil`), used by the daily-integration kernels;
* `sumOver` as a list sum;
* units this family needs beyond `EEMTVerify.Units.SI`: radian, degree, minute, kilometre.
-/
namespace EEMT.Radiation
open Real

/-- Floor and ceiling over ℝ (the Float instance uses `Float.floor`, `Float.ceil`). -/
noncomputable instance instRoundingReal : Rounding ℝ :=
  ⟨fun x => ((Int.floor x : ℤ) : ℝ), fun x => ((Int.ceil x : ℤ) : ℝ)⟩

@[simp, eemt_helper] theorem Rounding.floor_real (x : ℝ) : Rounding.floor x = ((⌊x⌋ : ℤ) : ℝ) := rfl
@[simp, eemt_helper] theorem Rounding.ceil_real (x : ℝ) : Rounding.ceil x = ((⌈x⌉ : ℤ) : ℝ) := rfl

/-- The left fold that `sumOver` runs, started at `a`, is `a` plus the list sum. -/
@[eemt_helper] theorem foldl_add_eq (f : ℝ → ℝ) (ts : List ℝ) (a : ℝ) :
    ts.foldl (fun acc t => acc + f t) a = a + (ts.map f).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

/-- `sumOver f ts` over ℝ is the sum of `f` over the list. -/
@[eemt_helper] theorem sumOver_eq (f : ℝ → ℝ) (ts : List ℝ) : sumOver f ts = (ts.map f).sum := by
  show ts.foldl (fun acc t => acc + f t) (0.0 : ℝ) = _
  rw [foldl_add_eq]; norm_num

/-- A sum of non-negative terms is non-negative. -/
@[eemt_helper] theorem sumOver_nonneg {f : ℝ → ℝ} {ts : List ℝ} (h : ∀ t ∈ ts, 0 ≤ f t) :
    0 ≤ sumOver f ts := by
  rw [sumOver_eq]
  exact List.sum_nonneg (by simpa using h)

/-- Termwise comparison of two sums over the same list. -/
@[eemt_helper] theorem sumOver_le_sumOver {f g : ℝ → ℝ} {ts : List ℝ} (h : ∀ t ∈ ts, f t ≤ g t) :
    sumOver f ts ≤ sumOver g ts := by
  rw [sumOver_eq, sumOver_eq]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h t (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- The constant sum is the length times the constant. -/
@[eemt_helper] theorem sumOver_const (k : ℝ) (ts : List ℝ) :
    sumOver (fun _ => k) ts = ts.length * k := by
  rw [sumOver_eq]; simp

/-- `sumOver` is additive in the summand. -/
@[eemt_helper] theorem sumOver_add (f g : ℝ → ℝ) (ts : List ℝ) :
    sumOver (fun t => f t + g t) ts = sumOver f ts + sumOver g ts := by
  simp only [sumOver_eq]
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `sumOver` commutes with a constant factor. -/
@[eemt_helper] theorem sumOver_mul_left (k : ℝ) (f : ℝ → ℝ) (ts : List ℝ) :
    sumOver (fun t => k * f t) ts = k * sumOver f ts := by
  simp only [sumOver_eq]
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

namespace Units
open EEMT.Units Dim

/-- The radian (dimensionless angle). -/
noncomputable def radian : Unit one := ⟨1, one_pos⟩
/-- The degree, `π/180` rad. -/
noncomputable def degree : Unit one := ⟨π / 180, by positivity⟩
/-- The minute, 60 s. -/
noncomputable def minute : Unit time := ⟨60, by norm_num⟩
/-- The kilometre. -/
noncomputable def kilometer : Unit length := ⟨1000, by norm_num⟩

end Units
end EEMT.Radiation
