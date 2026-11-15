-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Units.Dim
import EEMTVerify.Attr
/-!
# Quantities and units over ℝ

`Qty d` holds a value in coherent SI units of dimension `d`. Only quantities of the same
dimension add; products and quotients add and subtract dimensions. A `Unit d` is the SI value of
one unit; `Qty.of x u` reads the number `x` in unit `u`, and `q.valIn u` is the number `q` has in
unit `u`.
-/
namespace EEMT.Units

/-- A quantity of dimension `d`, held in coherent SI units. -/
@[ext] structure Qty (d : Dim) where
  si : ℝ

/-- A unit of dimension `d`: the SI value of one unit (positive). -/
structure Unit (d : Dim) where
  factor : ℝ
  pos : 0 < factor

namespace Qty
variable {d a b : Dim}

noncomputable instance : Add (Qty d) := ⟨fun x y => ⟨x.si + y.si⟩⟩
noncomputable instance : Sub (Qty d) := ⟨fun x y => ⟨x.si - y.si⟩⟩
noncomputable instance : Neg (Qty d) := ⟨fun x => ⟨-x.si⟩⟩
noncomputable instance : Zero (Qty d) := ⟨⟨0⟩⟩
noncomputable instance : HMul (Qty a) (Qty b) (Qty (a + b)) := ⟨fun x y => ⟨x.si * y.si⟩⟩
noncomputable instance : HDiv (Qty a) (Qty b) (Qty (a - b)) := ⟨fun x y => ⟨x.si / y.si⟩⟩
noncomputable instance : SMul ℝ (Qty d) := ⟨fun r x => ⟨r * x.si⟩⟩

@[simp, eemt_helper] theorem add_si (x y : Qty d) : (x + y).si = x.si + y.si := rfl
@[simp, eemt_helper] theorem sub_si (x y : Qty d) : (x - y).si = x.si - y.si := rfl
@[simp, eemt_helper] theorem neg_si (x : Qty d) : (-x).si = -x.si := rfl
@[simp, eemt_helper] theorem mul_si (x : Qty a) (y : Qty b) : (x * y).si = x.si * y.si := rfl
@[simp, eemt_helper] theorem div_si (x : Qty a) (y : Qty b) : (x / y).si = x.si / y.si := rfl
@[simp, eemt_helper] theorem smul_si (r : ℝ) (x : Qty d) : (r • x).si = r * x.si := rfl

/-- The number `x` read in unit `u`. -/
noncomputable def of (x : ℝ) (u : Unit d) : Qty d := ⟨x * u.factor⟩

/-- The number a quantity has in unit `u`. -/
noncomputable def valIn (q : Qty d) (u : Unit d) : ℝ := q.si / u.factor

@[simp, eemt_helper] theorem of_si (x : ℝ) (u : Unit d) : (of x u).si = x * u.factor := rfl

@[simp, eemt_helper] theorem valIn_of (x : ℝ) (u : Unit d) : (of x u).valIn u = x := by
  have := u.pos.ne'
  simp only [valIn, of_si]
  field_simp

@[eemt_helper] theorem of_valIn (q : Qty d) (u : Unit d) : of (q.valIn u) u = q := by
  have := u.pos.ne'
  ext
  simp only [of_si, valIn]
  field_simp

/-- Escape hatch between provably equal dimensions. -/
def cast {d d' : Dim} (q : Qty d) (_h : d = d' := by decide) : Qty d' := ⟨q.si⟩

end Qty

namespace Unit
variable {a b : Dim}

noncomputable instance : HMul (Unit a) (Unit b) (Unit (a + b)) :=
  ⟨fun u v => ⟨u.factor * v.factor, mul_pos u.pos v.pos⟩⟩
noncomputable instance : HDiv (Unit a) (Unit b) (Unit (a - b)) :=
  ⟨fun u v => ⟨u.factor / v.factor, div_pos u.pos v.pos⟩⟩

@[simp, eemt_helper] theorem mul_factor (u : Unit a) (v : Unit b) : (u * v).factor = u.factor * v.factor := rfl
@[simp, eemt_helper] theorem div_factor (u : Unit a) (v : Unit b) : (u / v).factor = u.factor / v.factor := rfl

/-- `k` units `u` as a new unit, `k > 0`. -/
noncomputable def scale {d : Dim} (k : ℝ) (hk : 0 < k) (u : Unit d) : Unit d :=
  ⟨k * u.factor, mul_pos hk u.pos⟩

@[simp, eemt_helper] theorem scale_factor {d : Dim} (k : ℝ) (hk : 0 < k) (u : Unit d) :
    (scale k hk u).factor = k * u.factor := rfl

end Unit
end EEMT.Units
