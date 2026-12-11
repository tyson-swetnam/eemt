-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Mathlib
import EEMTKernel
import EEMTVerify.Atan2
import EEMTVerify.Attr
/-!
# `Elem ℝ`

Noncomputable. Parent instances are left to instance synthesis (never defined by hand), so that
`norm_num`'s `OfScientific` extension recognises decimal literals.

## Bridge convention

For every kernel `foo` there are two bridges, both tagged `@[eemt_bridge]`:

1. `foo_real'` states `foo x` with the kernel's decimal literals and the Mathlib functions, and is
   proved by `rfl`;
2. `foo_real` states it with Mathlib numerals and is proved by `rw [foo_real']; norm_num`.

Every property theorem starts with `rw [foo_real]` (or `simp only [foo_real]`); automation is
never run on the generic form. `norm_num`/`linarith` relate `20.0` and `20`; `simp`, `rfl` and
`exact` do not (S1).
-/
namespace EEMT

noncomputable instance instElemReal : Elem ℝ where
  toAdd := inferInstance
  toSub := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  toNeg := inferInstance
  toLT := inferInstance
  toLE := inferInstance
  toOfScientific := inferInstance
  exp := Real.exp
  log := Real.log
  sin := Real.sin
  cos := Real.cos
  tan := Real.tan
  asin := Real.arcsin
  acos := Real.arccos
  atan := Real.arctan
  atan2 := atan2R
  sqrt := Real.sqrt
  rpow := fun x y => x ^ y
  abs := fun x => |x|
  pi := Real.pi
  decLt := fun a b => Real.decidableLT a b
  decLe := fun a b => Real.decidableLE a b

end EEMT
