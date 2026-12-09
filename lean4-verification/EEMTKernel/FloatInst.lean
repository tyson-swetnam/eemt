-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# `Elem Float`

IEEE-754 binary64. The transcendental functions are the C library's (`@[extern]` in Lean core),
so reference vectors are generated in one pinned container image (Ubuntu 24.04, glibc 2.39).
`pi` is the binary64 value nearest to π.
-/
namespace EEMT

instance instElemFloat : Elem Float where
  toAdd := inferInstance
  toSub := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  toNeg := inferInstance
  toLT := inferInstance
  toLE := inferInstance
  toOfScientific := inferInstance
  exp := Float.exp
  log := Float.log
  sin := Float.sin
  cos := Float.cos
  tan := Float.tan
  asin := Float.asin
  acos := Float.acos
  atan := Float.atan
  atan2 := Float.atan2
  sqrt := Float.sqrt
  rpow := Float.pow
  abs := Float.abs
  pi := 3.141592653589793
  decLt := Float.decLt
  decLe := Float.decLe

end EEMT
