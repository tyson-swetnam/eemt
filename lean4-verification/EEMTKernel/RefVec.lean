-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
/-!
# Reference-vector case tables

A `Spec` ties a registry row to a Float evaluation of its kernel and to explicit cases. The
tolerance, input names and input domain are NOT here: `lake exe refvec` takes them from the
registry (`equations/generated/registry.json`, row `lean.refvec`) and checks every case against
the domain and every output for finiteness.
-/
namespace EEMT.RefVec

/-- One evaluation point. `cls` is one of `interior`, `boundary`, `guard`, `anchor`,
`regression`. -/
structure Case where
  name : String
  cls : String
  inputs : Array Float

/-- A kernel's vector table. `eval` returns the outputs in the order of `outputs`. -/
structure Spec where
  id : String
  leanDecl : String
  inputs : Array String
  outputs : Array String
  /-- true only for rational-only kernels whose bits must match exactly on any libm -/
  exact : Bool
  eval : Array Float → Array Float
  cases : Array Case

/-- A family file: `equations/refvec/<family>.json`. -/
structure Family where
  name : String
  specs : Array Spec

end EEMT.RefVec
