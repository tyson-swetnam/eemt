-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
/-!
# The `Elem` carrier class

Every equation kernel in `EEMTKernel` is defined once, generic over a carrier `α` with an
`Elem α` instance. Two instances exist: `Float` (this library, for reference vectors) and `ℝ`
(`EEMTVerify.RealInst`, noncomputable, for proofs). No Mathlib import here.

House rules for kernels (S1 spike, INTERFACES.md):
- decimal literals only (`2.0`, never `2`), so only `OfScientific α` is needed;
- no `^`: multiply, or use `Elem.rpow`;
- branches are `if a < b then … else …` / `if a ≤ b then … else …`;
- day numbers and counters enter as `α`; sums are left folds over `List α`;
- `Elem.atan2 y x` takes `y` first (as `Float.atan2` and C `atan2`).
-/
namespace EEMT

/-- Elementary real functions over a carrier `α`. -/
class Elem (α : Type) extends Add α, Sub α, Mul α, Div α, Neg α, LT α, LE α, OfScientific α where
  exp : α → α
  /-- natural logarithm -/
  log : α → α
  sin : α → α
  cos : α → α
  tan : α → α
  asin : α → α
  acos : α → α
  atan : α → α
  /-- `atan2 y x`: angle of the point `(x, y)`; `y` first. -/
  atan2 : α → α → α
  sqrt : α → α
  /-- `rpow x y = x ^ y` for a real exponent. -/
  rpow : α → α → α
  abs : α → α
  pi : α
  decLt : (a b : α) → Decidable (a < b)
  decLe : (a b : α) → Decidable (a ≤ b)

/- Parent projections must lose to any native instance on the carrier. Without this,
`OfScientific ℝ` and `Div ℝ` resolve to `Elem.toOfScientific`/`Elem.toDiv` in every file
downstream of the `Elem ℝ` instance (S1 spike, observed). -/
attribute [instance 10] Elem.toAdd Elem.toSub Elem.toMul Elem.toDiv Elem.toNeg Elem.toLT Elem.toLE
  Elem.toOfScientific

instance (priority := low) instDecLtElem {α : Type} [Elem α] (a b : α) : Decidable (a < b) :=
  Elem.decLt a b
instance (priority := low) instDecLeElem {α : Type} [Elem α] (a b : α) : Decidable (a ≤ b) :=
  Elem.decLe a b

end EEMT
