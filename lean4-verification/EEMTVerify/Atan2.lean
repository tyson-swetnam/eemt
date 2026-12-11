-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Mathlib
/-!
# `atan2` over ℝ

Mathlib v4.35.0 has no `Real.atan2` (S1: grep of Mathlib and Batteries finds none). The `Elem ℝ`
instance uses `atan2R y x = Complex.arg (x + y i)`, range `(-π, π]`.

## Differences from `Float.atan2` (C `atan2`, IEEE-754)

| point | `Float.atan2` | `atan2R` |
|---|---|---|
| `(+0, +0)` | `+0` | `0` |
| `(+0, -0)` | `π` | `0` (ℝ has one zero; so `aspect(0, 0)` is 180° at Float, 0° at ℝ) |
| `(-0, x < 0)` | `-π` | `π` (one zero; `arg` is `π` on the negative real axis) |
| `(-0, x > 0)` | `-0` | `0` |
| `±∞`, NaN | defined by C99 Annex F | no such points |

Reference vectors must not contain points where the two disagree unless a kernel guards them
(e.g. a flat-cell test before the aspect formula). Other Float/ℝ totalisation differences to
keep out of vectors: `x / 0`, `log x` for `x ≤ 0`, `sqrt x` for `x < 0`, `asin`/`acos` outside
`[-1, 1]`, `rpow` with a negative base, `tan` at `π/2`.
-/
namespace EEMT
open Real

/-- `atan2 y x` over ℝ: the argument of `x + y i`. -/
noncomputable def atan2R (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩

theorem atan2R_mem_Ioc (y x : ℝ) : atan2R y x ∈ Set.Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- ℝ has one zero: `atan2R 0 0 = 0` (`Float.atan2 0 (-0) = π`). -/
theorem atan2R_zero_zero : atan2R 0 0 = 0 := by
  have : (⟨0, 0⟩ : ℂ) = 0 := rfl
  simp [atan2R, this]

/-- On the negative real axis `atan2R` is `π` (`Float.atan2 (-0) x = -π` for `x < 0`). -/
theorem atan2R_zero_of_neg {x : ℝ} (hx : x < 0) : atan2R 0 x = π := by
  have : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  simp [atan2R, this, Complex.arg_ofReal_of_neg hx]

/-- On the positive real axis `atan2R` is `0`. -/
theorem atan2R_zero_of_pos {x : ℝ} (hx : 0 < x) : atan2R 0 x = 0 := by
  have : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  simp [atan2R, this, Complex.arg_ofReal_of_nonneg hx.le]

end EEMT
