-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Bridges
/-!
# Helper lemmas for the water family

Facts about the two-component `p`-norm `(a^p + b^p)^(1/p)` on non-negative reals, which is the
term every Budyko property reduces to, and a summation identity used for the MCWI conservation
statements. All are tagged `@[eemt_helper]` (infrastructure, not counted as theorems).
-/
namespace EEMT.Water
open Real

@[eemt_helper] theorem rpow_inv_rpow' {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    (x ^ p) ^ (1 / p) = x := by
  rw [one_div, Real.rpow_rpow_inv hx hp]

/-- Minkowski's inequality for two-component vectors with non-negative entries. -/
@[eemt_helper] theorem norm2_add_le {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hp : 1 ≤ p) :
    ((a + c) ^ p + (b + d) ^ p) ^ (1 / p) ≤ (a ^ p + b ^ p) ^ (1 / p) + (c ^ p + d ^ p) ^ (1 / p) := by
  have h := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := ![a, b]) (g := ![c, d]) hp
    (by intro i _; fin_cases i <;> simp [ha, hb]) (by intro i _; fin_cases i <;> simp [hc, hd])
  simpa [Fin.sum_univ_two] using h

/-- The norm dominates each component. -/
@[eemt_helper] theorem le_norm2_left {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    a ≤ (a ^ p + b ^ p) ^ (1 / p) := by
  calc a = (a ^ p) ^ (1 / p) := (rpow_inv_rpow' ha hp.ne').symm
    _ ≤ (a ^ p + b ^ p) ^ (1 / p) := by
      apply Real.rpow_le_rpow (Real.rpow_nonneg ha p) _ (by positivity)
      linarith [Real.rpow_nonneg hb p]

@[eemt_helper] theorem le_norm2_right {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    b ≤ (a ^ p + b ^ p) ^ (1 / p) := by
  rw [add_comm]; exact le_norm2_left hb ha hp

/-- The norm is at most the sum of the components (`p ≥ 1`). -/
@[eemt_helper] theorem norm2_le_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a ^ p + b ^ p) ^ (1 / p) ≤ a + b :=
  Real.rpow_add_rpow_le_add ha hb hp

@[eemt_helper] theorem norm2_nonneg {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a ^ p + b ^ p) ^ (1 / p) :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)) _

@[eemt_helper] theorem norm2_zero_left {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) :
    ((0 : ℝ) ^ p + b ^ p) ^ (1 / p) = b := by
  rw [Real.zero_rpow hp.ne', zero_add, rpow_inv_rpow' hb hp.ne']

@[eemt_helper] theorem norm2_zero_right {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    (a ^ p + (0 : ℝ) ^ p) ^ (1 / p) = a := by
  rw [add_comm]; exact norm2_zero_left ha hp

/-- Homogeneity of the norm. -/
@[eemt_helper] theorem norm2_smul {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 < p) : ((c * a) ^ p + (c * b) ^ p) ^ (1 / p) = c * (a ^ p + b ^ p) ^ (1 / p) := by
  rw [Real.mul_rpow hc ha, Real.mul_rpow hc hb, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg hc p)
      (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)),
    rpow_inv_rpow' hc hp.ne']

/-- The norm is monotone in each component. -/
@[eemt_helper] theorem norm2_mono_left {a a' b p : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b)
    (hp : 0 < p) : (a ^ p + b ^ p) ^ (1 / p) ≤ (a' ^ p + b ^ p) ^ (1 / p) := by
  apply Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)) _
    (by positivity)
  gcongr

/-- `P · (1 + (E/P)^ω)^(1/ω) = (P^ω + E^ω)^(1/ω)` for `P > 0`, `E ≥ 0`, `ω > 0`. -/
@[eemt_helper] theorem mul_norm2_div {P E ω : ℝ} (hP : 0 < P) (hE : 0 ≤ E) (hω : 0 < ω) :
    P * (1 + (E / P) ^ ω) ^ (1 / ω) = (P ^ ω + E ^ ω) ^ (1 / ω) := by
  have h1 : (1 : ℝ) = 1 ^ ω := (Real.one_rpow ω).symm
  have h := norm2_smul (a := 1) (b := E / P) (c := P) zero_le_one (div_nonneg hE hP.le) hP.le hω
  rw [mul_one, mul_div_cancel₀ E hP.ne', ← h1] at h
  exact h.symm

/-- Centered-sum identity: `Σ a_i p_i = Σ p_i + Σ (a_i − 1)(p_i − p̄)` when `Σ a_i = N`. -/
@[eemt_helper] theorem sum_mul_eq_sum_add_cov {N : ℕ} (hN : 0 < N) (a p : Fin N → ℝ)
    (ha : ∑ i, a i = N) :
    ∑ i, a i * p i = ∑ i, p i + ∑ i, (a i - 1) * (p i - (∑ j, p j) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∑ i, (a i - 1) * (p i - (∑ j, p j) / N) =
      ∑ i, a i * p i - (∑ i, a i) * ((∑ j, p j) / N) - ∑ i, p i + N * ((∑ j, p j) / N) := by
    have : ∀ i, (a i - 1) * (p i - (∑ j, p j) / N) =
        a i * p i - a i * ((∑ j, p j) / N) - p i + (∑ j, p j) / N := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e, ha]
  field_simp
  ring

end EEMT.Water
