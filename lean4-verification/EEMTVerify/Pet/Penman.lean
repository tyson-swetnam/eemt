-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
import EEMTVerify.Pet.Aero
/-!
# Penman combination: `pet.equilibrium_evaporation`, `pet.penman_aerodynamic_term`,
`pet.penman_combination`, `pet.penman_open_water_shuttleworth`, `pet.priestley_taylor`,
`pet.penman_monteith`, `pet.fao56_reference_et0`

The approved EEMT_TOPO form is `penmanCombination` (SDR-008 A) with the freezing rule
`petPenman` (SDR-068 A): radiation energy per period in J m⁻², the ventilation term multiplied by
the seconds in the period `τ`, pressures in kPa, result kg m⁻² (= mm) per period. The other rows
are reference or documented forms.

Float/ℝ differences: ℝ division by zero is 0, Float gives `±inf`/NaN; the theorems carry the
positivity hypotheses of the row domains and the vectors stay inside them.
-/
namespace EEMT
open Real

/-! ## `pet.equilibrium_evaporation` -/

/-- W: for `Δ + γ ≠ 0` the division by `λ (Δ + γ)` is a true division. -/
theorem equilibriumEvaporation_mul_denom {D g R : ℝ} (h : D + g ≠ 0) :
    equilibriumEvaporation D g R * (2.45e6 * (D + g)) = D * R := by
  rw [equilibriumEvaporation_real, show (2.45e6 : ℝ) = 2450000 by norm_num]
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)

/-- B: `Δ ≥ 0`, `γ > 0`, `R_n - G ≥ 0` give `0 ≤ E_eq ≤ (R_n - G)/λ`. -/
theorem equilibriumEvaporation_bounds {D g R : ℝ} (hD : 0 ≤ D) (hg : 0 < g) (hR : 0 ≤ R) :
    0 ≤ equilibriumEvaporation D g R ∧ equilibriumEvaporation D g R ≤ R / 2.45e6 := by
  rw [equilibriumEvaporation_real]
  have hDg : 0 < D + g := by linarith
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : D * R ≤ (D + g) * R := by nlinarith
    nlinarith

/-- M: for `R_n - G > 0`, `γ > 0`: strictly increasing in `Δ ≥ 0`. -/
theorem equilibriumEvaporation_strictMonoOn_Delta {g R : ℝ} (hg : 0 < g) (hR : 0 < R) :
    StrictMonoOn (fun D => equilibriumEvaporation D g R) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only [equilibriumEvaporation_real]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hg hR) (sub_pos.mpr hab)]

/-- M: for `R_n - G > 0`, `Δ > 0`: strictly decreasing in `γ > 0`. -/
theorem equilibriumEvaporation_strictAntiOn_gamma {D R : ℝ} (hD : 0 < D) (hR : 0 < R) :
    StrictAntiOn (fun g => equilibriumEvaporation D g R) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [equilibriumEvaporation_real]
  apply div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)

/-- M: linear in `R_n - G`. -/
theorem equilibriumEvaporation_linear (D g k R R' : ℝ) :
    equilibriumEvaporation D g (k * R + R') =
      k * equilibriumEvaporation D g R + equilibriumEvaporation D g R' := by
  simp only [equilibriumEvaporation_real]; ring

/-! ## `pet.penman_aerodynamic_term` -/

/-- W: for `r_a ≠ 0` and `Δ + γ ≠ 0` the division is a true division. -/
theorem penmanAerodynamicTerm_mul_denom {rho v tau ra D g : ℝ} (hra : ra ≠ 0) (h : D + g ≠ 0) :
    penmanAerodynamicTerm rho v tau ra D g * (ra * 2.45e6 * (D + g)) = rho * 1013 * v * tau := by
  rw [penmanAerodynamicTerm_real, show (2.45e6 : ℝ) = 2450000 by norm_num]
  exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hra (by norm_num)) h)

/-- B: `ρ_a ≥ 0`, `e_s - e_a ≥ 0`, `τ ≥ 0` give `E_a ≥ 0` (with `r_a > 0`, `Δ + γ > 0`). -/
theorem penmanAerodynamicTerm_nonneg {rho v tau ra D g : ℝ} (hrho : 0 ≤ rho) (hv : 0 ≤ v)
    (htau : 0 ≤ tau) (hra : 0 < ra) (hDg : 0 < D + g) :
    0 ≤ penmanAerodynamicTerm rho v tau ra D g := by
  rw [penmanAerodynamicTerm_real]; positivity

/-- M: multilinear in `ρ_a`, `e_s - e_a` and `τ`: the term is their product times its value at
`ρ_a = e_s - e_a = τ = 1`. -/
theorem penmanAerodynamicTerm_linear (rho v tau ra D g : ℝ) :
    penmanAerodynamicTerm rho v tau ra D g = rho * v * tau * penmanAerodynamicTerm 1 1 1 ra D g := by
  simp only [penmanAerodynamicTerm_real]; ring

/-- M: monotone in the vapour pressure deficit (`ρ_a, τ ≥ 0`, `r_a > 0`, `Δ + γ > 0`). -/
theorem penmanAerodynamicTerm_mono_vpd {rho v v' tau ra D g : ℝ} (hrho : 0 ≤ rho)
    (htau : 0 ≤ tau) (hra : 0 < ra) (hDg : 0 < D + g) (hvv : v ≤ v') :
    penmanAerodynamicTerm rho v tau ra D g ≤ penmanAerodynamicTerm rho v' tau ra D g := by
  simp only [penmanAerodynamicTerm_real]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : 0 ≤ rho * 1013 := by positivity
  have := mul_le_mul_of_nonneg_left hvv this
  nlinarith

/-- M: strictly decreasing in `r_a > 0` when the numerator is positive (`Δ + γ > 0`). -/
theorem penmanAerodynamicTerm_strictAntiOn_ra {rho v tau D g : ℝ} (hn : 0 < rho * v * tau)
    (hDg : 0 < D + g) :
    StrictAntiOn (fun ra => penmanAerodynamicTerm rho v tau ra D g) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [penmanAerodynamicTerm_real]
  have : 0 < rho * 1013 * v * tau := by nlinarith
  apply div_lt_div_of_pos_left this (by positivity)
  have := mul_lt_mul_of_pos_right hab (show (0 : ℝ) < 2450000 * (D + g) by positivity)
  nlinarith

/-- L: no vapour pressure deficit, no ventilation term. -/
theorem penmanAerodynamicTerm_vpd_zero (rho tau ra D g : ℝ) :
    penmanAerodynamicTerm rho 0 tau ra D g = 0 := by
  rw [penmanAerodynamicTerm_real]; simp

/-! ## `pet.penman_combination` (SDR-008 A, SDR-068 A) -/

/-- E: the implemented sum of the two terms equals the documented single fraction
`(Δ (R_n - G) + ρ_a c_p (e_s - e_a) τ / r_a) / (λ (Δ + γ))` (two distinct definitions). -/
theorem penmanCombination_eq_oneFraction (D g R rho v tau ra : ℝ) :
    penmanCombination D g R rho v tau ra = penmanCombinationOneFraction D g R rho v tau ra := by
  rw [penmanCombination_real, penmanCombinationOneFraction_real, add_div]
  congr 1
  rw [div_div]; ring

/-- B: non-negative on the row domain. -/
theorem penmanCombination_nonneg {D g R rho v tau ra : ℝ} (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hrho : 0 ≤ rho) (htau : 0 ≤ tau) (hD : 0 ≤ D) (hg : 0 < g) (hra : 0 < ra) :
    0 ≤ penmanCombination D g R rho v tau ra := by
  have hDg : 0 < D + g := by linarith
  rw [penmanCombination_real]; positivity

/-- L: with no vapour pressure deficit only the equilibrium term remains. -/
theorem penmanCombination_vpd_zero (D g R rho tau ra : ℝ) :
    penmanCombination D g R rho 0 tau ra = equilibriumEvaporation D g R := by
  rw [penmanCombination_real', penmanAerodynamicTerm_vpd_zero, add_zero]

/-- L: Penman-Monteith with `r_s = 0` (a rate, W m⁻²) is this form per unit time: over a period
of `τ` seconds with `R_n - G = A τ`, `PET_topo = τ / λ · λET(r_s = 0)`. -/
theorem penmanCombination_eq_penmanMonteith_rs0 {D g A rho v tau ra : ℝ} (hra : ra ≠ 0) :
    penmanCombination D g (A * tau) rho v tau ra = tau / 2.45e6 * penmanMonteith D g A rho v ra 0 := by
  rw [penmanCombination_real, penmanMonteith_real, show (2.45e6 : ℝ) = 2450000 by norm_num]
  simp only [zero_div, add_zero, mul_one]
  field_simp

/-- M: homogeneous in the period: scaling `R_n - G` and `τ` by `k` scales the result by `k` (a
month of identical days is `n` times one day). -/
theorem penmanCombination_homogeneous (k D g R rho v tau ra : ℝ) :
    penmanCombination D g (k * R) rho v (k * tau) ra = k * penmanCombination D g R rho v tau ra := by
  simp only [penmanCombination_real]; ring

/-- M: monotone in the net radiation and in the vapour pressure deficit, jointly. -/
theorem penmanCombination_mono {D g R R' rho v v' tau ra : ℝ} (hD : 0 ≤ D) (hg : 0 < g)
    (hrho : 0 ≤ rho) (htau : 0 ≤ tau) (hra : 0 < ra) (hRR : R ≤ R') (hvv : v ≤ v') :
    penmanCombination D g R rho v tau ra ≤ penmanCombination D g R' rho v' tau ra := by
  have hDg : 0 < D + g := by linarith
  rw [penmanCombination_real', penmanCombination_real']
  apply add_le_add
  · simp only [equilibriumEvaporation_real]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hRR hD
  · exact penmanAerodynamicTerm_mono_vpd hrho htau hra hDg hvv

/-- M: strictly increasing in the net radiation when `Δ > 0`, and in the vapour pressure deficit
when `ρ_a τ > 0`. -/
theorem penmanCombination_strictMono {D g rho tau ra : ℝ} (hD : 0 ≤ D) (hg : 0 < g)
    (hra : 0 < ra) :
    (0 < D → ∀ v, StrictMono (fun R => penmanCombination D g R rho v tau ra)) ∧
      (0 < rho → 0 < tau → ∀ R, StrictMono (fun v => penmanCombination D g R rho v tau ra)) := by
  have hDg : 0 < D + g := by linarith
  constructor
  · intro hD' v a b hab
    simp only [penmanCombination_real]
    apply add_lt_add_of_lt_of_le _ le_rfl
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_left hab hD'
  · intro hrho htau R a b hab
    simp only [penmanCombination_real]
    apply add_lt_add_of_le_of_lt le_rfl
    apply div_lt_div_of_pos_right _ (by positivity)
    have : 0 < rho * 1013 := by positivity
    have := mul_lt_mul_of_pos_left hab this
    exact mul_lt_mul_of_pos_right this htau

/-- SDR-068 A: PET_topo is 0 when the step's mean temperature is at or below 0 °C. -/
theorem petPenman_of_nonpos {T D g R rho v tau ra : ℝ} (hT : T ≤ 0) :
    petPenman T D g R rho v tau ra = 0 := by
  rw [petPenman_real, ite_eq_left hT]

/-- SDR-068 A: above 0 °C it is the approved combination form (SDR-008 A). -/
theorem petPenman_of_pos {T D g R rho v tau ra : ℝ} (hT : 0 < T) :
    petPenman T D g R rho v tau ra = penmanCombination D g R rho v tau ra := by
  rw [petPenman_real, ite_eq_right (not_le.mpr hT)]

/-- B (SDR-068 A): non-negative at every temperature on the row domain. -/
theorem petPenman_nonneg {T D g R rho v tau ra : ℝ} (hR : 0 ≤ R) (hv : 0 ≤ v) (hrho : 0 ≤ rho)
    (htau : 0 ≤ tau) (hD : 0 ≤ D) (hg : 0 < g) (hra : 0 < ra) :
    0 ≤ petPenman T D g R rho v tau ra := by
  rcases le_or_gt T 0 with h | h
  · rw [petPenman_of_nonpos h]
  · rw [petPenman_of_pos h]; exact penmanCombination_nonneg hR hv hrho htau hD hg hra

/-- M (SDR-068 A): monotone in the net radiation and the vapour pressure deficit at every
temperature. -/
theorem petPenman_mono {T D g R R' rho v v' tau ra : ℝ} (hD : 0 ≤ D) (hg : 0 < g)
    (hrho : 0 ≤ rho) (htau : 0 ≤ tau) (hra : 0 < ra) (hRR : R ≤ R') (hvv : v ≤ v') :
    petPenman T D g R rho v tau ra ≤ petPenman T D g R' rho v' tau ra := by
  rcases le_or_gt T 0 with h | h
  · rw [petPenman_of_nonpos h, petPenman_of_nonpos h]
  · rw [petPenman_of_pos h, petPenman_of_pos h]
    exact penmanCombination_mono hD hg hrho htau hra hRR hvv

/-! ## `pet.penman_open_water_shuttleworth` (reference; not adopted) -/

/-- W: for `Δ + γ ≠ 0` the divisions are true divisions (`λ = 2.45`). -/
theorem penmanOpenWater_mul_denom {D g R U Dv : ℝ} (h : D + g ≠ 0) :
    penmanOpenWater D g R U Dv * (D + g) = D * R + g * (6.43 * (1 + 0.536 * U) * Dv / 2.45) := by
  rw [penmanOpenWater_real]
  field_simp
  norm_num
  ring

/-- B: non-negative inputs (`Δ ≥ 0`, `γ > 0`) give `E_p ≥ 0`. -/
theorem penmanOpenWater_nonneg {D g R U Dv : ℝ} (hD : 0 ≤ D) (hg : 0 < g) (hR : 0 ≤ R)
    (hU : 0 ≤ U) (hDv : 0 ≤ Dv) : 0 ≤ penmanOpenWater D g R U Dv := by
  have : 0 < D + g := by linarith
  rw [penmanOpenWater_real]; positivity

/-- L: `D = 0` leaves the equilibrium term; `U₂ = 0` leaves the wind function 6.43. -/
theorem penmanOpenWater_limits (D g R U Dv : ℝ) :
    penmanOpenWater D g R U 0 = D / (D + g) * R ∧
      penmanOpenWater D g R 0 Dv = D / (D + g) * R + g / (D + g) * (6.43 * Dv / 2.45) := by
  constructor
  · rw [penmanOpenWater_real]; ring
  · rw [penmanOpenWater_real]; norm_num

/-- E: coefficient consistency of the resistance form and the Shuttleworth wind function:
`|1.2 · 1.013e-3 · 86400 / (4.72 ln²(2/0.00137)) / (6.43 · 0.0665) - 1| < 0.03`. -/
theorem penmanOpenWater_coefficient_consistency :
    |1.2 * 1.013e-3 * 86400 / (4.72 * Real.log (2 / 0.00137) ^ 2) / (6.43 * 0.0665) - 1| < 0.03 := by
  obtain ⟨h1, h2⟩ := log_published_ratio_bounds
  set L := Real.log (2 / 0.00137)
  have hL : 0 < L := by linarith
  have hsq1 : (7.2860 : ℝ) ^ 2 < L ^ 2 := by gcongr
  have hsq2 : L ^ 2 < (7.2862 : ℝ) ^ 2 := by gcongr
  have e : 1.2 * 1.013e-3 * 86400 / (4.72 * L ^ 2) / (6.43 * 0.0665) =
      (1.2 * 1.013e-3 * 86400 / (4.72 * 6.43 * 0.0665)) / L ^ 2 := by
    rw [div_div, div_div]; ring
  rw [e, abs_lt]
  have hL2 : 0 < L ^ 2 := by positivity
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hL2]; norm_num at hsq2 ⊢; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hL2]; norm_num at hsq1 ⊢; nlinarith

/-! ## `pet.priestley_taylor` (documented only) -/

/-- W: for `Δ + γ ≠ 0` the division is a true division (`λ = 2.45`). -/
theorem priestleyTaylor_mul_denom {a D g A : ℝ} (h : D + g ≠ 0) :
    priestleyTaylor a D g A * (2.45 * (D + g)) = a * D * A := by
  rw [priestleyTaylor_real, show (2.45 : ℝ) = 245 / 100 by norm_num]
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)

/-- E: Priestley-Taylor is `α` times the equilibrium term; `equilibriumEvaporation` takes
`R_n - G` in J m⁻² with `λ = 2.45e6` J kg⁻¹, so `A` (MJ m⁻²) enters as `10⁶ A`. -/
theorem priestleyTaylor_eq_alpha_equilibrium (a D g A : ℝ) :
    priestleyTaylor a D g A = a * equilibriumEvaporation D g (1e6 * A) := by
  rw [priestleyTaylor_real, equilibriumEvaporation_real]
  rcases eq_or_ne (D + g) 0 with h | h
  · simp [h]
  · field_simp; norm_num; ring

/-- B: `α, Δ ≥ 0`, `γ > 0`, `A ≥ 0` give `0 ≤ PET ≤ α A / λ`. -/
theorem priestleyTaylor_bounds {a D g A : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hg : 0 < g)
    (hA : 0 ≤ A) : 0 ≤ priestleyTaylor a D g A ∧ priestleyTaylor a D g A ≤ a * A / 2.45 := by
  rw [priestleyTaylor_real]
  have hDg : 0 < D + g := by linarith
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ a * A := mul_nonneg ha hA
    have : a * D * A ≤ a * A * (D + g) := by nlinarith
    nlinarith

/-- M: strictly decreasing in `γ > 0` for `α, Δ, A > 0`; hence the docs' `γ = 0.665` gives a
strictly smaller value than `γ = 0.0665`. -/
theorem priestleyTaylor_strictAntiOn_gamma {a D A : ℝ} (ha : 0 < a) (hD : 0 < D) (hA : 0 < A) :
    StrictAntiOn (fun g => priestleyTaylor a D g A) (Set.Ioi 0) ∧
      priestleyTaylor a D 0.665 A < priestleyTaylor a D 0.0665 A := by
  have hs : StrictAntiOn (fun g => priestleyTaylor a D g A) (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    simp only [priestleyTaylor_real]
    apply div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  exact ⟨hs, hs (by norm_num : (0 : ℝ) < 0.0665) (by norm_num : (0 : ℝ) < 0.665) (by norm_num)⟩

/-! ## `pet.penman_monteith` (EEMT_TOPO-VEG, experimental per SDR-050) -/

/-- W: `r_a > 0`, `r_s ≥ 0`, `Δ > 0`, `γ > 0` make the denominator positive. -/
theorem penmanMonteith_denom_pos {D g ra rs : ℝ} (hra : 0 < ra) (hrs : 0 ≤ rs) (hD : 0 < D)
    (hg : 0 < g) : 0 < D + g * (1 + rs / ra) := by
  positivity

/-- B: `R_n - G ≥ 0`, VPD `≥ 0`, `ρ_a ≥ 0` give `λET ≥ 0` (on the W domain). -/
theorem penmanMonteith_nonneg {D g A rho v ra rs : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hrho : 0 ≤ rho)
    (hra : 0 < ra) (hrs : 0 ≤ rs) (hD : 0 < D) (hg : 0 < g) :
    0 ≤ penmanMonteith D g A rho v ra rs := by
  rw [penmanMonteith_real]; positivity

/-- M: for a positive numerator, strictly decreasing in `r_s ≥ 0`. -/
theorem penmanMonteith_strictAntiOn_rs {D g A rho v ra : ℝ} (hn : 0 < D * A + rho * 1013 * v / ra)
    (hra : 0 < ra) (hD : 0 < D) (hg : 0 < g) :
    StrictAntiOn (fun rs => penmanMonteith D g A rho v ra rs) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [penmanMonteith_real]
  apply div_lt_div_of_pos_left hn (by positivity)
  have : x / ra < y / ra := div_lt_div_of_pos_right hxy hra
  nlinarith

/-- L: `r_s = 0` gives the Penman combination form `(Δ A + ρ_a c_p VPD / r_a) / (Δ + γ)`. -/
theorem penmanMonteith_rs_zero (D g A rho v ra : ℝ) :
    penmanMonteith D g A rho v ra 0 = (D * A + rho * 1013 * v / ra) / (D + g) := by
  rw [penmanMonteith_real]; simp

/-! ## `pet.fao56_reference_et0` (documented only) -/

/-- W: `T > -273`, `u₂ ≥ 0`, `Δ > 0`, `γ > 0` make both denominators positive. -/
theorem fao56ReferenceEt0_denoms_pos {D g T u : ℝ} (hT : -273 < T) (hu : 0 ≤ u) (hD : 0 < D)
    (hg : 0 < g) : 0 < T + 273 ∧ 0 < D + g * (1 + 0.34 * u) := by
  constructor
  · linarith
  · positivity

/-- B: with `R_n - G ≥ 0` and `e_s - e_a ≥ 0` (on the W domain) `ET_o ≥ 0`. -/
theorem fao56ReferenceEt0_nonneg {D g R T u v : ℝ} (hR : 0 ≤ R) (hv : 0 ≤ v) (hT : -273 < T)
    (hu : 0 ≤ u) (hD : 0 < D) (hg : 0 < g) : 0 ≤ fao56ReferenceEt0 D g R T u v := by
  have : 0 < T + 273 := by linarith
  rw [fao56ReferenceEt0_real]; positivity

/-- E: provenance of the rounded coefficients (rational arithmetic): 900 for
`0.622 · 86400 / (1.01 · 0.287 · 208)` (= 891.3), 0.34 for `70/208` (= 0.3365) and 0.408 for
`1/2.45`. No exact equality with `penmanMonteith` is claimed. -/
theorem fao56ReferenceEt0_coefficients :
    |0.622 * 86400 / (1.01 * 0.287 * 208) - 900| < (9 : ℝ) ∧ |70 / 208 - 0.34| < (0.0035 : ℝ) ∧
      |1 / 2.45 - 0.408| < (2e-4 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end EEMT
