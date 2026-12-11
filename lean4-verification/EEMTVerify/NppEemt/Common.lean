-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTVerify.Units.SI
import EEMTVerify.Units.Temperature
/-!
# `npp_eemt` family: helpers over ℝ

Bridges of the family's generic helpers (`fmax`, `fmin`, `sumL`) to Mathlib's `max`, `min` and
`List.sum`; small list-sum lemmas (proved here by induction so that they do not depend on where
Mathlib or core keep theirs); and the units the family needs beyond `EEMTVerify.Units.SI`
(family-local names, so that other families' additions cannot collide). Everything here is a
helper and is not counted as a theorem.
-/
namespace EEMT.NppEemt
open EEMT.Units

@[eemt_helper] theorem fmax_real (a b : ℝ) : fmax a b = max a b := by
  show (if a < b then b else a) = max a b
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

@[eemt_helper] theorem fmin_real (a b : ℝ) : fmin a b = min a b := by
  show (if a < b then a else b) = min a b
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

@[eemt_helper] theorem foldl_add_real (acc : ℝ) (ys : List ℝ) :
    ys.foldl (· + ·) acc = acc + ys.sum := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

@[eemt_helper] theorem sumL_real (xs : List ℝ) : sumL xs = xs.sum := by
  show xs.foldl (· + ·) (0.0 : ℝ) = xs.sum
  rw [foldl_add_real]; norm_num

/-! ## List sums -/

section ListSum
variable {ι : Type}

@[eemt_helper] theorem sum_map_nonneg {l : List ι} {f : ι → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    linarith

@[eemt_helper] theorem sum_map_le {l : List ι} {f g : ι → ℝ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    linarith

@[eemt_helper] theorem sum_map_lt {l : List ι} {f g : ι → ℝ} (h : ∀ x ∈ l, f x ≤ g x)
    (hlt : ∃ x ∈ l, f x < g x) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hlt
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have hle := sum_map_le (fun x hx => h x (List.mem_cons_of_mem a hx))
    rcases hlt with ⟨x, hx, hfx⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith
    · have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) ⟨x, hx', hfx⟩
      linarith

@[eemt_helper] theorem sum_map_eq_iff {l : List ι} {f g : ι → ℝ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum = (l.map g).sum ↔ ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have ha := h a (by simp)
    have hle := sum_map_le (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    constructor
    · intro heq
      have h1 : f a = g a := by linarith
      have h2 : (l.map f).sum = (l.map g).sum := by linarith
      exact ⟨h1, ih'.mp h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, ih'.mpr h2]

@[eemt_helper] theorem sum_map_eq_zero_iff {l : List ι} {f : ι → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) :
    (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have ha := h a (by simp)
    have hl := sum_map_nonneg (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    constructor
    · intro h0
      have h1 : f a = 0 := by linarith
      have h2 : (l.map f).sum = 0 := by linarith
      exact ⟨h1, ih'.mp h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, ih'.mpr h2]; simp

@[eemt_helper] theorem sum_map_add {l : List ι} (f g : ι → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

@[eemt_helper] theorem sum_map_mul_right {l : List ι} (f : ι → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

@[eemt_helper] theorem sum_map_div_right {l : List ι} (f : ι → ℝ) (c : ℝ) :
    (l.map fun x => f x / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

@[eemt_helper] theorem sum_map_congr {l : List ι} {f g : ι → ℝ} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

end ListSum

/-! ## Units used by the family -/

/-- J kg⁻¹ K⁻¹ = m² s⁻² Θ⁻¹ (specific heat). -/
abbrev specificHeat : Dim := ⟨2, 0, -2, -1⟩
/-- m s⁻² -/
abbrev accel : Dim := ⟨1, 0, -2, 0⟩
/-- m s⁻¹ -/
abbrev velocity : Dim := ⟨1, 0, -1, 0⟩
/-- m⁻² s⁻¹ (a molar flux with the mole read as a pure number). -/
abbrev countFlux : Dim := ⟨-2, 0, -1, 0⟩

/-- g m⁻² (an NPP amount per period). -/
noncomputable def gPerM2 : Unit Dim.arealMass := gram / (meter * meter)
/-- kg m⁻² yr⁻¹ -/
noncomputable def kgPerM2PerYr : Unit Dim.massFlux := kilogram / (meter * meter) / year365
/-- kg m⁻² s⁻¹ -/
noncomputable def kgPerM2PerS : Unit Dim.massFlux := kilogram / (meter * meter) / second
/-- MJ m⁻² yr⁻¹ (as a flux) -/
noncomputable def mjPerM2PerYr : Unit Dim.energyFlux := megajoule / (meter * meter) / year365
/-- J kg⁻¹ K⁻¹ -/
noncomputable def jPerKgK : Unit specificHeat := joule / kilogram / kelvin
/-- m s⁻² -/
noncomputable def mPerS2 : Unit accel := meter / (second * second)
/-- m s⁻¹ -/
noncomputable def mPerS : Unit velocity := meter / second
/-- mol m⁻² s⁻¹, the mole read as a pure number. -/
noncomputable def molPerM2PerS : Unit countFlux := ⟨1, one_pos⟩
/-- J mol⁻¹, the mole read as a pure number. -/
noncomputable def jPerMol : Unit Dim.energy := joule

/-- `h_BIO = 22 MJ kg⁻¹` (SDR-004 A). -/
noncomputable def hBioQ : Qty Dim.specificEnergy := Qty.of 22000000 jPerKg
/-- `c_w = 4180 J kg⁻¹ K⁻¹` (SDR-005 A). -/
noncomputable def cWaterQ : Qty specificHeat := Qty.of 4180 jPerKgK
/-- `g = 9.81 m s⁻²`. -/
noncomputable def gravQ : Qty accel := Qty.of 9.81 mPerS2

/-- 1 W m⁻² sustained over a 365-day year is 31.536 MJ m⁻² yr⁻¹ (SDR-023 A; canonical row
`time.flux_to_period_energy`, used here by `npp_eemt.regime_threshold`). -/
@[eemt_unit_bridge] theorem wPerM2_in_mjPerM2PerYr (x : ℝ) :
    (Qty.of x wPerM2).valIn mjPerM2PerYr = 31.536 * x := by
  simp only [wPerM2, mjPerM2PerYr, watt, megajoule, meter, year365, Qty.valIn, Qty.of_si,
    Unit.mul_factor, Unit.div_factor]
  ring

end EEMT.NppEemt
