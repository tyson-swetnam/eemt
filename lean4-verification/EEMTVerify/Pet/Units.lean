-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
import EEMTVerify.Pet.Penman
import EEMTVerify.Units.SI
/-!
# Unit bridges for the `pet` family

Each `fooQ` takes typed quantities (`EEMTVerify.Units`) and returns a typed quantity; the
dimension of every product and quotient is checked by `decide` in `Qty.cast`. The unit bridge
`foo_units` says that, read in the row's units, `fooQ` is the kernel `foo`.

SDR-008f A: the Penman numerator adds `Δ (R_n - G)` with `R_n - G` a total per period (J m⁻²) to
the ventilation term `ρ_a c_p (e_s - e_a) τ / r_a`, which is a total only because of `τ`.
`penman_rate_total_dims_differ` and the `#guard_msgs` test below show that the dimension check
rejects a per-second rate (W m⁻²) in place of the total.
-/
namespace EEMT.Pet.U
open EEMT EEMT.Units

/-- mm day⁻¹ -/
noncomputable def mmPerDay : Unit (Dim.length - Dim.time) := millimeter / day
/-- the linear Hamon coefficient unit, mm day⁻¹ K kPa⁻¹ h⁻¹ -/
noncomputable def hamonLinCoefU :
    Unit (Dim.length - Dim.time + Dim.temp - Dim.pressure - Dim.time) :=
  millimeter / day * kelvin / kilopascal / hour
/-- the quadratic Hamon coefficient unit, mm day⁻¹ K kPa⁻¹ h⁻² -/
noncomputable def hamonQuadCoefU :
    Unit (Dim.length - Dim.time + Dim.temp - Dim.pressure - Dim.time - Dim.time) :=
  millimeter / day * kelvin / kilopascal / hour / hour
/-- kPa K⁻¹ -/
noncomputable def kPaPerK : Unit (Dim.pressure - Dim.temp) := kilopascal / kelvin
/-- s m⁻¹ -/
noncomputable def sPerM : Unit (Dim.time - Dim.length) := second / meter
/-- J kg⁻¹ K⁻¹ -/
noncomputable def jPerKgK : Unit (Dim.specificEnergy - Dim.temp) := jPerKg / kelvin

/-- `c_p = 1013` J kg⁻¹ K⁻¹ -/
noncomputable def cpAir : Qty (Dim.specificEnergy - Dim.temp) := Qty.of 1013 jPerKgK
/-- `λ = 2.45e6` J kg⁻¹ -/
noncomputable def lambdaV : Qty Dim.specificEnergy := Qty.of 2450000 jPerKg

/-- Dimension of each Penman numerator term: (kPa K⁻¹)(J m⁻²). -/
abbrev dPenmanNum : Dim := ⟨-1, 2, -4, -1⟩

/-! ## Hamon -/

/-- `29.8 [mm day⁻¹ K kPa⁻¹ h⁻¹] · D [h] · e_s [kPa] / T [K, offset 273.2]`. -/
noncomputable def hamonDailyQ (D : Qty Dim.time) (e : Qty Dim.pressure) (Tk : Qty Dim.temp) :
    Qty (Dim.length - Dim.time) :=
  (Qty.of 29.8 hamonLinCoefU * D * e / Tk).cast

/-- U (`pet.hamon_daily`): on the active branch the kernel is the quantity
`coefficient · D · e_s / T` read in mm day⁻¹, with `T` the kelvin value `T + 273.2`. -/
@[eemt_unit_bridge] theorem hamonDaily_units {D e T : ℝ} (he : 0 < e) :
    (hamonDailyQ (Qty.of D hour) (Qty.of e kilopascal) (Qty.of (T + 273.2) kelvin)).valIn
      mmPerDay = hamonDaily D e T := by
  simp only [hamonDailyQ, Qty.cast, Qty.valIn, Qty.div_si, Qty.mul_si, Qty.of_si, mmPerDay,
    hamonLinCoefU, Unit.div_factor, Unit.mul_factor, millimeter, day, kelvin, kilopascal, hour]
  rw [hamonDaily_real, ite_eq_left he, show (273.2 : ℝ) = 2732 / 10 by norm_num]
  field_simp
  norm_num
  ring

/-- `2.1 [mm day⁻¹ K kPa⁻¹ h⁻²] · H² [h²] · e_s [kPa] / T [K, offset 273.2]`. -/
noncomputable def hamonHaithShoemakerQ (H : Qty Dim.time) (e : Qty Dim.pressure)
    (Tk : Qty Dim.temp) : Qty (Dim.length - Dim.time) :=
  (Qty.of 2.1 hamonQuadCoefU * (H * H) * e / Tk).cast

/-- U (`pet.hamon_1961_haith_shoemaker`): the kernel is the quantity
`coefficient · H² · e_s / T` read in mm day⁻¹. -/
@[eemt_unit_bridge] theorem hamonHaithShoemaker_units (H e T : ℝ) :
    (hamonHaithShoemakerQ (Qty.of H hour) (Qty.of e kilopascal)
      (Qty.of (T + 273.2) kelvin)).valIn mmPerDay = hamonHaithShoemaker H e T := by
  simp only [hamonHaithShoemakerQ, Qty.cast, Qty.valIn, Qty.div_si, Qty.mul_si, Qty.of_si,
    mmPerDay, hamonQuadCoefU, Unit.div_factor, Unit.mul_factor, millimeter, day, kelvin,
    kilopascal, hour]
  rw [hamonHaithShoemaker_real, show (273.2 : ℝ) = 2732 / 10 by norm_num]
  field_simp
  norm_num
  ring

/-- `(mm day⁻¹) · day = mm`. -/
noncomputable def hamonPeriodQ (n : Qty Dim.time) (x : Qty (Dim.length - Dim.time)) :
    Qty Dim.length :=
  (x * n).cast

/-- U (`pet.hamon_period`): a rate in mm day⁻¹ times a number of days is a depth in mm. -/
@[eemt_unit_bridge] theorem hamonPeriod_units (n x : ℝ) :
    (hamonPeriodQ (Qty.of n day) (Qty.of x mmPerDay)).valIn millimeter = hamonPeriod n x := by
  simp only [hamonPeriodQ, Qty.cast, Qty.valIn, Qty.mul_si, Qty.of_si, mmPerDay,
    Unit.div_factor, millimeter, day]
  rw [hamonPeriod_real]
  field_simp

/-! ## Penman -/

/-- `Δ (R_n - G) / (λ (Δ + γ))` on quantities. -/
noncomputable def equilibriumEvaporationQ (D g : Qty (Dim.pressure - Dim.temp))
    (R : Qty Dim.energyPerArea) : Qty Dim.arealMass :=
  ((D * R : Qty dPenmanNum) / (lambdaV * (D + g))).cast

/-- U (`pet.equilibrium_evaporation`): `(kPa K⁻¹)(J m⁻²) / ((J kg⁻¹)(kPa K⁻¹)) = kg m⁻²`; the
kernel is that quantity in kg m⁻², which is the depth in mm of water (ρ_w = 1000 kg m⁻³). -/
@[eemt_unit_bridge] theorem equilibriumEvaporation_units (D g R : ℝ) :
    (equilibriumEvaporationQ (Qty.of D kPaPerK) (Qty.of g kPaPerK) (Qty.of R jPerM2)).valIn
        kgPerM2 = equilibriumEvaporation D g R ∧
      (rhoWater * Qty.of (equilibriumEvaporation D g R) millimeter : Qty Dim.arealMass).valIn
        kgPerM2 = equilibriumEvaporation D g R := by
  refine ⟨?_, mm_water_eq_kg_per_m2 _⟩
  simp only [equilibriumEvaporationQ, Qty.cast, Qty.valIn, Qty.div_si, Qty.mul_si, Qty.add_si,
    Qty.of_si, lambdaV, kPaPerK, jPerKg, jPerM2, kgPerM2, Unit.div_factor, Unit.mul_factor,
    kilopascal, kelvin, joule, kilogram, meter]
  rw [equilibriumEvaporation_real]
  rcases eq_or_ne (D + g) 0 with h | h
  · have : g = -D := by linarith
    subst this; simp
  · field_simp

/-- `ρ_a c_p (e_s - e_a) τ / (r_a λ (Δ + γ))` on quantities. -/
noncomputable def penmanAerodynamicTermQ (rho : Qty Dim.density) (v : Qty Dim.pressure)
    (tau : Qty Dim.time) (ra : Qty (Dim.time - Dim.length)) (D g : Qty (Dim.pressure - Dim.temp)) :
    Qty Dim.arealMass :=
  ((rho * cpAir * v * tau / ra : Qty dPenmanNum) / (lambdaV * (D + g))).cast

/-- U (`pet.penman_aerodynamic_term`):
`(kg m⁻³)(J kg⁻¹ K⁻¹)(kPa)(s) / ((s m⁻¹)(J kg⁻¹)(kPa K⁻¹)) = kg m⁻²`. -/
@[eemt_unit_bridge] theorem penmanAerodynamicTerm_units (rho v tau ra D g : ℝ) :
    (penmanAerodynamicTermQ (Qty.of rho kgPerM3) (Qty.of v kilopascal) (Qty.of tau second)
      (Qty.of ra sPerM) (Qty.of D kPaPerK) (Qty.of g kPaPerK)).valIn kgPerM2 =
      penmanAerodynamicTerm rho v tau ra D g := by
  simp only [penmanAerodynamicTermQ, Qty.cast, Qty.valIn, Qty.div_si, Qty.mul_si, Qty.add_si,
    Qty.of_si, cpAir, lambdaV, jPerKgK, kPaPerK, sPerM, jPerKg, kgPerM3, kgPerM2,
    Unit.div_factor, Unit.mul_factor, kilopascal, kelvin, joule, kilogram, meter, second]
  rw [penmanAerodynamicTerm_real]
  rcases eq_or_ne (D + g) 0 with h | h
  · have : g = -D := by linarith
    subst this; simp
  rcases eq_or_ne ra 0 with h' | h'
  · subst h'; simp
  field_simp

/-- `(Δ (R_n - G) + ρ_a c_p (e_s - e_a) τ / r_a) / (λ (Δ + γ))`: both numerator terms are cast
to the same dimension `dPenmanNum` (checked by `decide`), then added. -/
noncomputable def penmanCombinationQ (D g : Qty (Dim.pressure - Dim.temp))
    (R : Qty Dim.energyPerArea) (rho : Qty Dim.density) (v : Qty Dim.pressure) (tau : Qty Dim.time)
    (ra : Qty (Dim.time - Dim.length)) : Qty Dim.arealMass :=
  let radiation : Qty dPenmanNum := (D * R).cast
  let ventilation : Qty dPenmanNum := (rho * cpAir * v * tau / ra).cast
  ((radiation + ventilation) / (lambdaV * (D + g))).cast

/-- U (`pet.penman_combination`, SDR-008f A, positive form): with `R_n - G` a total per period
(J m⁻²) and `τ` in s, both numerator terms have the dimension of (kPa K⁻¹)(J m⁻²) and the result
is kg m⁻² (= mm); read in those units it is the kernel. -/
@[eemt_unit_bridge] theorem penmanCombination_units (D g R rho v tau ra : ℝ) :
    (penmanCombinationQ (Qty.of D kPaPerK) (Qty.of g kPaPerK) (Qty.of R jPerM2)
      (Qty.of rho kgPerM3) (Qty.of v kilopascal) (Qty.of tau second) (Qty.of ra sPerM)).valIn
      kgPerM2 = penmanCombination D g R rho v tau ra := by
  rw [penmanCombination_eq_oneFraction, penmanCombinationOneFraction_real]
  simp only [penmanCombinationQ, Qty.cast, Qty.valIn, Qty.div_si, Qty.mul_si, Qty.add_si,
    Qty.of_si, cpAir, lambdaV, jPerKgK, kPaPerK, sPerM, jPerKg, jPerM2, kgPerM3, kgPerM2,
    Unit.div_factor, Unit.mul_factor, kilopascal, kelvin, joule, kilogram, meter, second]
  rcases eq_or_ne (D + g) 0 with h | h
  · have : g = -D := by linarith
    subst this; simp
  rcases eq_or_ne ra 0 with h' | h'
  · subst h'; simp
    rw [show D * 1000 + g * 1000 = (D + g) * 1000 by ring]
    field_simp
  field_simp

/-- U (`pet.penman_combination`, SDR-008f A, rejection): `Δ` times a per-second rate (W m⁻²)
does not have the dimension of the per-period numerator, so it cannot be added to the
ventilation term; the legacy line (reemt.sh:181) and the supplement's printed Eq. 2 do exactly
that. -/
theorem penman_rate_total_dims_differ :
    Dim.pressure - Dim.temp + Dim.energyFlux ≠ dPenmanNum ∧
      Dim.pressure - Dim.temp + Dim.energyPerArea = dPenmanNum := by
  decide

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: Tactic `decide` proved that the proposition
  Dim.pressure - Dim.temp + Dim.energyFlux = dPenmanNum
is false
-/
#guard_msgs in
noncomputable example (D : Qty (Dim.pressure - Dim.temp)) (Rrate : Qty Dim.energyFlux) :
    Qty dPenmanNum := (D * Rrate).cast

end EEMT.Pet.U
