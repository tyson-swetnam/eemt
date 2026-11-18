-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
import EEMTVerify.Pet.Penman
import EEMTVerify.Pet.Radiation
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

SDR-008h → SDR-008 handoff (`petTopoPeriodQ`): the FAO-56 Eq. 39 net longwave is a daily rate
(MJ m⁻² day⁻¹) and becomes a period total only through the number of days `n` (a `Qty` of time);
the radiation enters the Penman numerator as a total per area, so `Qty.of _ mjPerM2` meets the
J m⁻² of `penmanCombinationQ` with no hand-written 1e6; `τ` is the same `n`. A missing `× n` does
not elaborate (`pet_topo_longwave_rate_total_dims_differ` and the second `#guard_msgs` test).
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

/-! ## Radiation, resistance and the composed PET_topo -/

/-- m s⁻¹ -/
noncomputable def mPerS : Unit (Dim.length - Dim.time) := meter / second
/-- MJ m⁻² day⁻¹ -/
noncomputable def mjPerM2PerDay : Unit (Dim.energyPerArea - Dim.time) := mjPerM2 / day
/-- the unit of σ in FAO-56 Eq. 39, MJ m⁻² day⁻¹ K⁻⁴ -/
noncomputable def sigmaU := mjPerM2PerDay / (kelvin * kelvin * kelvin * kelvin)

/-- FAO-56 Eq. 39 on quantities: `σ [MJ m⁻² day⁻¹ K⁻⁴] · (T_max⁴ + T_min⁴)/2 [K⁴]` times the
dimensionless humidity factor (with `e_a` read in kPa, the unit of the empirical 0.34, 0.14) and
cloud factor. The result is a rate per day. -/
noncomputable def netLongwaveFaoQ (Tx Tn : Qty Dim.temp) (ea : Qty Dim.pressure) (r : ℝ) :
    Qty (Dim.energyPerArea - Dim.time) :=
  (netLongwaveHumidityTerm (ea.valIn kilopascal) * netLongwaveCloudTerm r) •
    (Qty.of 4.903e-9 sigmaU * ((1 / 2 : ℝ) • (Tx * Tx * Tx * Tx + Tn * Tn * Tn * Tn))).cast

/-- The Eq. 39 rate times a duration, as a total per area. -/
@[eemt_helper] theorem netLongwaveFaoQ_period (a b ea r n : ℝ) :
    ((netLongwaveFaoQ (Qty.of a kelvin) (Qty.of b kelvin) (Qty.of ea kilopascal) r * Qty.of n day).cast :
        Qty Dim.energyPerArea) = Qty.of (n * netLongwaveFao a b ea r) mjPerM2 := by
  ext
  simp only [netLongwaveFaoQ, Qty.valIn_of]
  simp only [Qty.cast, Qty.mul_si, Qty.smul_si, Qty.add_si,
    Qty.of_si, sigmaU, mjPerM2PerDay, mjPerM2, Unit.mul_factor, Unit.div_factor, megajoule, day,
    kelvin, meter]
  rw [netLongwaveFao_real', netLongwaveTempTerm_real, show (4.903e-9 : ℝ) = 4903 / 10 ^ 12 by norm_num]
  field_simp

/-- U (`pet.net_longwave_fao56`): the kernel is the quantity read in MJ m⁻² day⁻¹ (temperatures
in K, `e_a` in kPa), and over `n` days the total is `n` times the kernel in MJ m⁻². -/
@[eemt_unit_bridge] theorem netLongwaveFao_units (a b ea r : ℝ) :
    (netLongwaveFaoQ (Qty.of a kelvin) (Qty.of b kelvin) (Qty.of ea kilopascal) r).valIn
        mjPerM2PerDay = netLongwaveFao a b ea r ∧
      ∀ n : ℝ, ((netLongwaveFaoQ (Qty.of a kelvin) (Qty.of b kelvin) (Qty.of ea kilopascal) r *
          Qty.of n day).cast : Qty Dim.energyPerArea).valIn mjPerM2 = n * netLongwaveFao a b ea r := by
  refine ⟨?_, fun n => by rw [netLongwaveFaoQ_period, Qty.valIn_of]⟩
  simp only [netLongwaveFaoQ, Qty.valIn_of]
  simp only [Qty.cast, Qty.valIn, Qty.mul_si, Qty.smul_si,
    Qty.add_si, Qty.of_si, sigmaU, mjPerM2PerDay, mjPerM2, Unit.mul_factor, Unit.div_factor,
    megajoule, day, kelvin, meter]
  rw [netLongwaveFao_real', netLongwaveTempTerm_real, show (4.903e-9 : ℝ) = 4903 / 10 ^ 12 by norm_num]
  field_simp

/-- `(1 - α) S` on a total per area. -/
noncomputable def netShortwaveQ (S : Qty Dim.energyPerArea) (a : ℝ) : Qty Dim.energyPerArea :=
  (1 - a) • S

/-- U (`pet.net_shortwave_radiation`): in any unit `u` of energy per area the kernel is
`(1 - α) S` read in `u` (one energy unit per period for `S` and the result). -/
@[eemt_unit_bridge] theorem netShortwave_units (S a : ℝ) (u : Unit Dim.energyPerArea) :
    (netShortwaveQ (Qty.of S u) a).valIn u = netShortwave S a := by
  have := u.pos.ne'
  simp only [netShortwaveQ, Qty.valIn, Qty.smul_si, Qty.of_si]
  rw [netShortwave_real]
  field_simp

/-- `max(0, (1 - α) S + L_n)` on totals per area. -/
noncomputable def netRadiationQ (S : Qty Dim.energyPerArea) (a : ℝ) (L : Qty Dim.energyPerArea) :
    Qty Dim.energyPerArea :=
  if ((1 - a) • S + L).si < 0 then 0 else (1 - a) • S + L

/-- The same as a quantity identity. -/
@[eemt_helper] theorem netRadiationQ_of (S a L : ℝ) (u : Unit Dim.energyPerArea) :
    netRadiationQ (Qty.of S u) a (Qty.of L u) = Qty.of (netRadiation S a L) u := by
  have hu := u.pos
  ext
  simp only [netRadiationQ, Qty.of_si]
  rw [netRadiation_real]
  have e : ((1 - a) • Qty.of S u + Qty.of L u).si = ((1 - a) * S + L) * u.factor := by
    simp only [Qty.add_si, Qty.smul_si, Qty.of_si]; ring
  rw [apply_ite Qty.si, e]
  split_ifs with h1 h2 h2
  · show (0 : ℝ) = 0 * u.factor
    ring
  · exact absurd h1 (not_lt.mpr (mul_nonneg (not_lt.mp h2) hu.le))
  · exact absurd (mul_neg_of_neg_of_pos h2 hu) h1
  · rfl

/-- U (`pet.net_radiation`): with `S` and `L_n` in one unit `u` of energy per area (MJ m⁻² per
period in the pipeline), `R_n` is the kernel read in the same unit: the kernel is unit-consistent
for any such unit, and only for totals of the same period. -/
@[eemt_unit_bridge] theorem netRadiation_units (S a L : ℝ) (u : Unit Dim.energyPerArea) :
    (netRadiationQ (Qty.of S u) a (Qty.of L u)).valIn u = netRadiation S a L := by
  rw [netRadiationQ_of, Qty.valIn_of]

/-- `4.72 [s m⁻¹] (ln(z_m/z_0))² / (1 + 0.536 [s m⁻¹] U_z)`: the logarithm takes the ratio of two
lengths (dimensionless, so any length unit), the wind coefficient carries s m⁻¹. -/
noncomputable def aeroResistanceOpenWaterQ (zm z0 : Qty Dim.length) (U : Qty (Dim.length - Dim.time)) :
    Qty (Dim.time - Dim.length) :=
  (Real.log (zm.si / z0.si) ^ 2) •
    (Qty.of 4.72 sPerM / ((⟨1⟩ : Qty Dim.one) + (Qty.of 0.536 sPerM * U).cast)).cast

/-- U (`pet.aero_resistance_open_water`): with the heights in any one length unit and `U_z` in
m s⁻¹, the kernel is the quantity read in s m⁻¹. -/
@[eemt_unit_bridge] theorem aeroResistanceOpenWater_units (zm z0 U : ℝ) (u : Unit Dim.length) :
    (aeroResistanceOpenWaterQ (Qty.of zm u) (Qty.of z0 u) (Qty.of U mPerS)).valIn sPerM =
      aeroResistanceOpenWater zm z0 U := by
  have hu := u.pos.ne'
  simp only [aeroResistanceOpenWaterQ, Qty.cast, Qty.valIn, Qty.smul_si, Qty.div_si, Qty.add_si,
    Qty.mul_si, Qty.of_si, sPerM, mPerS, Unit.div_factor, second, meter]
  rw [aeroResistanceOpenWater_real', mul_div_mul_right _ _ hu]
  norm_num
  ring

/-- `pet.pet_topo_period` on quantities: no hand-written conversion factor; the daily Eq. 39 rate
is multiplied by the period `n`, the radiation is a total per area, `τ = n`. -/
noncomputable def petTopoPeriodQ (n : Qty Dim.time) (S : Qty Dim.energyPerArea) (a : ℝ)
    (Tx Tn : Qty Dim.temp) (ea : Qty Dim.pressure) (r T : ℝ) (D g : Qty (Dim.pressure - Dim.temp))
    (rho : Qty Dim.density) (v : Qty Dim.pressure) (ra : Qty (Dim.time - Dim.length)) :
    Qty Dim.arealMass :=
  let longwave : Qty Dim.energyPerArea := (netLongwaveFaoQ Tx Tn ea r * n).cast
  if T ≤ 0 then 0 else penmanCombinationQ D g (netRadiationQ S a (-longwave)) rho v n ra

/-- U (`pet.pet_topo_period`, and the MJ → J and day → s steps into `pet.penman_combination`): read
in days, MJ m⁻², K, kPa, kPa K⁻¹, kg m⁻³ and s m⁻¹, the quantity is the kernel in kg m⁻² (= mm):
the kernel's literals 1e6 and 86400 are exactly the unit conversions, and its `n ·` on the
longwave is the conversion of a daily rate to a period total. -/
@[eemt_unit_bridge] theorem petTopoPeriod_units (n S a Tx Tn ea r T D g rho v ra : ℝ) :
    (petTopoPeriodQ (Qty.of n day) (Qty.of S mjPerM2) a (Qty.of Tx kelvin) (Qty.of Tn kelvin)
      (Qty.of ea kilopascal) r T (Qty.of D kPaPerK) (Qty.of g kPaPerK) (Qty.of rho kgPerM3)
      (Qty.of v kilopascal) (Qty.of ra sPerM)).valIn kgPerM2 =
      petTopoPeriod n S a Tx Tn ea r T D g rho v ra := by
  have hneg : -(Qty.of (n * netLongwaveFao Tx Tn ea r) mjPerM2) =
      Qty.of (-(n * netLongwaveFao Tx Tn ea r)) mjPerM2 := by
    ext; simp only [Qty.neg_si, Qty.of_si]; ring
  have hR : ∀ x : ℝ, Qty.of x mjPerM2 = Qty.of (1000000 * x) jPerM2 := fun x => by
    ext; simp only [Qty.of_si, mjPerM2, jPerM2, megajoule, joule, meter, Unit.div_factor,
      Unit.mul_factor]; ring
  have hn : Qty.of n day = Qty.of (86400 * n) second := by
    ext; simp only [Qty.of_si, day, second]; ring
  simp only [petTopoPeriodQ]
  rw [netLongwaveFaoQ_period, hneg, netRadiationQ_of, hR, petTopoPeriod_real, petPenman_real]
  split_ifs with hT
  · show (0 : ℝ) / kgPerM2.factor = 0
    simp
  · rw [hn, penmanCombination_units]

/-- B (`pet.pet_topo_period`): non-negative for `n ≥ 0`, `ρ_a ≥ 0`, VPD `≥ 0`, `Δ ≥ 0`, `γ > 0`,
`r_a > 0`, every temperature and every radiation input (the clamp keeps `R_n ≥ 0`). -/
theorem petTopoPeriod_nonneg {n S a Tx Tn ea r T D g rho v ra : ℝ} (hn : 0 ≤ n) (hrho : 0 ≤ rho)
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hg : 0 < g) (hra : 0 < ra) :
    0 ≤ petTopoPeriod n S a Tx Tn ea r T D g rho v ra := by
  rw [petTopoPeriod_real]
  exact petPenman_nonneg (mul_nonneg (by norm_num) (netRadiation_nonneg _ _ _)) hv hrho
    (by positivity) hD hg hra

/-- U (`pet.pet_topo_period`, rejection): a daily rate (MJ m⁻² day⁻¹) is not a total per area;
times a duration it is. -/
@[eemt_helper] theorem pet_topo_longwave_rate_total_dims_differ :
    Dim.energyPerArea - Dim.time ≠ Dim.energyPerArea ∧
      Dim.energyPerArea - Dim.time + Dim.time = Dim.energyPerArea := by
  decide

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: Tactic `decide` proved that the proposition
  Dim.energyPerArea - Dim.time = Dim.energyPerArea
is false
-/
#guard_msgs in
noncomputable example (Rnl : Qty (Dim.energyPerArea - Dim.time)) : Qty Dim.energyPerArea := Rnl.cast

end EEMT.Pet.U
