-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Climate.Humidity
/-!
# Climate family: atmosphere rows

Rows `climate.pressure_fao56`, `climate.pressure_isothermal`, `climate.psychrometric_constant`,
`climate.air_density`, `climate.latent_heat_vaporisation`.

Canonical forms: SDR-008g A (FAO-56 Eq. 7 with 0.0065), SDR-043 A (the isothermal formula is
dropped from the chain; analysis only), SDR-008a S (`γ = c_p P / (ε λ)` as printed in the
supplement), SDR-008d A (`ρ_a = 3.486 P / (1.01 (T + 273))`).

Float/ℝ difference: `rpow` with a non-positive base (FAO-56 pressure above 45076.9 m) is outside
the registry domain; `Legacy.rhoA` at `T = 0` (a pole) is never a vector point.
-/
namespace EEMT.Climate
open Real Set Filter Topology

/-! ## `climate.pressure_fao56` -/

/-- W: below 45076.9 m the `rpow` base is positive. -/
@[eemt_helper] theorem pressureFao_base_pos_aux {z : ℝ} (hz : z < 45076.9) : 0 < (293 - 0.0065 * z) / 293 := by
  apply div_pos _ (by norm_num); linarith

/-- W (through the kernel): below 45076.9 m, `pressureFao z` is `101.3 b^5.26` with a positive
`rpow` base `b`. -/
theorem pressureFao_base_pos {z : ℝ} (hz : z < 45076.9) :
    pressureFao z = 101.3 * ((293 - 0.0065 * z) / 293) ^ (5.26 : ℝ) ∧ 0 < (293 - 0.0065 * z) / 293 :=
  ⟨pressureFao_real z, pressureFao_base_pos_aux hz⟩

/-- L: 101.3 kPa at sea level. -/
theorem pressureFao_zero : pressureFao (0 : ℝ) = 101.3 := by
  rw [pressureFao_real]; norm_num

/-- M: strictly decreasing below 45076.9 m. -/
theorem pressureFao_strictAntiOn : StrictAntiOn (pressureFao : ℝ → ℝ) (Iio 45076.9) := by
  intro a _ b hb hab
  simp only [pressureFao_real]
  have hb0 := pressureFao_base_pos_aux hb
  have hlt : (293 - 0.0065 * b) / 293 < (293 - 0.0065 * a) / 293 :=
    div_lt_div_of_pos_right (by linarith) (by norm_num)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hb0.le hlt (by norm_num)) (by norm_num)

/-- B: on `0 ≤ z < 45076.9`, `0 < P ≤ 101.3`. -/
theorem pressureFao_bounds {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 45076.9) :
    0 < pressureFao z ∧ pressureFao z ≤ 101.3 := by
  have hb := pressureFao_base_pos_aux h1
  rw [pressureFao_real]
  refine ⟨by positivity, ?_⟩
  have : ((293 - 0.0065 * z) / 293) ^ (5.26 : ℝ) ≤ 1 :=
    Real.rpow_le_one hb.le (by rw [div_le_one (by norm_num)]; linarith) (by norm_num)
  nlinarith

namespace Doc
/-- FAO-56 Annex 3 Eq. 3-4: the exponent `g / (a₁ R)` with `g = 9.807`, `a₁ = 0.0065`, `R = 287`. -/
noncomputable def faoPressureExponent : ℝ := 9.807 / (0.0065 * 287)
end Doc

/-- E: the printed exponent 5.26 is `g / (a₁ R) = 5.2570…` rounded (difference below 0.003). -/
theorem pressureFao_exponent_provenance : |Doc.faoPressureExponent - 5.26| < 0.003 := by
  rw [Doc.faoPressureExponent, abs_lt]; constructor <;> norm_num

/-- Finding (SDR-008g): the legacy lapse constant 0.00649 gives a slightly higher pressure at every
elevation `0 ≤ z < 45076.9`. -/
@[eemt_divergence] theorem pressureFao_le_legacy {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 45076.9) :
    pressureFao z ≤ Legacy.pressureReemt z := by
  rw [pressureFao_real, Legacy.pressureReemt_real]
  have hb := pressureFao_base_pos_aux h1
  have hle : (293 - 0.0065 * z) / 293 ≤ (293 - 0.00649 * z) / 293 :=
    div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hle (by norm_num)) (by norm_num)

/-- X (SDR-008g): on `0 ≤ z ≤ 4000` the legacy pressure (0.00649) exceeds the FAO-56 pressure
(0.0065) by at most 0.1 %: `1 ≤ P_legacy / P_FAO ≤ 1.001`. -/
@[eemt_divergence] theorem pressureLegacy_ratio_bounds {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 4000) :
    1 ≤ Legacy.pressureReemt z / pressureFao z ∧
      Legacy.pressureReemt z / pressureFao z ≤ 1.001 := by
  have hb := pressureFao_base_pos_aux (show z < 45076.9 by linarith)
  have hpf : 0 < pressureFao z := (pressureFao_bounds h0 (by linarith)).1
  have hle := pressureFao_le_legacy h0 (show z < 45076.9 by linarith)
  refine ⟨by rw [le_div_iff₀ hpf]; linarith, ?_⟩
  rw [pressureFao_real, Legacy.pressureReemt_real]
  have hy0 : 0 < (293 - 0.00649 * z) / 293 := by apply div_pos _ (by norm_num); nlinarith
  have hr1 : 1 ≤ (293 - 0.00649 * z) / 293 / ((293 - 0.0065 * z) / 293) := by
    rw [le_div_iff₀ hb, one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
  have hr2 : (293 - 0.00649 * z) / 293 / ((293 - 0.0065 * z) / 293) ≤ 1.00015 := by
    rw [div_le_iff₀ hb]; nlinarith
  have hxp : 0 < ((293 - 0.0065 * z) / 293) ^ (5.26 : ℝ) := Real.rpow_pos_of_pos hb _
  have e : 101.3 * ((293 - 0.00649 * z) / 293) ^ (5.26 : ℝ) /
      (101.3 * ((293 - 0.0065 * z) / 293) ^ (5.26 : ℝ)) =
      ((293 - 0.00649 * z) / 293 / ((293 - 0.0065 * z) / 293)) ^ (5.26 : ℝ) := by
    rw [Real.div_rpow hy0.le hb.le]; field_simp
  rw [e]
  have h6 := Real.rpow_le_rpow_of_exponent_le hr1 (show (5.26 : ℝ) ≤ ((6 : ℕ) : ℝ) by norm_num)
  rw [Real.rpow_natCast] at h6
  have h7 := pow_le_pow_left₀ (by linarith) hr2 6
  have h8 : (1.00015 : ℝ) ^ 6 ≤ 1.001 := by norm_num
  linarith

/-- The lapse term of the pressure formula as a quantity: (K m⁻¹) × m = K. -/
noncomputable def lapseTempQ (G : Units.Qty Units.Dim.lapseRate) (z : Units.Qty Units.Dim.length) :
    Units.Qty Units.Dim.temp := G * z

/-- U: `0.0065 [K m⁻¹] · z [m]` is a temperature, the base is a ratio of temperatures, and the
result carries the unit of 101.3 (kPa). -/
@[eemt_unit_bridge] theorem pressureFao_units (z : ℝ) :
    ((Units.Qty.of 293 Units.kelvin -
        lapseTempQ (Units.Qty.of 0.0065 Units.kelvinPerMeter) (Units.Qty.of z Units.meter)) /
        Units.Qty.of 293 Units.kelvin : Units.Qty Units.Dim.one).si = (293 - 0.0065 * z) / 293 ∧
      (Units.Qty.of (pressureFao z) Units.kilopascal).valIn Units.pascal = 1000 * pressureFao z := by
  refine ⟨?_, ?_⟩
  · simp only [lapseTempQ, Units.Qty.div_si, Units.Qty.sub_si, Units.Qty.mul_si, Units.Qty.of_si,
      Units.kelvin, Units.kelvinPerMeter, Units.meter, Units.Unit.div_factor]
    ring
  · simp only [Units.Qty.valIn, Units.Qty.of_si, Units.kilopascal, Units.pascal]; ring

/-! ## `climate.pressure_isothermal` (analysis only, SDR-043 A) -/

/-- W (restated): for `R T₀ ≠ 0` the exponent is a true division. -/
@[eemt_helper] theorem pressureIso_exponent_mul_aux {g M R T0 z : ℝ} (h : R * T0 ≠ 0) :
    -(g * M * z) / (R * T0) * (R * T0) = -(g * M * z) := div_mul_cancel₀ _ h

/-- W (restated, through the kernel): for `R T₀ ≠ 0`, `pressureIso` is `p₀ exp(-g M z / (R T₀))`
and its exponent is a true division. -/
theorem pressureIso_exponent_mul {p0 g M R T0 z : ℝ} (h : R * T0 ≠ 0) :
    pressureIso p0 g M R T0 z = p0 * Real.exp (-(g * M * z) / (R * T0)) ∧
      -(g * M * z) / (R * T0) * (R * T0) = -(g * M * z) :=
  ⟨pressureIso_real p0 g M R T0 z, pressureIso_exponent_mul_aux h⟩

/-- L: `p(0) = p₀`. -/
theorem pressureIso_zero (p0 g M R T0 : ℝ) : pressureIso p0 g M R T0 0 = p0 := by
  rw [pressureIso_real]; simp

/-- B: positive, and at most `p₀` above sea level (positive constants). -/
theorem pressureIso_bounds {p0 g M R T0 : ℝ} (hp : 0 < p0) (hg : 0 < g) (hM : 0 < M) (hR : 0 < R)
    (hT : 0 < T0) (z : ℝ) :
    0 < pressureIso p0 g M R T0 z ∧ (0 ≤ z → pressureIso p0 g M R T0 z ≤ p0) := by
  rw [pressureIso_real]
  refine ⟨by positivity, fun hz => ?_⟩
  have : Real.exp (-(g * M * z) / (R * T0)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have : 0 ≤ g * M * z / (R * T0) := by positivity
    linarith
  nlinarith

/-- M: strictly decreasing in `z` (positive constants). -/
theorem pressureIso_strictAnti {p0 g M R T0 : ℝ} (hp : 0 < p0) (hg : 0 < g) (hM : 0 < M)
    (hR : 0 < R) (hT : 0 < T0) : StrictAnti (fun z => pressureIso p0 g M R T0 z) := by
  intro a b hab
  simp only [pressureIso_real]
  apply mul_lt_mul_of_pos_left _ hp
  apply Real.exp_lt_exp.mpr
  have hgm : 0 < g * M := mul_pos hg hM
  have hrt : 0 < R * T0 := mul_pos hR hT
  rw [div_lt_div_iff_of_pos_right hrt]
  nlinarith

/-- Finding (SDR-043): the legacy molar mass 0.289644 is ten times 0.0289644, so the legacy pressure
is `p₀ (p/p₀)¹⁰`. -/
@[eemt_divergence] theorem pressureIso_tenfold_molar_mass {p0 : ℝ} (hp : 0 < p0) (g M R T0 z : ℝ) :
    p0 * Real.exp (-(g * (10 * M) * z) / (R * T0)) =
        p0 * (pressureIso p0 g M R T0 z / p0) ^ 10 ∧
      Legacy.pressureIsoReemt z = pressureIso 101325 9.80665 (10 * 0.0289644) 8.31447 288.15 z := by
  refine ⟨?_, ?_⟩
  · rw [pressureIso_real, mul_div_cancel_left₀ _ hp.ne', ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  · rw [Legacy.pressureIsoReemt_real, pressureIso_real]; congr 2; ring

/-- X: the same law as the r.sun elevation correction: `p/p₀ = exp(-z/H)` with
`H = R T₀ / (g M)`, and with the ISA constants `|H - 8434.5| < 0.2`. -/
theorem pressureIso_scale_height {p0 g M R T0 : ℝ} (hp : 0 < p0) (hg : 0 < g) (hM : 0 < M)
    (hR : 0 < R) (hT : 0 < T0) (z : ℝ) :
    pressureIso p0 g M R T0 z / p0 = Real.exp (-z / (R * T0 / (g * M))) ∧
      |8.31447 * 288.15 / (9.80665 * 0.0289644) - 8434.5| < (0.2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [pressureIso_real, mul_div_cancel_left₀ _ hp.ne']
    congr 1; field_simp
  · rw [abs_lt]; constructor <;> norm_num

/-- The isothermal exponent as a quantity. The units layer has no amount-of-substance axis: a molar
mass is given dimension `M` and a molar gas constant `M L² T⁻² Θ⁻¹` (the mol cancels). -/
noncomputable def isoExponentQ (g : Units.Qty Units.Dim.acceleration) (M : Units.Qty Units.Dim.mass)
    (z : Units.Qty Units.Dim.length) (R : Units.Qty ⟨2, 1, -2, -1⟩) (T0 : Units.AbsTemp) :
    Units.Qty Units.Dim.one := g * M * z / (R * T0.toQty)

/-- U (restated): `g M z / (R T₀)` is dimensionless, and in SI it is the kernel's exponent. -/
@[eemt_unit_bridge] theorem pressureIso_units (p0 g M R T0 z : ℝ) :
    pressureIso p0 g M R T0 z =
      p0 * Real.exp (-(isoExponentQ (Units.Qty.of g Units.meterPerS2) (Units.Qty.of M Units.kilogram)
        (Units.Qty.of z Units.meter) ⟨R⟩ ⟨T0⟩).si) := by
  simp only [isoExponentQ, Units.Qty.div_si, Units.Qty.mul_si, Units.Qty.of_si, Units.AbsTemp.toQty,
    Units.meterPerS2, Units.kilogram, Units.meter, Units.second, Units.Unit.div_factor,
    Units.Unit.mul_factor, pressureIso_real]
  congr 2; ring

/-! ## `climate.psychrometric_constant` (SDR-008a S) -/

/-- W: the divisor `ε λ = 0.622 · 2.45` is a non-zero literal: the kernel is linear in `P`. -/
theorem psychro_linear_form (P : ℝ) : psychro P = 0.001013 / (0.622 * 2.45) * P := by
  rw [psychro_real]; ring

/-- B: positive for `P > 0`, and linear in `P`. -/
theorem psychro_bounds : (∀ P : ℝ, 0 < P → 0 < psychro P) ∧ (∀ k P : ℝ, psychro (k * P) = k * psychro P) := by
  refine ⟨fun P hP => by rw [psychro_real]; positivity, fun k P => by
    rw [psychro_real, psychro_real]; ring⟩

/-- M: strictly increasing in `P` (a positive multiple of `P`). -/
theorem psychro_strictMono : StrictMono (psychro : ℝ → ℝ) := by
  intro a b h
  rw [psychro_real, psychro_real]
  exact div_lt_div_of_pos_right (by nlinarith) (by norm_num)

namespace Doc
/-- FAO-56 Eq. 8 as rounded: `γ = 0.665 × 10⁻³ P`. -/
noncomputable def psychroFao (P : ℝ) : ℝ := 0.000665 * P
end Doc

/-- E: the two printed forms of FAO-56 Eq. 8 agree to rounding, and `1.013e-3 / 0.622` is the
0.0016286 of the page cited by reemt.sh. -/
theorem psychro_printed_forms :
    |0.001013 / (0.622 * 2.45) - (0.000665 : ℝ)| < 3e-7 ∧
      |0.001013 / 0.622 - (0.0016286 : ℝ)| < 5e-8 ∧
      ∀ P : ℝ, |psychro P - Doc.psychroFao P| ≤ 3e-7 * |P| := by
  have h1 : |0.001013 / (0.622 * 2.45) - (0.000665 : ℝ)| < 3e-7 := by
    rw [abs_lt]; constructor <;> norm_num
  refine ⟨h1, by rw [abs_lt]; constructor <;> norm_num, fun P => ?_⟩
  rw [psychro_linear_form, Doc.psychroFao, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg P)

/-- Finding (SDR-008a): legacy `g_psy = 1013 P` is the psychrometric constant times
`0.622 · 2.45 × 10⁶ = 1 523 900`. -/
@[eemt_divergence] theorem gPsy_eq (P : ℝ) : Legacy.gPsy P = 1523900 * psychro P := by
  rw [Legacy.gPsy_real, psychro_real]; ring

/-- Finding: the docs and the removed Lean constant 0.665 are ten times the FAO value at 100 kPa
and more than 9.8 times the canonical value at 101.3 kPa. -/
@[eemt_divergence] theorem psychro_docs_constant :
    (0.665 : ℝ) = 10 * Doc.psychroFao 100 ∧ 9.8 < (0.665 : ℝ) / psychro 101.3 := by
  rw [Doc.psychroFao, psychro_real]; constructor <;> norm_num

/-- `γ` as a quantity: `c_p P / (ε λ)`. -/
noncomputable def psychroQ (cp : Units.Qty Units.Dim.specificHeat) (P : Units.Qty Units.Dim.pressure)
    (eps : ℝ) (lam : Units.Qty Units.Dim.specificEnergy) : Units.Qty Units.Dim.pressurePerTemp :=
  cp * P / (eps • lam)

/-- U: `(MJ kg⁻¹ K⁻¹)(kPa) / (MJ kg⁻¹) = kPa K⁻¹`; the energy unit cancels. -/
@[eemt_unit_bridge] theorem psychro_units (P : ℝ) :
    (psychroQ (Units.Qty.of 0.001013 Units.mjPerKgK) (Units.Qty.of P Units.kilopascal) 0.622
      (Units.Qty.of latentHeat Units.mjPerKg)).valIn Units.kPaPerK = psychro P := by
  simp only [psychroQ, Units.Qty.valIn, Units.Qty.div_si, Units.Qty.mul_si, Units.Qty.smul_si,
    Units.Qty.of_si, Units.mjPerKgK, Units.mjPerKg, Units.kPaPerK, Units.kilopascal,
    Units.megajoule, Units.kilogram, Units.kelvin, Units.Unit.div_factor, psychro_real,
    latentHeat_real']
  field_simp

/-! ## `climate.latent_heat_vaporisation` -/

/-- W (restated): both forms are total; the linear form is continuous. -/
theorem latentHeatLinear_continuous : Continuous (latentHeatLinear : ℝ → ℝ) := by
  have : (latentHeatLinear : ℝ → ℝ) = fun T => 2.501 - 0.002361 * T :=
    funext latentHeatLinear_real
  rw [this]; fun_prop

/-- B: on `[0, 40]` °C the linear form lies in `[2.40656, 2.501]` and the constant 2.45 is within
2.1 % of it. -/
theorem latentHeat_bounds {T : ℝ} (h0 : 0 ≤ T) (h40 : T ≤ 40) :
    2.40656 ≤ latentHeatLinear T ∧ latentHeatLinear T ≤ 2.501 ∧
      |latentHeat / latentHeatLinear T - 1| < 0.021 := by
  rw [latentHeatLinear_real, latentHeat_real']
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hp : 0 < 2.501 - 0.002361 * T := by nlinarith
  rw [abs_lt, div_sub_one hp.ne', lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> nlinarith

/-- B, E: `λ = 2.45 > 0`, and the linear form at 20 °C is within 0.004 of it
(`2.501 - 0.002361 · 20 = 2.45378`). -/
theorem latentHeat_pos_linear20 :
    0 < (latentHeat : ℝ) ∧ |latentHeatLinear (20 : ℝ) - 2.45| < 0.004 := by
  rw [latentHeat_real', latentHeatLinear_real]
  refine ⟨by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- M: the linear form is strictly decreasing. -/
theorem latentHeatLinear_strictAnti : StrictAnti (latentHeatLinear : ℝ → ℝ) := by
  intro a b h; simp only [latentHeatLinear_real]; linarith

/-- U: 2.45 MJ kg⁻¹ = 2 450 000 J kg⁻¹ (the legacy constant equals the published one). -/
@[eemt_unit_bridge] theorem latentHeat_units :
    (Units.Qty.of (latentHeat : ℝ) Units.mjPerKg).valIn Units.jPerKg = 2450000 := by
  simp only [Units.Qty.valIn, Units.Qty.of_si, Units.mjPerKg, Units.jPerKg, Units.megajoule,
    Units.joule, Units.kilogram, Units.Unit.div_factor, latentHeat_real']
  norm_num

/-! ## `climate.air_density` (SDR-008d A) -/

/-- W: for `T > -273` the virtual temperature is positive, so the division is by a positive
number. -/
theorem virtualTemp_pos {T : ℝ} (hT : -273 < T) : 0 < virtualTemp T := by
  rw [virtualTemp_real]; nlinarith

/-- B: positive for `P > 0`, `T > -273`. -/
theorem airDensity_pos {P T : ℝ} (hP : 0 < P) (hT : -273 < T) : 0 < airDensity P T := by
  have := virtualTemp_pos hT
  rw [airDensity_real', ← virtualTemp_real']; positivity

/-- M: strictly increasing in `P`; strictly decreasing in `T` on `(-273, ∞)` for `P > 0`. -/
theorem airDensity_mono :
    (∀ T : ℝ, -273 < T → StrictMono (fun P => airDensity P T)) ∧
      (∀ P : ℝ, 0 < P → StrictAntiOn (fun T => airDensity P T) (Ioi (-273))) := by
  refine ⟨fun T hT a b h => ?_, fun P hP a ha b hb h => ?_⟩
  · have := virtualTemp_pos hT
    simp only [airDensity_real', ← virtualTemp_real']
    exact div_lt_div_of_pos_right (by linarith) this
  · have h1 := virtualTemp_pos (show (-273 : ℝ) < a from ha)
    have h2 := virtualTemp_pos (show (-273 : ℝ) < b from hb)
    simp only [airDensity_real', ← virtualTemp_real']
    apply div_lt_div_of_pos_left (by positivity) h1
    rw [virtualTemp_real, virtualTemp_real]; linarith

namespace Doc
/-- FAO-56 Box 6 / Annex 3 Eq. 3-5 with `R = 0.287` kJ kg⁻¹ K⁻¹: `ρ = P / (T_Kv R)`, `P` in kPa. -/
noncomputable def airDensityR287 (P T : ℝ) : ℝ := P / (1.01 * (T + 273) * 0.287)
end Doc

/-- E: the printed 3.486 is `1/0.287 = 3.4843…` rounded (difference below 0.002); the two forms
differ by the constant factor `(1/0.287)/3.486`. -/
theorem airDensity_printed_forms :
    |1 / 0.287 - (3.486 : ℝ)| < 0.002 ∧
      ∀ P T : ℝ, Doc.airDensityR287 P T = 1 / 0.287 / 3.486 * airDensity P T := by
  refine ⟨by rw [abs_lt]; constructor <;> norm_num, fun P T => ?_⟩
  rw [Doc.airDensityR287, airDensity_real']
  field_simp; norm_num

/-- Air density as a quantity: a pressure over (specific gas constant × absolute virtual
temperature). -/
noncomputable def airDensityQ (P : Units.Qty Units.Dim.pressure) (Rs : Units.Qty Units.Dim.specificHeat)
    (Tv : Units.AbsTemp) : Units.Qty Units.Dim.density := P / (Rs * Tv.toQty)

/-- U: `kPa / ((J kg⁻¹ K⁻¹) K) = kg m⁻³` (the factor 1000 converts kPa to Pa), with the virtual
temperature `1.01 (T + 273)` as an absolute temperature and the effective gas constant
`1000 / 3.486` J kg⁻¹ K⁻¹ that the printed 3.486 implies. -/
@[eemt_unit_bridge] theorem airDensity_units (P : ℝ) {T : ℝ} (hT : -273 < T) :
    (airDensityQ (Units.Qty.of P Units.kilopascal) (Units.Qty.of (1000 / 3.486) Units.jPerKgK)
      ⟨1.01 * (T + 273)⟩).valIn Units.kgPerM3 = airDensity P T := by
  simp only [airDensityQ, Units.Qty.valIn, Units.Qty.div_si, Units.Qty.mul_si, Units.Qty.of_si,
    Units.AbsTemp.toQty, Units.kilopascal, Units.jPerKgK, Units.kgPerM3, Units.joule,
    Units.kilogram, Units.kelvin, Units.meter, Units.Unit.div_factor, Units.Unit.mul_factor,
    airDensity_real']
  have h1 : T + 273 ≠ 0 := by intro h; linarith
  have h2 : (T + 273.0 : ℝ) = T + 273 := by norm_num
  rw [h2]
  field_simp

/-- X (SDR-008d, restated from the folded pet row): with `p = 1000 P` Pa the legacy density is below
the canonical kernel for every `P > 0` and `T > 1.0121` °C, and above it at `T = 1.011`,
`P = 90`. For the 3.486 kernel the crossing is at `T = 275730 / (3.486·287.35·273.125 - 1010)
≈ 1.011557` (the pet row's 1.012046 is the crossing for the `1/0.287` form): at `T = 1.0118`
the legacy value is already below the kernel. -/
@[eemt_divergence] theorem rhoA_vs_airDensity :
    (∀ P T : ℝ, 0 < P → 1.0121 < T → Legacy.rhoA (1000 * P) T < airDensity P T) ∧
      airDensity 90 1.011 < Legacy.rhoA (1000 * 90 : ℝ) 1.011 ∧
      (∀ P : ℝ, 0 < P → Legacy.rhoA (1000 * P) 1.0118 < airDensity P 1.0118) := by
  refine ⟨fun P T hP hT => ?_, ?_, fun P hP => ?_⟩
  · have hT0 : 0 < T := by linarith
    rw [Legacy.rhoA_real, airDensity_real, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hP (by linarith : (0 : ℝ) < T - 1.0121)]
  · rw [Legacy.rhoA_real, airDensity_real]; norm_num
  · rw [Legacy.rhoA_real, airDensity_real, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

namespace Doc
/-- SDR-008d option B comparator: ideal gas with `R = 287.05` J kg⁻¹ K⁻¹, `p` in Pa. -/
noncomputable def airDensityIdeal (p T : ℝ) : ℝ := p / (287.05 * (T + 273.15))
end Doc

/-- X (SDR-008d option-B comparator): for `p > 0` and `T > 1.0028` °C the legacy density is below
the ideal-gas value `p / (287.05 (T + 273.15))` (crossing at `T ≈ 1.002715`). -/
@[eemt_divergence] theorem rhoA_vs_airDensityIdeal {p T : ℝ} (hp : 0 < p) (hT : 1.0028 < T) :
    Legacy.rhoA p T < Doc.airDensityIdeal p T := by
  rw [Legacy.rhoA_real, Doc.airDensityIdeal]
  apply div_lt_div_of_pos_left hp (by nlinarith)
  nlinarith

/- The legacy air-density divisor multiplies a temperature by 273.125 (reemt.sh:177). At the
quantity level that product cannot be written: `AbsTemp` has no multiplication. This command
succeeds only because elaboration fails (it reports the failure as information). -/
#check_failure (fun T : ℝ => Units.AbsTemp.ofCelsius T * (273.125 : ℝ))

/-- Finding (restated, SDR-008d): legacy `p / (287.35 · T · 273.125)` has the sign of `T`, is a
fixed multiple of the ideal-gas value for `T ≠ 0`, and grows without bound as `T → 0⁺`. -/
@[eemt_divergence] theorem rhoA_diverges :
    (∀ p T : ℝ, 0 < p → T < 0 → Legacy.rhoA p T < 0) ∧
      (∀ p T R : ℝ, T ≠ 0 → T + 273.15 ≠ 0 → R ≠ 0 →
        Legacy.rhoA p T = R * (T + 273.15) / (287.35 * 273.125 * T) * (p / (R * (T + 273.15)))) ∧
      (∀ p : ℝ, 0 < p → ∀ B : ℝ, ∃ T > 0, B < Legacy.rhoA p T) ∧
      (∀ z T : ℝ, Legacy.rhoAReemt z T = Legacy.rhoA (Legacy.pressureIsoReemt z) T) := by
  refine ⟨fun p T hp hT => ?_, fun p T R h1 h2 h3 => ?_, fun p hp B => ?_, fun z T => rfl⟩
  · rw [Legacy.rhoA_real]
    apply div_neg_of_pos_of_neg hp; nlinarith
  · rw [Legacy.rhoA_real]; field_simp
  · set c : ℝ := 287.35 * 273.125
    have hc : 0 < c := by norm_num
    refine ⟨p / (c * (|B| + 1)), by positivity, ?_⟩
    rw [Legacy.rhoA_real]
    have e : 287.35 * (p / (c * (|B| + 1))) * 273.125 = p / (|B| + 1) := by
      simp only [c]; field_simp
    rw [e, div_div_eq_mul_div]
    have h' : p * (|B| + 1) / p = |B| + 1 := by field_simp
    rw [h']
    linarith [le_abs_self B]

end EEMT.Climate
