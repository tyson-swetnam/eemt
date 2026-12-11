-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Potential evapotranspiration kernels (family `pet`)

Registry rows: `equations/registry.toml`, family `pet`, tiers 1 and 2. Each kernel is the
canonical form of its row as approved by the owner on 2026-11-15:

* Hamon (EEMT_TRAD): SDR-007 B, the Haith and Shoemaker form `2.1 H² e_s / (T + 273.2)`,
  quadratic in the astronomical day length `H` (SDR-028 A), in mm day⁻¹ (SDR-042 B), times the
  days of the period; SDR-044 A (`e_s` unguarded, the freezing rule acts on PET), SDR-047 A
  (17.27), SDR-068 A (PET = 0 when the mean temperature is at or below 0 °C).
* Penman (EEMT_TOPO): SDR-008 A, the supplement's Eq. 2 made unit-consistent. Energies are
  totals per period in J m⁻², the ventilation term is multiplied by the seconds in the period
  `τ` (SDR-008f A), pressures are in kPa (SDR-008e A), `r_a` has the squared logarithm
  (SDR-008b A), `R_n` follows SDR-008h S, `G = 0` (SDR-051 S), and SDR-068 A applies.

The rows `pet.hamon_daily`, `pet.hamon_1963`, `pet.penman_open_water_shuttleworth`,
`pet.priestley_taylor`, `pet.penman_monteith`, `pet.fao56_reference_et0`,
`pet.aero_resistance_log_law` and `pet.hargreaves_samani` are reference or documented forms, not
adopted pipeline science; their kernels exist to state the comparison theorems.

Units are stated per kernel. House rules: decimal literals, no `^`, at most about ten
operations per kernel, composition from sub-kernels.

`EEMT.Pet` holds local copies of the climate family's Tetens functions, used only to state pet
theorems (the climate family owns those registry rows).
-/
namespace EEMT
variable {α : Type} [Elem α]

namespace Pet

/-- `x⁴` by two multiplications. -/
def pow4 (x : α) : α := (x * x) * (x * x)

/-- Local copy of `climate.svp_tetens` (FAO-56 Eq. 11, SDR-047 A):
`0.6108 exp(17.27 T / (T + 237.3))` kPa, `T` in °C. -/
def svp (T : α) : α := 0.6108 * Elem.exp (17.27 * T / (T + 237.3))

/-- Local copy of `climate.svp_mean` (FAO-56 Eq. 12, SDR-044 A): the mean of the saturation
vapour pressures at the maximum and minimum temperature, kPa, with no freezing guard. -/
def svpMean (tmin tmax : α) : α := (svp tmax + svp tmin) / 2.0

end Pet

/-! ## Hamon -/

/-- `pet.sat_vapour_density` (tier 3; used by the E theorem of `pet.hamon_daily`): saturated
water-vapour density `216.7 e_mb / (T + 273.3)` g m⁻³ (Lu et al. 2005 Appendix A); `e_mb` in hPa,
`T` in °C. -/
def satVapourDensity (eMb T : α) : α := 216.7 * eMb / (T + 273.3)

/-- `pet.energy_to_water_depth` (SDR-022): an energy total per area `E` [J m⁻²] as the depth of
water it evaporates, `h = E / λ` [kg m⁻² = mm at ρ_w = 1000 kg m⁻³], `λ = 2.45e6` J kg⁻¹ (FAO-56
ch. 3 Eq. 20 and Box 8: 1 MJ m⁻² ↦ 0.408 mm). -/
def energyToWaterDepth (E : α) : α := E / 2.45e6

/-- `pet.hamon_1963` (reference form): Hamon (1963) as restated by Lu et al. 2005 Appendix A,
`0.1651 (D/12) ρ_sat K_PEC` mm day⁻¹; `D` in h, `ρ_sat` in g m⁻³, `K_PEC` dimensionless. -/
def hamon1963 (D rhoSat K : α) : α := 0.1651 * (D / 12.0) * rhoSat * K

/-- `pet.hamon_daily` (legacy form, not adopted: SDR-007 B replaces it): the linear Hamon kernel
as implemented at reemt.sh:153 and four Python copies, `29.8 D e_s / (T + 273.2)` mm day⁻¹ when
`e_s > 0`, else 0. `D` in h, `e_s` in kPa, `T` in °C. -/
def hamonDaily (D es T : α) : α :=
  if 0.0 < es then 29.8 * D * es / (T + 273.2) else 0.0

/-- `pet.hamon_1961_haith_shoemaker` (SDR-007 B): `2.1 H² e_s / (T + 273.2)` mm day⁻¹
(Rasmussen et al. 2015 VZJ doi:10.2136/vzj2014.07.0102, Supplemental Material p.2 Eq. 8; unit
after Haith and Shoemaker 1987 via LOICZ). `H` is the astronomical day length in h for the month
and latitude (SDR-028 A), `e_s` in kPa (SDR-044 A, SDR-047 A), `T` the mean locally modified
temperature in °C. The freezing rule is `petHamon`. -/
def hamonHaithShoemaker (H es T : α) : α := 2.1 * (H * H) * es / (T + 273.2)

/-- SDR-068 A on `hamonHaithShoemaker`: Hamon PET is 0 when `T ≤ 0` °C. -/
def petHamon (H es T : α) : α := if T ≤ 0.0 then 0.0 else hamonHaithShoemaker H es T

/-- `pet.hamon_period` (SDR-007 B): a daily PET `x` (mm day⁻¹) over `n` days, in mm. -/
def hamonPeriod (n x : α) : α := n * x

/-- The approved period Hamon PET (SDR-007 B with SDR-068 A): `n` days times the daily value
at the period-mean inputs, mm per period. -/
def petHamonPeriod (n H es T : α) : α := hamonPeriod n (petHamon H es T)

/-! ## Aerodynamic resistance -/

/-- `(ln (z_m / z_0))²`. -/
def logRatioSq (zm z0 : α) : α := Elem.log (zm / z0) * Elem.log (zm / z0)

/-- `pet.aero_resistance_open_water` (SDR-008b A, SDR-048 A):
`r_a = 4.72 (ln(z_m/z_0))² / (1 + 0.536 U_z)` s m⁻¹; `z_m`, `z_0` in m, `U_z` in m s⁻¹ (VZJ 2015
Supplemental Material p.3 Eq. 3; published `z_m = 2`, `z_0 = 0.00137`, default `U_z = 5`). -/
def aeroResistanceOpenWater (zm z0 U : α) : α := 4.72 * logRatioSq zm z0 / (1.0 + 0.536 * U)

/-- `pet.aero_resistance_log_law` (EEMT_TOPO-VEG, experimental per SDR-050): neutral
log-profile resistance `ln((z_m - d)/z_om) ln((z_h - d)/z_oh) / (κ² U_z)`, `κ = 0.41`; lengths
in m, `U_z` in m s⁻¹, result s m⁻¹ (VZJ 2015 Supplemental Material p.4 Eq. 3; FAO-56 Eq. 4). -/
def aeroResistanceLogLaw (zm zh d zom zoh U : α) : α :=
  Elem.log ((zm - d) / zom) * Elem.log ((zh - d) / zoh) / (0.41 * 0.41 * U)

/-- SDR-050 A (experimental): the log law with the measurement heights 2 m above the canopy,
`z_m = z_h = h + 2`, `d = 2h/3`, `z_om = z_oh = 0.123 h`; `h` canopy height in m. -/
def aeroResistanceVeg (h U : α) : α :=
  aeroResistanceLogLaw (h + 2.0) (h + 2.0) (2.0 * h / 3.0) (0.123 * h) (0.123 * h) U

/-! ## Radiation -/

/-- `pet.net_shortwave_radiation` (SDR-008h S): `(1 - α) S`; `S` a total per period (any energy
unit per m²), `α` the albedo. -/
def netShortwave (S alpha : α) : α := (1.0 - alpha) * S

/-- FAO-56 Eq. 39 temperature factor `σ (T_max,K⁴ + T_min,K⁴)/2`, MJ m⁻² day⁻¹. -/
def netLongwaveTempTerm (TmaxK TminK : α) : α :=
  4.903e-9 * ((Pet.pow4 TmaxK + Pet.pow4 TminK) / 2.0)

/-- FAO-56 Eq. 39 humidity factor `0.34 - 0.14 √e_a`, `e_a` in kPa. -/
def netLongwaveHumidityTerm (ea : α) : α := 0.34 - 0.14 * Elem.sqrt ea

/-- FAO-56 Eq. 39 cloudiness factor `1.35 R_s/R_so - 0.35`, with `R_s/R_so` limited to at most 1
("the Rs/Rso term in Equation 39 must be limited so that Rs/Rso ≤ 1.0", FAO-56 ch. 3). -/
def netLongwaveCloudTerm (ratio : α) : α := 1.35 * (if 1.0 < ratio then 1.0 else ratio) - 0.35

/-- `pet.net_longwave_fao56` (SDR-008h S, `L_n = -R_nl`): FAO-56 Eq. 39, net outgoing longwave
radiation in MJ m⁻² day⁻¹; temperatures in K, `e_a` in kPa, `R_s/R_so` dimensionless and limited
to at most 1 inside the kernel (FAO-56). -/
def netLongwaveFao (TmaxK TminK ea ratio : α) : α :=
  netLongwaveTempTerm TmaxK TminK * netLongwaveHumidityTerm ea * netLongwaveCloudTerm ratio

/-- `pet.net_radiation` (SDR-008h S): `R_n = max(0, S (1 - α) + L_n)` with the signed net
longwave `L_n = -R_nl`; all energies in one unit per period. -/
def netRadiation (S alpha L : α) : α :=
  if netShortwave S alpha + L < 0.0 then 0.0 else netShortwave S alpha + L

/-- `pet.soil_heat_flux_monthly` (FAO-56 Eq. 43; reference only, SDR-051 S sets `G = 0`):
`0.07 (T_{i+1} - T_{i-1})` MJ m⁻² day⁻¹, temperatures in °C. -/
def soilHeatFluxMonthly (Tnext Tprev : α) : α := 0.07 * (Tnext - Tprev)

/-- FAO-56 Eq. 44 (next month unknown): `0.14 (T_i - T_{i-1})` MJ m⁻² day⁻¹. -/
def soilHeatFluxMonthlyBackward (Ti Tprev : α) : α := 0.14 * (Ti - Tprev)

/-! ## Penman combination -/

/-- `pet.equilibrium_evaporation` (SDR-008a S): `Δ (R_n - G) / (λ (Δ + γ))`, `λ = 2.45e6`
J kg⁻¹; `Δ`, `γ` in kPa K⁻¹, `R_n - G` in J m⁻² per period; result kg m⁻² (= mm). -/
def equilibriumEvaporation (Delta gamma RnG : α) : α :=
  Delta * RnG / (2.45e6 * (Delta + gamma))

/-- `pet.penman_aerodynamic_term` (SDR-008e A, SDR-008f A):
`ρ_a c_p (e_s - e_a) τ / (r_a λ (Δ + γ))`, `c_p = 1013` J kg⁻¹ K⁻¹, `λ = 2.45e6` J kg⁻¹; `ρ_a` in
kg m⁻³, `e_s - e_a` in kPa, `τ` seconds in the period, `r_a` in s m⁻¹, `Δ`, `γ` in kPa K⁻¹;
result kg m⁻² (= mm). -/
def penmanAerodynamicTerm (rhoA vpd tau ra Delta gamma : α) : α :=
  rhoA * 1013.0 * vpd * tau / (ra * 2.45e6 * (Delta + gamma))

/-- `pet.penman_combination` (SDR-008 A): Penman-Monteith with `r_s = 0` over a period,
`E_eq + E_a`, kg m⁻² (= mm) per period. The freezing rule is `petPenman`. -/
def penmanCombination (Delta gamma RnG rhoA vpd tau ra : α) : α :=
  equilibriumEvaporation Delta gamma RnG + penmanAerodynamicTerm rhoA vpd tau ra Delta gamma

/-- The documented single-fraction form of SDR-008 A (the supplement's Eq. 2 with the time
factor of SDR-008f A): `(Δ (R_n - G) + ρ_a c_p (e_s - e_a) τ / r_a) / (λ (Δ + γ))`. -/
def penmanCombinationOneFraction (Delta gamma RnG rhoA vpd tau ra : α) : α :=
  (Delta * RnG + rhoA * 1013.0 * vpd * tau / ra) / (2.45e6 * (Delta + gamma))

/-- SDR-068 A on `penmanCombination`: PET_topo is 0 when the step's mean air temperature `T`
(°C) is at or below 0. -/
def petPenman (T Delta gamma RnG rhoA vpd tau ra : α) : α :=
  if T ≤ 0.0 then 0.0 else penmanCombination Delta gamma RnG rhoA vpd tau ra

/-- `pet.pet_topo_period` (SDR-008 A with SDR-008h S, SDR-051 S, SDR-068 A): the approved PET_topo
of one period of `n` days from the per-period inputs, composed from the row kernels so that the
two unit conversions between them are written once:

* `R_n = netRadiation S α (-(n · R_nl))`, MJ m⁻² per period: `S` (r.sun, MJ m⁻² per period) and
  the FAO-56 Eq. 39 net longwave `R_nl`, a daily rate (MJ m⁻² day⁻¹), times the `n` days;
* `R_n - G = 1e6 · R_n` J m⁻² (MJ → J, `G = 0`), and `τ = 86400 · n` s;
* `petPenman T Δ γ (R_n - G) ρ_a (e_s - e_a) τ r_a`, kg m⁻² (= mm) per period.

Temperatures for Eq. 39 in K, `T` the period mean in °C (freezing rule), `e_a` and the deficit in
kPa, `Δ`, `γ` in kPa K⁻¹, `ρ_a` in kg m⁻³, `r_a` in s m⁻¹. -/
def petTopoPeriod (n S alpha TmaxK TminK ea ratio T Delta gamma rhoA vpd ra : α) : α :=
  petPenman T Delta gamma
    (1.0e6 * netRadiation S alpha (0.0 - n * netLongwaveFao TmaxK TminK ea ratio))
    rhoA vpd (86400.0 * n) ra

/-- `pet.penman_open_water_shuttleworth` (reference; SDR-008 option B, not adopted): Penman 1948
with the Shuttleworth (1993) wind function,
`Δ/(Δ+γ) R + γ/(Δ+γ) 6.43 (1 + 0.536 U₂) D / λ`, `λ = 2.45` MJ kg⁻¹; `R` as evaporation
equivalent in mm day⁻¹, `U₂` in m s⁻¹, `D` in kPa; result mm day⁻¹. -/
def penmanOpenWater (Delta gamma R U D : α) : α :=
  Delta / (Delta + gamma) * R + gamma / (Delta + gamma) * (6.43 * (1.0 + 0.536 * U) * D / 2.45)

/-- `pet.priestley_taylor` (documented only): `α Δ A / (λ (Δ + γ))`, `λ = 2.45` MJ kg⁻¹,
`A = R_n - G` in MJ m⁻² day⁻¹; result mm day⁻¹. -/
def priestleyTaylor (alpha Delta gamma A : α) : α := alpha * Delta * A / (2.45 * (Delta + gamma))

/-- `pet.penman_monteith` (EEMT_TOPO-VEG, experimental per SDR-050):
`λET = (Δ A + ρ_a c_p (e_s - e_a)/r_a) / (Δ + γ (1 + r_s/r_a))`, `c_p = 1013` J kg⁻¹ K⁻¹;
`A` in W m⁻², `e_s - e_a` in kPa, resistances in s m⁻¹; result W m⁻². -/
def penmanMonteith (Delta gamma A rhoA vpd ra rs : α) : α :=
  (Delta * A + rhoA * 1013.0 * vpd / ra) / (Delta + gamma * (1.0 + rs / ra))

/-- FAO-56 Eq. 6 wind term `γ (900 / (T + 273)) u₂ (e_s - e_a)`. -/
def fao56WindTerm (gamma T u2 vpd : α) : α := gamma * (900.0 / (T + 273.0)) * u2 * vpd

/-- `pet.fao56_reference_et0` (documented only): FAO-56 Eq. 6,
`(0.408 Δ (R_n - G) + γ 900/(T+273) u₂ (e_s - e_a)) / (Δ + γ (1 + 0.34 u₂))` mm day⁻¹. -/
def fao56ReferenceEt0 (Delta gamma RnG T u2 vpd : α) : α :=
  (0.408 * Delta * RnG + fao56WindTerm gamma T u2 vpd) / (Delta + gamma * (1.0 + 0.34 * u2))

/-- `pet.hargreaves_samani` (documented only): FAO-56 Eq. 52,
`0.0023 (T_mean + 17.8) √(T_max - T_min) R_a`; temperatures in °C, `R_a` and result mm day⁻¹. -/
def hargreavesSamani (Tmean Tmax Tmin Ra : α) : α :=
  0.0023 * (Tmean + 17.8) * Elem.sqrt (Tmax - Tmin) * Ra

end EEMT
