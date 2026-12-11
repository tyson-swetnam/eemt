-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Calendar, aggregation and unit-conversion kernels (family `time`)

Registry rows: `equations/registry.toml`, family `time` (tiers 1 and 2). Canonical forms follow
the approved decisions SDR-018 A (calendar), SDR-017 A (step in minutes, converted once to
hours), SDR-002 A (days-in-period share), SDR-022 A / SDR-023 A (Wh, J, MJ; 365-day year),
SDR-038 A (1 mm of water = 1 kg m⁻²), SDR-039 A (day-weighted annual mean), SDR-041 A
(sums and means over complete periods).

Calendar tables are natural-number functions (`…N`), so partition and counting statements are
decided by evaluation. Each row's carrier kernel lifts them with `natE`, which is the value a
decimal literal `n.0` elaborates to (`OfScientific.ofScientific n false 0`); it is exact in
binary64 for `n < 2^53`. Month and day indices are 1-based (January = 1, January 1 = day 1);
the tables return 0 outside 1..12.

Sums are left folds in ascending day (or month) order, as a loop `acc += x[d]` runs; a consumer
that sums in another order (for example NumPy's pairwise `np.sum`) agrees only up to the row's
tolerance.

Code and documentation `path:line` citations in this family (here, in `EEMTKernel.TimeLegacy`
and in `EEMTVerify.Time.*`) refer to master commit `1bc6e9d`, the registry's `[meta] legacy_base`.
-/
namespace EEMT.Time
variable {α : Type} [Elem α]

/-- A natural number as a carrier value (the elaboration of the decimal literal `n.0`). -/
def natE (n : Nat) : α := OfScientific.ofScientific n false 0

/-! ## Calendar tables -/

/-- The three month-length tables of SDR-018 A. -/
inductive Cal where
  /-- non-leap Gregorian year, 365 days -/
  | nonLeap
  /-- leap Gregorian year, 366 days (rsun-cli `--year` only; not a Daymet calendar) -/
  | leap
  /-- Daymet V4 leap year: February 29 present, December 31 dropped, 365 days -/
  | daymetLeap

/-- `time.month_days_nonleap`: (31,28,31,30,31,30,31,31,30,31,30,31). -/
def monthDaysNonLeapN : Nat → Nat
  | 1 => 31 | 2 => 28 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31 | _ => 0

/-- `time.month_days_leap`: (31,29,31,30,31,30,31,31,30,31,30,31). -/
def monthDaysLeapN : Nat → Nat
  | 1 => 31 | 2 => 29 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31 | _ => 0

/-- `time.month_days_daymet_leap`: (31,29,31,30,31,30,31,31,30,31,30,30) (Daymet V4 R1 User
Guide, doi:10.3334/ORNLDAAC/2129, p.3 'The Daymet Calendar'). -/
def monthDaysDaymetLeapN : Nat → Nat
  | 1 => 31 | 2 => 29 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 30 | _ => 0

/-- Month length in calendar `c`. -/
def monthDaysN : Cal → Nat → Nat
  | .nonLeap => monthDaysNonLeapN
  | .leap => monthDaysLeapN
  | .daymetLeap => monthDaysDaymetLeapN

/-- Number of days in the year of calendar `c`. -/
def daysInYearN : Cal → Nat
  | .nonLeap => 365
  | .leap => 366
  | .daymetLeap => 365

/-- Last day-of-year of month `m`: `e_m = Σ_{k=1}^{m} D_k`. -/
def monthEndN (c : Cal) (m : Nat) : Nat := ((List.range' 1 m).map (monthDaysN c)).sum

/-- First day-of-year of month `m`: `s_m = 1 + Σ_{k=1}^{m-1} D_k`. -/
def monthStartN (c : Cal) (m : Nat) : Nat := monthEndN c (m - 1) + 1

/-- The days of month `m`, ascending: `s_m, …, e_m`. -/
def monthDayList (c : Cal) (m : Nat) : List Nat := List.range' (monthStartN c m) (monthDaysN c m)

/-- `month(d) = min { m : d ≤ e_m }` (0 when no month qualifies). -/
def doyToMonthN (c : Cal) (d : Nat) : Nat :=
  ((List.range' 1 12).find? (fun m => decide (d ≤ monthEndN c m))).getD 0

/-- (month, day of month) of day-of-year `d`. -/
def dateOfN (c : Cal) (d : Nat) : Nat × Nat :=
  (doyToMonthN c d, d + 1 - monthStartN c (doyToMonthN c d))

/-- Gregorian leap rule as written in rsun-cli `main.rs:109-112`. -/
def isLeapYearB (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- The calendar of a Daymet-paired series in year `y` (SDR-018 A). -/
def daymetCal (y : Nat) : Cal := if isLeapYearB y then .daymetLeap else .nonLeap

/-! ## Carrier kernels of the calendar rows -/

/-- `time.month_days_nonleap` -/
def monthDaysNonLeap (m : Nat) : α := natE (monthDaysNonLeapN m)
/-- `time.month_days_leap` -/
def monthDaysLeap (m : Nat) : α := natE (monthDaysLeapN m)
/-- `time.month_days_daymet_leap` -/
def monthDaysDaymetLeap (m : Nat) : α := natE (monthDaysDaymetLeapN m)
/-- `D_m` of calendar `c` as a carrier value (the divisor of a monthly mean). -/
def monthDays (c : Cal) (m : Nat) : α := natE (monthDaysN c m)

/-- `time.is_leap_year`: 1.0 for a leap year, 0.0 otherwise. -/
def isLeapYear (y : Nat) : α := if isLeapYearB y then 1.0 else 0.0

/-- `time.month_doy_range`: `(s_m, e_m)`. -/
def monthRange (c : Cal) (m : Nat) : α × α := (natE (monthStartN c m), natE (monthEndN c m))

/-- `time.doy_to_month` -/
def doyToMonth (c : Cal) (d : Nat) : α := natE (doyToMonthN c d)

/-- `time.solar_day_index` (SDR-018 A): the r.sun day number is the Daymet yday, 1..365, in
every year. -/
def solarDayOfYday (yday : Nat) : α := natE yday

/-- The r.sun day angle `2π d / 365.25` (GRASS 8.5.0 `raster/r.sun/main.c:2124`). -/
def rsunDayAngle (d : α) : α := 2.0 * Elem.pi * d / 365.25

/-! ## Aggregation -/

/-- Left fold `acc + f d` over `ds`, starting at 0. -/
def foldSum (f : Nat → α) (ds : List Nat) : α := ds.foldl (fun acc d => acc + f d) 0.0

/-- `time.monthly_sum`: `X_m = Σ_{d=s_m}^{e_m} x_d`. -/
def monthlySum (c : Cal) (x : Nat → α) (m : Nat) : α := foldSum x (monthDayList c m)

/-- `time.monthly_mean`: `x̄_m = X_m / D_m`. -/
def monthlyMean (c : Cal) (x : Nat → α) (m : Nat) : α := monthlySum c x m / monthDays c m

/-- `time.annual_sum`: `X_yr = Σ_{m=1}^{12} X_m`. -/
def annualSum (c : Cal) (x : Nat → α) : α := foldSum (monthlySum c x) (List.range' 1 12)

/-- `time.annual_mean_weighted` (SDR-039 A): `x̄_yr = Σ_m D_m x̄_m / N`. -/
def annualMeanWeighted (c : Cal) (xbar : Nat → α) : α :=
  foldSum (fun m => monthDays c m * xbar m) (List.range' 1 12) / natE (daysInYearN c)

/-- `time.annual_rate_to_period` (SDR-002 A): `A_p = R_yr n_p / N`. -/
def annualRateToPeriod (R n N : α) : α := R * n / N

/-! ## Unit conversions -/

/-- `time.seconds_per_period`: `τ_p = 86400 n_p` s. -/
def secondsPerDays (n : α) : α := 86400.0 * n

/-- `time.period_total_to_flux`: `φ = X_p / (86400 n_p)`. -/
def periodTotalToFlux (X n : α) : α := X / secondsPerDays n

/-- `time.j_to_mj`: `E[MJ] = E[J] / 10^6`. -/
def jToMJ (x : α) : α := x / 1000000.0

/-- `time.flux_to_period_energy`: `E_p[MJ m⁻²] = Φ[W m⁻²] · 86400 n_p / 10^6`. -/
def fluxToPeriodEnergyMJ (Φ n : α) : α := jToMJ (Φ * secondsPerDays n)

/-- `time.power_time_energy`: `E[Wh m⁻²] = Φ[W m⁻²] Δt[h]`. -/
def stepEnergyWh (Φ dt : α) : α := Φ * dt

/-- `time.step_minutes_to_hours` (SDR-017 A): `Δt_h = Δt_min / 60`. -/
def stepMinutesToHours (s : α) : α := s / 60.0

/-- `time.wh_to_j`: `E[J] = 3600 E[Wh]`. -/
def whToJ (x : α) : α := 3600.0 * x

/-- `time.wh_to_mj`, the documented one-step form `E[MJ] = 0.0036 E[Wh]`. -/
def whToMJ (x : α) : α := 0.0036 * x

/-- `time.mm_to_m`: `h[m] = h[mm] / 1000`. -/
def mmToM (h : α) : α := h / 1000.0

/-- `time.depth_to_areal_mass` (SDR-038 A uses `ρ_w = 1000`): `m_A = ρ_w h[mm] / 1000`. -/
def depthMmToArealMass (rho h : α) : α := rho * mmToM h

/-- `time.cm_to_mm`: `h[mm] = 10 h[cm]`. -/
def cmToMm (h : α) : α := 10.0 * h

/-- `time.g_to_kg`: `m[kg] = m[g] / 1000`. -/
def gToKg (m : α) : α := m / 1000.0

/-- `time.celsius_to_kelvin`: `T[K] = t[°C] + 273.15`. -/
def celsiusToKelvin (t : α) : α := t + 273.15

/-- `time.daymet_dayl_hours`: `H_d[h d⁻¹] = dayl[s d⁻¹] / 3600`. -/
def daylToHours (dayl : α) : α := dayl / 3600.0

/-- `time.pa_to_hpa`: `p[hPa] = p[Pa] / 100` (hecto = 10², SI Brochure 9th ed. Table 7). The
Pa → kPa row `time.pa_to_kpa` uses `EEMT.Climate.paToKPa`. -/
def paToHPa (p : α) : α := p / 100.0

/-- `time.depth_per_period_to_rate` (SDR-042 B): `q[m s⁻¹] = (h[mm] / 1000) / (86400 n_p)`,
composed from `mmToM` and `periodTotalToFlux`. -/
def depthPerPeriodToRate (h n : α) : α := periodTotalToFlux (mmToM h) n

/-! ## Documented forms (for the documented-equals-implemented properties) -/
namespace Doc

/-- docs/algorithms/solar-radiation.md:170-172: `instantaneous * (step_minutes * 60)` J m⁻²,
returned `/ 3600` as Wh m⁻² (one time step). -/
def stepEnergyJThenWh (Φ s : α) : α := Φ * (s * 60.0) / 3600.0

/-- docs/grass-gis/index.md:304-307: half-open Python ranges `range(a, b)` per month. -/
def grassGisMonthRangesN : Nat → Nat × Nat
  | 1 => (1, 32) | 2 => (32, 60) | 3 => (60, 91) | 4 => (91, 121) | 5 => (121, 152)
  | 6 => (152, 182) | 7 => (182, 213) | 8 => (213, 244) | 9 => (244, 274) | 10 => (274, 305)
  | 11 => (305, 335) | 12 => (335, 366) | _ => (0, 0)

/-- rsun/rsun-core/src/types.rs:81-84, `MONTH_DAYS`: the inclusive (first, last) day-of-year pairs
of the non-leap year as rsun-core writes them, transcribed literally (not computed from
`monthDaysN`), so that statements comparing it with `monthStartN`/`monthEndN` compare two
independent tables. -/
def rsunMonthDaysN : Nat → Nat × Nat
  | 1 => (1, 31) | 2 => (32, 59) | 3 => (60, 90) | 4 => (91, 120) | 5 => (121, 151)
  | 6 => (152, 181) | 7 => (182, 212) | 8 => (213, 243) | 9 => (244, 273) | 10 => (274, 304)
  | 11 => (305, 334) | 12 => (335, 365) | _ => (0, 0)

/-- rsun/rsun-core/src/types.rs:87-90, `MONTH_DAYS_LEAP`, transcribed literally. -/
def rsunMonthDaysLeapN : Nat → Nat × Nat
  | 1 => (1, 31) | 2 => (32, 60) | 3 => (61, 91) | 4 => (92, 121) | 5 => (122, 152)
  | 6 => (153, 182) | 7 => (183, 213) | 8 => (214, 244) | 9 => (245, 274) | 10 => (275, 305)
  | 11 => (306, 335) | 12 => (336, 366) | _ => (0, 0)

/-- The registry's single-quotient form of `time.depth_per_period_to_rate`:
`h / (1000 · 86400 · n_p)`. -/
def depthRateOneQuotient (h n : α) : α := h / (1000.0 * 86400.0 * n)

/-- The weighted annual mean as the merged record `support.annual_tmean` writes it (registry row
`time.annual_mean_weighted`): `T̄_year = Σ_m d_m T̄_m / Σ_m d_m` for arbitrary weights `d_m`
over months 1..12; the denominator is the sum of the weights, not a year length. -/
def weightedMeanGen (w xbar : Nat → α) : α :=
  foldSum (fun m => w m * xbar m) (List.range' 1 12) / foldSum w (List.range' 1 12)

end Doc
end EEMT.Time
