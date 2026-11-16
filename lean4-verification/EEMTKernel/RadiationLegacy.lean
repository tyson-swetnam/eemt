-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Radiation
import EEMTKernel.RadiationDaily
/-!
# Legacy radiation kernels (test oracles only)

Each definition transcribes a code location that an approved decision replaces. They exist to pin
what the legacy code computes (divergence theorems in `EEMTVerify.Radiation.*`, vectors in
`equations/refvec/radiation_legacy.json`) and are removed together with the code they describe
(owner, 2026-11-15: no legacy reproduction mode). Line numbers are those of `master` (1bc6e9d), as
in the registry; on the SPDX-headed stack the rsun files are shifted by 4 lines.

| Definition | Code | Decision |
|---|---|---|
| `rsunCosIncidence` (with `rsunSinPhiL`, `rsunQ1`, `rsunNum`, `rsunLambda`) | `rsun/rsun-core/src/radiation.rs:166-212` (`cos_incidence`, the GRASS `lumcline2` Jenco form) | SDR-021 |
| `rsunFlat` | `rsun/rsun-core/src/radiation.rs:119` (`slope.abs() < 1e-6`) | SDR-021 |
| `rsunAspectInternal` | `rsun/rsun-core/src/lib.rs:77-86` (the `90 - c` / `450 - c` conversion) | SDR-021 |
| `rsunPipelineCosIncidence` | the two above as `compute_day` chains them (lib.rs:77-86,120) | SDR-021 |
| `rsunFirstSampleTime`, `rsunSampleTimes` | `rsun/rsun-core/src/lib.rs:93-107,149` (ceil rule, while loop) | SDR-030 |
| `stepHoursAsPassed` | `eemt/eemt/rsun.sh:171,180`, `sol/sol/rsun.sh:176` (`step=15` passed as hours) | SDR-017 |
| `defaultLinke` | `rsun/rsun-core/src/types.rs:16` and the pipelines (3.0) | SDR-069 |
| `nbSlopeFactor` | `notebooks/01_background/02_solar_topography.ipynb` cell 8 (South-origin azimuth) | SDR-026 |
-/
namespace EEMT.Radiation.Legacy
variable {α : Type} [Elem α]

/-- rsun `sin_phi_l` (radiation.rs:184): `-cos φ cos u sin v + sin φ sin u` with
`u = π/2 - slope`, `v = π/2 + aspect` (GRASS main.c:1925-1940 is the same expression with
`sin(-φ)`, `cos(-φ)`). -/
def rsunSinPhiL (slope aspect lat : α) : α :=
  -Elem.cos lat * Elem.cos (Elem.pi / 2.0 - slope) * Elem.sin (Elem.pi / 2.0 + aspect) +
    Elem.sin lat * Elem.sin (Elem.pi / 2.0 - slope)

/-- rsun `q1` (radiation.rs:185): `sin φ cos u sin v + cos φ sin u`. -/
def rsunQ1 (slope aspect lat : α) : α :=
  Elem.sin lat * Elem.cos (Elem.pi / 2.0 - slope) * Elem.sin (Elem.pi / 2.0 + aspect) +
    Elem.cos lat * Elem.sin (Elem.pi / 2.0 - slope)

/-- rsun numerator `-cos u cos v` of `tan λ'` (radiation.rs:188). -/
def rsunNum (slope aspect : α) : α :=
  -Elem.cos (Elem.pi / 2.0 - slope) * Elem.cos (Elem.pi / 2.0 + aspect)

/-- rsun `longit_l - time_offset` (radiation.rs:187-201): `atan(num/q1)` when `|q1| > 1e-10`,
else `π/2`; minus `π` when `should_be_best_am ≠ is_best_am`. -/
def rsunLambda (num q1 aspect : α) : α :=
  if 0.0000000001 < Elem.abs q1 then
    (if 0.0 < aspect ∧ aspect ≤ Elem.pi then
      (if 0.0 < num / q1 then Elem.atan (num / q1) else Elem.atan (num / q1) - Elem.pi)
    else (if 0.0 < num / q1 then Elem.atan (num / q1) - Elem.pi else Elem.atan (num / q1)))
  else (if 0.0 < aspect ∧ aspect ≤ Elem.pi then Elem.pi / 2.0 else Elem.pi / 2.0 - Elem.pi)

/-- `longit_l - time_offset` of `rsun cos_incidence` for its arguments. -/
def rsunLongitOffset (slope aspect lat : α) : α :=
  rsunLambda (rsunNum slope aspect) (rsunQ1 slope aspect lat) aspect

/-- rsun `cos_incidence(slope, aspect, latitude, declination, time_angle)`
(radiation.rs:166-212), transcribed: Jenco transform with the GRASS 12-hour shift and the
`|q1| > 1e-10` test. `aspect` is the internal angle the caller passes (radians). -/
def rsunCosIncidence (slope aspect lat decl ta : α) : α :=
  Elem.cos (Elem.asin (rsunSinPhiL slope aspect lat)) * Elem.cos decl *
      Elem.cos (-ta - rsunLongitOffset slope aspect lat) +
    rsunSinPhiL slope aspect lat * Elem.sin decl

/-- rsun `compute_day` aspect conversion (lib.rs:77-86): compass degrees to the "r.sun internal"
angle in radians, `0 ↦ 0`, `c < 90 ↦ 90 - c`, else `450 - c` (`.to_radians()` = `· (π/180)`). -/
def rsunAspectInternal (cdeg : α) : α :=
  if cdeg < 0.0 ∨ 0.0 < cdeg then
    (if cdeg < 90.0 then (90.0 - cdeg) * (Elem.pi / 180.0) else (450.0 - cdeg) * (Elem.pi / 180.0))
  else 0.0

/-- The legacy rsun chain for a compass aspect `A_N` in radians (read from a raster in degrees):
`cos_incidence(slope, rsunAspectInternal(A_N·180/π), lat, decl, T)`. Same inputs as the canonical
`cosIncidence φ δ T γ A_N`. -/
def rsunPipelineCosIncidence (φ δ T γ an : α) : α :=
  rsunCosIncidence γ (rsunAspectInternal (an * (180.0 / Elem.pi))) φ δ T

/-- rsun's horizontal predicate (radiation.rs:119): 1 when `|γ| < 1e-6`, else 0 (SDR-021 A
flags flat by slope = 0). -/
def rsunFlat (γ : α) : α := if Elem.abs γ < 0.000001 then 1.0 else 0.0

/-- Legacy default Linke turbidity (3.0) that SDR-069 replaces by 1.9. -/
def defaultLinke : α := 3.0

/-- The notebook slope factor (02_solar_topography.ipynb cell 8): the compass-frame formula fed
the South-origin azimuth `A_nb = A_N - π` (SDR-026). Same inputs as `Radiation.nbSlopeFactor`. -/
def nbSlopeFactor (h β a an : α) : α := Radiation.nbSlopeFactor h β a (an - Elem.pi)

variable [Radiation.Rounding α]

/-- rsun first sample (lib.rs:93-98): `ceil(t_sr/Δt) Δt`, or `Δt` when `t_sr ≤ 0`. -/
def rsunFirstSampleTime (dt tsr : α) : α :=
  if tsr ≤ 0.0 then dt else Radiation.Rounding.ceil (tsr / dt) * dt

/-- rsun loop (lib.rs:107,149): a while loop (no forced first sample) with the test
`T ≤ T_ss + 1e-9` in hour angle, i.e. `t ≤ t_ss + 1e-9·12/π` in hours. -/
def rsunSampleTimesFrom (dt tss : α) : Nat → α → List α
  | 0, _ => []
  | f + 1, t =>
    if t ≤ tss + 0.000000001 * (12.0 / Elem.pi) then t :: rsunSampleTimesFrom dt tss f (t + dt)
    else []

/-- rsun sample times of one day. -/
def rsunSampleTimes (dt tsr tss : α) : List α :=
  rsunSampleTimesFrom dt tss Radiation.sampleFuel (rsunFirstSampleTime dt tsr)

/-- The number of rsun samples, as a carrier value. -/
def rsunSampleCount (dt tsr tss : α) : α :=
  Radiation.sumOver (fun _ => 1.0) (rsunSampleTimes dt tsr tss)

/-- The step the legacy pipelines hand to r.sun: the minutes value itself, read by r.sun as
hours (SDR-017). -/
def stepHoursAsPassed (m : α) : α := m

end EEMT.Radiation.Legacy
