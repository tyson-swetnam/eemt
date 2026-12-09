-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Daily integration kernels (family `radiation`)

r.sun mode 2 ("all-day radiation", GRASS 8.5.0 `raster/r.sun/main.c:1383-1442`) evaluates the
irradiance at a grid of sample times and sums `step × value`. The step is in decimal hours
(SDR-017 A: the CLI takes `--step-minutes` and converts once, `step_h = step_min / 60`). The first
sample is the GRASS half-step-centred rule (SDR-030 A):

    n = floor(t_sr / Δt);  t₁ = (n + 1.5) Δt  if t_sr - n Δt > Δt/2,  else (n + 0.5) Δt

and the loop is a do-while: the sample at `t` is always evaluated, the next one is `t + Δt`, and the
loop stops once `t + Δt > t_ss`.

GRASS runs the loop in hour angles: `T₁ = (t₁ - 12)·π/12`, `T += Δt·π/12` (accumulated), stop once
`T > (t_ss - 12)·π/12` (`HOURANGLE` is the macro `M_PI / 12.`, sunradstruct.h:34). This kernel runs
it in hours. Over ℝ the two are the same loop (multiplication by `π/12 > 0`). In binary64 they are
NOT the same when a sample lands exactly on sunset: the kernel's `t + Δt` is exact on a dyadic grid
and keeps the sample at `t_ss`, while GRASS's accumulated angle can overshoot and drop it. Example
(reference vector `sunset_on_grid_ieee`): `Δt = 0.5`, `t_sr = 6.25`, `t_ss = 17.75` gives 24 samples
ending at 17.75 here and 23 ending at 17.25 in a binary64 transcription of the GRASS 8.5.0 loop
(`eemt-validation-inputs/area-b/fam-radiation/b3b_sample_grid.py`; r.sun itself was not run). The
extra sample is at sunset, where the solar altitude is 0 up to rounding, so its contribution to the
daily sums is 0 up to rounding; the sample count differs by one. The other vector cases keep
sunset off the grid (registry `do_not_plan`). `Elem` has no floor or ceiling, so this family adds
the class `Rounding` (Float: `Float.floor`/`Float.ceil`; ℝ: `Int.floor`/`Int.ceil`).
-/
namespace EEMT.Radiation

/-- Floor and ceiling on a carrier (only the daily-integration kernels need them). -/
class Rounding (α : Type) where
  floor : α → α
  ceil : α → α

instance instRoundingFloat : Rounding Float := ⟨Float.floor, Float.ceil⟩

variable {α : Type} [Elem α] [Rounding α]

/-- `radiation.daily_sample_times`, first sample (SDR-030 A; main.c:1385-1392). -/
def firstSampleTime (dt tsr : α) : α :=
  if 0.5 * dt < tsr - Rounding.floor (tsr / dt) * dt then (Rounding.floor (tsr / dt) + 1.5) * dt
  else (Rounding.floor (tsr / dt) + 0.5) * dt

/-- The do-while loop of main.c:1405-1442 in hours: `t` is a sample; the next one is `t + Δt`
unless `t + Δt > t_ss`. `fuel` bounds the number of samples. -/
def sampleTimesFrom (dt tss : α) : Nat → α → List α
  | 0, _ => []
  | f + 1, t => t :: (if tss < t + dt then [] else sampleTimesFrom dt tss f (t + dt))

/-- Upper bound on the number of samples (r.sun accepts `step ≥` a tiny positive value; 100000
samples cover a 24 h day at a step of 0.00024 h, below any step the pipelines use). -/
def sampleFuel : Nat := 100000

/-- `radiation.daily_sample_times`: the sample times of one day, sunrise `t_sr` and sunset
`t_ss` in solar hours, step `Δt` in hours. -/
def sampleTimes (dt tsr tss : α) : List α :=
  sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)

/-- `Σ f t` over the samples, accumulated left to right from `0`. -/
def sumOver (f : α → α) (ts : List α) : α := ts.foldl (fun acc t => acc + f t) 0.0

/-- The number of samples, as a carrier value. -/
def sampleCount (dt tsr tss : α) : α := sumOver (fun _ => 1.0) (sampleTimes dt tsr tss)

/-- The last sample time (the first one when the list is empty, which never happens). -/
def lastSampleTime (dt tsr tss : α) : α :=
  (sampleTimes dt tsr tss).foldl (fun _ t => t) (firstSampleTime dt tsr)

/-- `radiation.daily_irradiation` (main.c:1411-1431): `H_d = Σ_k Δt · G(t_k) [h₀(t_k) > 0]`,
accumulated as GRASS does (`*Pbeam_e += dfr * ra`). `alt` is the solar altitude at `t`, `g` the
irradiance (W m⁻²) at `t`; the result is Wh m⁻² day⁻¹. -/
def dailyIrradiation (dt : α) (alt g : α → α) (ts : List α) : α :=
  sumOver (fun t => if 0.0 < alt t then dt * g t else 0.0) ts

/-- `radiation.insolation_time` (main.c:1411-1414): `Δt` per sample with `h₀ > 0`, not in cast
shadow (`vis > 0`) and `s₀ > 0`, accumulated as GRASS does (`*Pinsol_t += dfr`). -/
def insolationTime (dt : α) (alt s0 vis : α → α) (ts : List α) : α :=
  sumOver (fun t => if 0.0 < alt t ∧ 0.0 < vis t ∧ 0.0 < s0 t then dt else 0.0) ts

/-- Step contract (SDR-017 A, INTERFACES.md): `--step-minutes` to r.sun's decimal hours. -/
def stepHoursOfMinutes (m : α) : α := m / 60.0

/-- `radiation.doc_sample_count` (documented, not the r.sun rule): `⌈(t_ss - t_sr)/Δt⌉`. -/
def docSampleCount (dt tsr tss : α) : α := Rounding.ceil ((tss - tsr) / dt)

end EEMT.Radiation
