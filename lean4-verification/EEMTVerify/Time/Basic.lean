-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTVerify.Units.SI
import EEMTVerify.Units.Temperature
/-!
# `time` family: shared lemmas

`natE` at ℝ is the natural-number cast, the left fold `foldSum` is the list sum, and a sum of
quantities of one dimension keeps that dimension. Units that `EEMTVerify.Units.SI` does not
define (minute, centimetre, mega-joule per square metre per year) are defined here.
-/
namespace EEMT.Time
open EEMT.Units

/-- `natE n` at ℝ is `(n : ℝ)`. -/
@[eemt_helper] theorem natE_real (n : ℕ) : (natE n : ℝ) = n := by
  show (OfScientific.ofScientific n false 0 : ℝ) = n
  simp only [OfScientific.ofScientific]
  simp [Rat.ofScientific_false_def]
  norm_cast

/-- Bridge 1 of the fold: unfolds as written. -/
@[eemt_bridge] theorem foldSum_real' (f : ℕ → ℝ) (ds : List ℕ) :
    foldSum f ds = ds.foldl (fun acc d => acc + f d) (0.0 : ℝ) := rfl

/-- Bridge 2 of the fold: the left fold from 0 is the list sum. -/
@[eemt_bridge] theorem foldSum_real (f : ℕ → ℝ) (ds : List ℕ) :
    foldSum f ds = (ds.map f).sum := by
  have gen : ∀ acc : ℝ, ds.foldl (fun acc d => acc + f d) acc = acc + (ds.map f).sum := by
    induction ds with
    | nil => intro acc; simp
    | cons t ts ih => intro acc; simp [List.foldl_cons, ih]; ring
  rw [foldSum_real', gen]; norm_num

/-- Sum of a list of quantities of one dimension. -/
noncomputable def qtySum {d : Dim} (qs : List (Qty d)) : Qty d := qs.foldl (· + ·) 0

@[eemt_helper] theorem qtySum_valIn {d : Dim} (u : Unit d) (x : ℕ → ℝ) (ds : List ℕ) :
    (qtySum (ds.map fun i => Qty.of (x i) u)).valIn u = (ds.map x).sum := by
  have hu := u.pos.ne'
  have gen : ∀ acc : Qty d, (ds.map fun i => Qty.of (x i) u).foldl (· + ·) acc
      = ⟨acc.si + (ds.map x).sum * u.factor⟩ := by
    induction ds with
    | nil => intro acc; simp
    | cons t ts ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, ih, List.sum_cons]
      congr 1
      simp only [Qty.add_si, Qty.of_si]
      ring
  simp only [qtySum, gen, Qty.valIn]
  show (0 + (ds.map x).sum * u.factor) / u.factor = _
  field_simp
  ring

/-- one minute, 60 s -/
noncomputable def minute : Unit Dim.time := ⟨60, by norm_num⟩
/-- one centimetre, 1/100 m -/
noncomputable def centimeter : Unit Dim.length := ⟨1 / 100, by norm_num⟩

end EEMT.Time
