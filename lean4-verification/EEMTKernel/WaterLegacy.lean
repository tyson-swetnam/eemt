-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Water
/-!
# Legacy and documented variants of the water kernels (test oracles only)

Each definition transcribes one code or documentation location. Line numbers are those of this
tree; the registry's `legacy` locations predate the SPDX-header commit `df8bbcb` and are four or
five lines lower for the shell and Python files. They exist so that the divergence theorems in
`EEMTVerify.Water.Legacy` and the legacy reference vectors (`equations/refvec/water_legacy.json`)
can name them. The owner asked for no legacy reproduction mode (INTERFACES.md), so nothing here is
a canonical kernel. Where the legacy code has a value the carrier cannot represent (r.mapcalc
`NULL`, numpy `NaN`), the transcription covers only the inputs where the code yields a number.
-/
namespace EEMT.Legacy
variable {α : Type} [Elem α]

namespace Reemt

/-- `eemt/eemt/reemt.sh:201` (E_ppt_trad): the effective-precipitation factor
`(prcp - (PET_Trad*10))`, with `E = PET_Trad*10` (the `*10` is the pet family's SDR-007). No
clamp. -/
def peffTrad (P E : α) : α := P - E

/-- `eemt/eemt/reemt.sh:190, 192`: `twi_median=median(twi)` and `a_i = twi/twi_median`.
r.mapcalc `median()` with one argument returns that argument (S1, executed), so per cell
`a_i = twi / twi` (`NULL` where `twi = 0`, not represented here). -/
def mcwiAlpha (x : α) : α := x / x

/-- The Budyko ratio exactly as reemt.sh:194 writes it, constants inline:
`1+(PET_topo/prcp)-(1+(PET_topo/prcp)^2.63)^(1/2.63)` with `φ = PET_topo/prcp`. -/
def budykoInline (φ : α) : α :=
  1.0 + φ - Elem.rpow (1.0 + Elem.rpow φ 2.63) (1.0 / 2.63)

/-- `eemt/eemt/reemt.sh:194`: `AET_zb = if(tmean_topo > 0, prcp*(1+(PET_topo/prcp)-...), 0)`,
no guard on `prcp` (at `prcp = 0` r.mapcalc yields `NULL`; over ℝ `x / 0 = 0`, so only `P > 0` is
a faithful transcription). -/
def aetZb (T P E : α) : α := if 0.0 < T then P * budykoInline (E / P) else 0.0

/-- `eemt/eemt/reemt.sh:197`: `F = if(prcp > 0, a_i*P_eff, 0)`. -/
def fGuarded (P a peff : α) : α := if 0.0 < P then a * peff else 0.0

end Reemt

namespace Python

/-- `scripts/eemt_smoke_test.py:635-636` (also `:798-799` and the streaming and Pinaleno
copies): `prcp_safe = max(prcp, eps)`, `eps = 1e-10`;
`pet_ratio = where(prcp > 0, PET/prcp_safe, 0)`. -/
def petRatio (P E : α) : α :=
  if 0.0 < P then E / EEMT.Water.maxOf P 1e-10 else 0.0

/-- `scripts/eemt_smoke_test.py:637-639` without the temperature gate:
`prcp * (1 + pet_ratio - (1 + pet_ratio**2.63)**(1/2.63))`. -/
def aetBudyko (P E : α) : α := P * EEMT.budykoRatio (petRatio P E) 2.63

/-- `scripts/eemt_smoke_test.py:630-633` (also `:693-696`, `seaz_eemt_streaming.py`,
`eemt_pinaleno_year.py`): `a_i = twi / twi_median`, `twi_median` the spatial `np.nanmedian` of the
valid cells, replaced by `1.0` when it is `0`. The median is an input. -/
def mcwiAlphaMedian (x med : α) : α :=
  x / (if med < 0.0 then med else if 0.0 < med then med else 1.0)

end Python

namespace Smoke

/-- `scripts/eemt_smoke_test.py:299-302`: `tan_slope = max(tan(slope_rad), 0.001)`,
`contributing_area = flow_acc * CELL_AREA` (`CELL_AREA = 100.0` at `:54`: a 10 m cell
hard-coded), `twi = log(contributing_area / tan_slope)`. -/
def twi (n β : α) : α := Elem.log (n * 100.0 / EEMT.Water.maxOf (Elem.tan β) 0.001)

/-- The legacy contributing area `n · c · c` (m², `flow_acc * CELL_AREA` with `c` the cell
size): a total area, not a specific one. -/
def area (n c : α) : α := n * c * c

end Smoke

namespace Precompute

/-- `pinaleno/scripts/precompute_twi.sh:36`:
`twi = log( (abs(flow_acc) * 100.0) / max(tan(slope_rad), 0.001) )`. r.mapcalc `tan` takes
degrees, so a slope in radians `β` is evaluated as `tan(β · π / 180)`. -/
def twi (n β : α) : α :=
  Elem.log (Elem.abs n * 100.0 / EEMT.Water.maxOf (Elem.tan (β * Elem.pi / 180.0)) 0.001)

end Precompute

namespace Docs

/-- `docs/workflows/index.md:686-687`, `docs/algorithms/eemt-calculations.md:351-355`:
`p_eff = precip - aet`, no clamp (EEMT_TOPO-VEG). -/
def peffTopoVeg (P A : α) : α := P - A

/-- `docs/algorithms/topographic-analysis.md:57-58`: the docs floor the ANGLE,
`ln(a / tan(max(β, 0.001)))`. -/
def twiAngleFloor (a β : α) : α := Elem.log (a / Elem.tan (EEMT.Water.maxOf β 0.001))

/-- `docs/algorithms/topographic-analysis.md` (`d8_flow_direction`, neighbour table): the tuples
`(di, dj, code)` as printed; the code applies them as `ni, nj = i + di, j + dj`, i.e. as
(row, column) offsets. -/
def d8Neighbors : List (Int × Int × Nat) :=
  [(-1, 1, 32), (0, 1, 64), (1, 1, 128), (-1, 0, 16), (1, 0, 1), (-1, -1, 8), (0, -1, 4),
    (1, -1, 2)]

/-- The docstring diagram of the same function (`32 64 128 / 16 X 1 / 8 4 2`) as (row, column)
offsets, rows increasing downwards: code 64 is north `(-1, 0)`, code 1 is east `(0, 1)`. -/
def d8Diagram : Nat → Int × Int
  | 32 => (-1, -1)
  | 64 => (-1, 0)
  | 128 => (-1, 1)
  | 16 => (0, -1)
  | 1 => (0, 1)
  | 8 => (1, -1)
  | 4 => (1, 0)
  | 2 => (1, 1)
  | _ => (0, 0)

end Docs
end EEMT.Legacy
