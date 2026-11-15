-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# NPP and EEMT kernels (family `npp_eemt`)

Registry rows: `equations/registry.toml`, family `npp_eemt`.
-/
namespace EEMT
variable {α : Type} [Elem α]

/-- `npp_eemt.lieth_temp` (SDR-001 A): Lieth (Miami) temperature-limited NPP,
`NPP_T = 3000 / (1 + exp(1.315 - 0.119 T))`, `T` in °C, result in g m⁻² yr⁻¹ dry matter.
Lieth 1975 as restated in doi:10.5194/hess-16-725-2012 p. 729 (secondary-read). -/
def nppTemp (T : α) : α :=
  3000.0 / (1.0 + Elem.exp (1.315 - 0.119 * T))

end EEMT
