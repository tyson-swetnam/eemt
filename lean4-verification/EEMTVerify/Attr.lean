-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Lean
/-!
# Declaration kinds for the audit

`scripts/Audit.lean` classifies each theorem by these tags (`theorem` when untagged):

* `@[eemt_bridge]`: the kernel at `ℝ` equals a Mathlib-native expression. It says the generic
  definition unfolds as written; it is not a property and is excluded from theorem counts.
* `@[eemt_unit_bridge]`: the kernel read in its units equals a statement about `Qty` values.
* `@[eemt_divergence]`: a legacy or documented form differs from the canonical kernel.
* `@[eemt_helper]`: infrastructure lemma (simp lemmas of the units layer and the like); listed,
  never counted as a theorem.
-/
open Lean

initialize eemtBridgeAttr : TagAttribute ←
  registerTagAttribute `eemt_bridge "EEMT: kernel-at-ℝ bridge (not counted as a theorem)"

initialize eemtUnitBridgeAttr : TagAttribute ←
  registerTagAttribute `eemt_unit_bridge "EEMT: unit bridge between a kernel and quantities"

initialize eemtDivergenceAttr : TagAttribute ←
  registerTagAttribute `eemt_divergence "EEMT: divergence between a legacy form and a kernel"

initialize eemtHelperAttr : TagAttribute ←
  registerTagAttribute `eemt_helper "EEMT: infrastructure lemma (not counted as a theorem)"
