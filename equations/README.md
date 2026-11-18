<!-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam -->
<!-- SPDX-License-Identifier: BSD-3-Clause -->

# Equation registry and science decisions

This directory is the cross-language contract for every equation the EEMT code, documentation and
Lean project use.

| Path | What | Written by |
|---|---|---|
| `registry.toml` | one row per equation: canonical form, source, legacy locations, links, planned properties | hand-maintained |
| `decisions.toml` | science decision register (`SDR-nnn`); only the owner sets `approved_*` | hand-maintained |
| `generated/registry.json` | both TOML files as deterministic JSON, for tools that cannot read TOML | `eqreg build-index` |
| `FINDINGS.md` | findings ledger and decision table | `eqreg render-findings` |
| `refvec/<family>.json`, `refvec/index.json` | reference vectors (schema `eemt-refvec/1`) | `lake exe refvec` |
| `audit/lean-audit.json` | axiom audit of the compiled Lean environment | `lean4-verification/scripts/Audit.lean` |
| `audit/baseline-v4.16.0.json` | the same audit of the legacy Lean project (Lean v4.16.0), for comparison | one-off, S1 |

Generated files are never edited by hand; regenerate them and commit the result.

## Tools

`tools/eqreg` is standard-library Python (3.12+). From the repository root:

```bash
python3 -m tools.eqreg check                    # schema and cross-reference checks
python3 -m tools.eqreg build-index [--check]    # write (or drift-check) generated/registry.json
python3 -m tools.eqreg render-findings [--check]  # write (or drift-check) FINDINGS.md
python3 -m tools.eqreg signoff --base REF       # science sign-off gate over REF..HEAD
```

`python3 -I tools/eqreg <command>` works from any directory (`-m` needs the repository root on
`sys.path`, which `-I` removes). Every command takes `--root DIR`.

`check` fails on: TOML that does not parse; a row or decision field outside the schema below;
duplicate row or decision ids; decision numbers that are not contiguous from `SDR-001`; a decision
naming an equation that is not a row; a row naming a decision (`decision`, `related_decisions`)
that does not exist; an approved decision without `approved_option`, `approved_by = "human:..."`,
`approved_on` (`YYYY-MM-DD`) and `approval_note`; `approved_*` set on a decision that is not
approved; and, once the generated files exist, a Lean name of a ported row, or of a `proved` or
`restated` property on any row (ported or not), that is missing from the audit or has the wrong
kind, or a reference-vector index entry whose tolerance, inputs or
kernel differ from the row. It warns (without failing) on free-text `n/a` reasons and free-text
`related` entries kept from the family files.

Legacy citations: every `path:line` citation (a row's `legacy`, its merged-row records' `legacy`,
and the `source` of each `lean.legacy_refvec` entry) refers to the commit in `[meta] legacy_base`
(`1bc6e9d`, master before this work), not to the branch that ships the registry. `check` reads each
cited file at that commit with `git cat-file` and fails when the file is missing or the line lies
past its end, for rows whose `lean.status` is `ported`; on other rows the same problem is a
warning. Citations without a `path:line` prefix are not checked, and without git (or without that
commit) the check is skipped with a warning. It checks that the location exists, not what the line
says.

`signoff --base REF` lists every commit in `REF..HEAD` whose message ends with the trailer
`Science-output: yes` and whose `SDR:` trailer is missing, unknown, or names a decision that is not
`approved`; the exit status is 1 if there is any. A commit that changes a number a pipeline writes
carries both trailers (`INTERFACES.md`, commit rules).

## `registry.toml`

```toml
[meta]
schema = 1
strict = { lean = false, vectors = false, rust = false, python = false, grass = false, docs = false }
legacy_base = '1bc6e9d'         # commit that every legacy path:line citation refers to

[[equation]]
id = 'npp_eemt.lieth_temp'      # '<family>.<name>', unique, stable
family = 'npp_eemt'             # solar radiation horizon time terrain climate pet water npp_eemt biomass support
tier = 1                        # 1 pipeline science, 2 documented but not implemented, 3 support mathematics
claim = 'empirical'             # identity | model | empirical
name = '...'
latex = '...'                   # canonical form (literal string: backslashes are not escapes)
domain = '...'                  # free text; the machine-readable domain is lean.refvec.domain
decision = 'SDR-001'            # optional: the decision that fixes the canonical form
related_decisions = ['SDR-002'] # optional
inventory = [...]               # explorer inventory ids this row covers
legacy = ['path:line', ...]     # code and doc copies of the relation as they exist today
property = [                    # planned and proved properties (kinds W B M L U E X; families may use longer names)
  { kind = 'B', statement = '...', status = 'proved', lean = 'EEMT.nppTemp_lt' },
  { kind = 'L', statement = '...' },                       # status defaults to 'planned'
]
[equation.source]
key = 'Lieth1975'
locator = '...'
verification = 'secondary-read' # primary-read | secondary-read | recalled | unsourced (owner, 2026-11-15)
[equation.lean]                 # optional; status defaults to 'planned'
status = 'ported'               # planned | ported
kernel = 'EEMT.nppTemp'         # generic kernel in EEMTKernel (audit kind 'def')
bridges = ["EEMT.nppTemp_real'", 'EEMT.nppTemp_real']   # audit kind 'bridge', at least two
theorems = ['EEMT.nppTemp_pos']                       # audit kind 'theorem' or 'divergence'
unit_bridges = ['EEMT.Units.nppTemp_units']           # audit kind 'unit-bridge'
refvec = { inputs = ['T_degC'], outputs = ['npp_g_m2_yr'], domain = { T_degC = [-60.0, 60.0] }, tolerance = { rel = 1e-12, abs = 1e-9 } }
legacy_refvec = [               # optional: legacy test oracles (EEMT.<Family>.Legacy.*), one per legacy kernel
  { kernel = 'EEMT.Time.Legacy.monthRangeSol', inputs = ['month'], outputs = ['first_doy', 'last_doy'], domain = { month = [1.0, 12.0] }, tolerance = { rel = 0.0, abs = 0.0 }, source = 'sol/sol/run-workflow:32' },
]
[equation.code]                 # python rust grass cuda wgsl
python = { symbol = 'eemt_core.equations:npp_lieth_temp', status = 'pending' }
rust = { status = 'n/a', reason = 'not-in-rsun' }
[equation.docs]
status = 'divergent'
[[equation.term]]               # one per symbol: symbol, role, unit, dimension (+ description, note)
symbol = 'T'
role = 'input'
unit = 'degC'
dimension = 'Theta (affine)'
```

- **Link status** (`code.*.status`, `docs.status`): `linked`, `pending`, `divergent` or `n/a`.
  `pending` is legal only while `meta.strict.<target>` is false; `divergent` needs a decision on the
  row; `n/a` needs a `reason` (`not-implemented`, `doc-only`, `external-tool`,
  `replaced-by-python-core`, `not-in-rsun`, `analysis-only`, `unsourced`, `dead-code`).
- **Property status**: `planned` (default), `proved` (needs `lean`, the declaration that proves it;
  `lean_also` lists further declarations when one property takes several theorems),
  `unproved`, `restated` (the proved statement is weaker or different; needs `lean` and `reason`)
  and `not-applicable` (needs `reason`). A statement is never weakened silently: a weaker proved
  form is recorded as `restated` with the reason. An optional `note` explains the Lean form (for
  example, which definition it compares, or that a bound is stated for arbitrary `[a, b]`).
- **Merged-row properties.** The planned properties of a cross-family duplicate folded into a row
  stay in its `[[equation.merged_row]]` record, where the families wrote them: `property`,
  `lean_planned.property` or `lean.planned`. `check` validates them with the same status rules
  and prints the status counts of row properties and merged-row properties separately. A
  merged-row property proved by a theorem the canonical row already cites says so in its `note`;
  it is the same theorem, not a second one.
- **Lean names**: every name a ported row cites, and the `lean` and `lean_also` names of every
  `proved` or `restated` property (own or merged-row) on any row (also rows without a kernel),
  must be in `audit/lean-audit.json` with the stated kind and status `ok` (no `sorryAx`, only
  `propext`, `Classical.choice`, `Quot.sound`). Bridges are not
  counted as theorems. `refvec` is the single source of the reference-vector tolerance, input
  names and input domain; `lake exe refvec` reads them from `generated/registry.json`.
- **Legacy oracles** (`lean.legacy_refvec`): one entry per `Legacy.*` kernel that transcribes a
  legacy code or docs site (`source`, a path:line at `[meta] legacy_base`). The entry supplies
  `inputs`, `outputs`, `domain` and `tolerance` for that kernel's vectors, which `lake exe refvec`
  writes to `refvec/<family>_legacy.json` (a family whose name ends in `_legacy`), keeping the
  canonical row id; legacy vectors are not listed in `index.json`. `check` requires each entry's
  kernel to be an audited `def` with status `ok`, and, once `index.json` exists, exactly one
  equation per entry in the legacy files with the same inputs, outputs, domain and tolerance,
  cases that name exactly those inputs and outputs, every input inside the domain and every output
  finite; an emitted legacy equation without an entry is an error. Legacy vectors pin what the
  legacy code computes (owner, 2026-11-15: the legacy code is not trusted and is not a supported
  mode); they are test oracles only.
- **Family-specific keys.** Below the core keys the rows keep each family's own shape, as merged:
  Lean history (`lean.existing*`, `lean_existing`, `lean.planned`, `lean_planned`,
  `planned_property`), docs locations (`docs_locations`, `docs_link`, `doc`; in the
  biomass-support rows `docs` is a list of locations and the status is `docs_link.status`),
  additional sources (`sources_additional`, `source_alt`, `source_also`, `source_notes`) and notes.
  `eqreg check` validates the core keys only.
- `[[merge]]` records list the 30 cross-family duplicates folded into a canonical row.

## `decisions.toml`

```toml
[[decision]]
id = 'SDR-001'                  # SDR-001..SDR-nnn, contiguous; SDR-008a..i are sub-decisions of SDR-008
title = '...'
equations = ['npp_eemt.lieth_temp']   # registry rows it decides (must exist)
evidence = [ { family = '...', text = '...' } ]   # or { side, loc, note }; path:line and source locators
options = [ { key = 'A', formula = '...', citation = '...' }, ... ]   # >= 2 distinct keys
recommended = 'A'
rationale = '...'
output_change = 'numeric'       # none | docs-only | numeric
effect = [ { scenario = '...', old = ..., new = ..., unit = '...' } ]   # computed, not typed
status = 'approved'             # proposed | approved | rejected | pending-measurement
approved_option = 'A'           # set only by the owner; empty unless approved
approved_by = 'human:tyson-swetnam'
approved_on = '2026-11-15'
approval_note = '...'           # the owner's words, quoted
```

Optional keys kept from the family files: `part` (per-family sub-entries with their own options and
`option_map`), `merged_from`, `owner_family`, `old_ids_in_text_now`, `parent` / `sub_decisions`,
`related`, `recommendation_conflict`, `effect_summary`, `effect_notes`, `output_change_note`,
`scope`, `seed`. `[[id_map]]` maps the families' old ids to the register's ids.

Status today: SDR-001..SDR-069 approved by the owner on 2026-11-15 except SDR-025 (pending
measurement); SDR-070 (nodata/mask policy) is a proposed draft awaiting the owner.

## Reference vectors (`refvec/`, schema `eemt-refvec/1`)

One file per family, one `<family>_legacy.json` per family with legacy oracles, and an `index.json`
(canonical kernels only). Every number is carried as its IEEE-754 binary64 bit
pattern (`"bits": "0x..."`); `repr` is informational only. Each equation lists its `inputs` and
`outputs`, its tolerance (copied from the registry row), and cases with a `class`
(`interior`, `boundary`, `guard`, `anchor`, `regression`). Only points inside the row's declared
domain are emitted; the generator fails on a point outside it or on a non-finite output. The
vectors come from the Float instance of the same Lean kernels the proofs are about, run in the Lean
container (glibc 2.39); regenerating them twice gives identical files.
