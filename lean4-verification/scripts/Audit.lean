-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Lean
import EEMTVerify.Attr
/-!
# Axiom audit of the compiled project

Usage (from `lean4-verification/`, after `lake build`):

    lake env lean --run scripts/Audit.lean ../equations/audit/lean-audit.json EEMTKernel EEMTVerify

Imports the given compiled root modules (`importModules (loadExts := true)`), walks every
theorem, definition, opaque and axiom declared with a source range in a module under those roots,
and runs `Lean.collectAxioms` on each. Kinds: `theorem`, `bridge` (`@[eemt_bridge]`),
`unit-bridge` (`@[eemt_unit_bridge]`), `divergence` (`@[eemt_divergence]`), `helper`
(`@[eemt_helper]`), `def`, `axiom`. Bridges and helpers are counted separately, never as theorems.
Compiler-generated declarations (recursors, `noConfusion`, structure projections, `ext`/`ext_iff`,
`injEq`, equation lemmas, derived-instance helpers) are skipped.

Exits 1, after writing the JSON, if any declaration depends on `sorryAx` or on an axiom outside
{`propext`, `Classical.choice`, `Quot.sound`} (so also `Lean.ofReduceBool`, `Lean.trustCompiler`
and project axioms), if the project declares an axiom, if a theorem's statement is `True`, if a
theorem's conclusion is literally one of its hypotheses, or if a counted declaration (`theorem`,
`unit-bridge`, `divergence`) mentions no project definition in its statement (design section 8).
A project definition is a `def`/`opaque` declared in a module under the given roots, outside the
infrastructure modules in `infraModules` (the `Elem` class, its two instances, the audit tags and
the reference-vector tables). A pure mathematics lemma must carry `@[eemt_helper]`. Output is
sorted and has no timestamps.
-/
open Lean Meta

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Modules whose definitions are infrastructure, not science: mentioning only these (for example
the `Elem ℝ` instance that every kernel applied at `ℝ` carries) does not make a statement about
the project. -/
def infraModules : List Name :=
  [`EEMTKernel.Elem, `EEMTKernel.FloatInst, `EEMTKernel.RefVec, `EEMTVerify.RealInst,
   `EEMTVerify.Attr]

/-- Kinds counted as properties; each must mention a project definition. -/
def countedKinds : List String := ["theorem", "unit-bridge", "divergence"]

/-- `true` when `ty` uses a project definition (see `infraModules`). -/
def mentionsProjectDef (env : Environment) (rootNames : List Name) (ty : Expr) : Bool :=
  ty.getUsedConstants.any fun c =>
    match env.getModuleIdxFor? c, env.find? c with
    | some idx, some ci =>
      let m := env.header.moduleNames[idx.toNat]!
      rootNames.contains m.getRoot && !infraModules.contains m &&
        (ci matches .defnInfo _ || ci matches .opaqueInfo _)
    | _, _ => false

structure Row where
  name : Name
  mod : Name
  kind : String
  axioms : Array Name
  vacuous : Option String

def thmKind (env : Environment) (n : Name) : String :=
  if eemtBridgeAttr.hasTag env n then "bridge"
  else if eemtUnitBridgeAttr.hasTag env n then "unit-bridge"
  else if eemtDivergenceAttr.hasTag env n then "divergence"
  else if eemtHelperAttr.hasTag env n then "helper"
  else "theorem"

def generatedNames : List String :=
  ["casesOn", "recOn", "rec", "brecOn", "binductionOn", "below", "noConfusion", "noConfusionType",
   "ext", "ext_iff", "injEq", "inj", "sizeOf_spec", "eq_def", "ctorIdx"]

/-- Declarations the compiler or a `deriving`/`@[ext]` handler generated. -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n ||
  match n with
  | .str p s =>
    generatedNames.contains s || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
    match p with
    | .str _ ps => ps.startsWith "inst" && (s == "decEq" || s == "repr")
    | _ => false
  | _ => false

/-- `some reason` when a theorem statement is vacuous. -/
def vacuity (ty : Expr) : MetaM (Option String) := do
  if ty.consumeMData.isConstOf ``True then return some "statement is True"
  forallTelescope ty fun hs concl => do
    if concl.consumeMData.isConstOf ``True then return some "conclusion is True"
    for h in hs do
      let hty ← inferType h
      if hty.consumeMData == concl.consumeMData then return some "conclusion is a hypothesis"
    return none

def statusOf (r : Row) : String :=
  if r.axioms.contains ``sorryAx then "sorry"
  else if r.kind == "axiom" || r.axioms.any (fun a => !allowedAxioms.contains a) then
    "nonstandard-axiom"
  else if r.vacuous.isSome then "vacuous"
  else "ok"

unsafe def main (args : List String) : IO UInt32 := do
  let (out, roots) ← match args with
    | out :: r :: rs => pure (out, (r :: rs).map String.toName)
    | _ => IO.eprintln "usage: Audit <out.json> <RootModule>..."; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.toArray.map fun m => { module := m }) {} (trustLevel := 1024)
    (loadExts := true)
  let rootNames := roots.map Name.getRoot
  let act : MetaM (Array Row) := do
    let env ← getEnv
    let modNames := env.header.moduleNames
    let cands := env.constants.fold (init := (#[] : Array (Name × Name × ConstantInfo)))
      fun acc n ci =>
        if n.isInternalDetail || isGenerated env n then acc else
        match env.getModuleIdxFor? n with
        | none => acc
        | some idx =>
          let m := modNames[idx.toNat]!
          if !rootNames.contains m.getRoot then acc else
          match ci with
          | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ => acc.push (n, m, ci)
          | _ => acc
    let mut rows := #[]
    for (n, m, ci) in cands do
      if (← findDeclarationRanges? n).isNone then continue
      let kind := match ci with
        | .thmInfo _ => thmKind env n
        | .axiomInfo _ => "axiom"
        | _ => "def"
      let axs := (← collectAxioms n).qsort Name.lt
      let vac ← if ci matches .thmInfo _ then vacuity ci.type else pure none
      let vac := match vac with
        | some v => some v
        | none =>
          if countedKinds.contains kind && !mentionsProjectDef env rootNames ci.type then
            some "mentions no project definition"
          else none
      rows := rows.push { name := n, mod := m, kind, axioms := axs, vacuous := vac }
    return rows
  let (rows, _) ← (act.run' {} {}).toIO { fileName := "<audit>", fileMap := default } { env }
  let rows := rows.qsort fun a b => a.name.toString < b.name.toString
  let count (k : String) := (rows.filter (·.kind == k)).size
  let bad := rows.filter fun r => statusOf r != "ok"
  let rowJson (r : Row) : Json := Json.mkObj <| [
      ("name", toJson r.name.toString), ("module", toJson r.mod.toString),
      ("kind", toJson r.kind), ("axioms", toJson (r.axioms.map toString)),
      ("status", toJson (statusOf r))] ++
    (match r.vacuous with | some v => [("vacuity", toJson v)] | none => [])
  let json := Json.mkObj [
    ("schema", toJson "eemt-lean-audit/1"),
    ("lean", toJson Lean.versionString),
    ("roots", toJson (roots.map toString)),
    ("allowed_axioms", toJson (allowedAxioms.map toString)),
    ("counts", Json.mkObj [
      ("theorem", toJson (count "theorem")), ("bridge", toJson (count "bridge")),
      ("unit-bridge", toJson (count "unit-bridge")), ("divergence", toJson (count "divergence")),
      ("helper", toJson (count "helper")),
      ("def", toJson (count "def")), ("axiom", toJson (count "axiom")),
      ("proved_excluding_bridges",
        toJson ((rows.filter fun r => (r.kind == "theorem" || r.kind == "unit-bridge" ||
          r.kind == "divergence") && statusOf r == "ok").size))]),
    ("sorry_count", toJson (rows.filter (·.axioms.contains ``sorryAx)).size),
    ("violations", toJson (bad.map fun r => r.name.toString)),
    ("declarations", Json.arr (rows.map rowJson))]
  IO.FS.writeFile out (json.pretty ++ "\n")
  IO.println s!"audit: {rows.size} declarations: {count "theorem"} theorem, {count "bridge"} bridge, {count "unit-bridge"} unit-bridge, {count "divergence"} divergence, {count "helper"} helper, {count "def"} def"
  for r in bad do
    IO.eprintln s!"VIOLATION {r.kind} {r.name}: {statusOf r} {r.axioms} {r.vacuous}"
  if bad.isEmpty then
    IO.println "audit: OK - no sorryAx, no non-standard axioms, no vacuous theorems"
    return 0
  else
    IO.eprintln s!"audit: FAILED - {bad.size} declaration(s) violate the policy"
    return 1
