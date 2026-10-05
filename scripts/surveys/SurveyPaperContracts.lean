import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.QParamParser
import FormalRV.QParamSpec.Core.SourceLoad
import Lean

/-!
Recursive gadget/spec inventory using the SAME checked source loader and parsers
as the proof bindings. Includes `use` files, loops, branches and reverse calls.
This reports source coverage only; it never labels a theorem proved by grepping
a declaration header. A source contract is not evidence of a composition proof.

Run: lake env lean --run scripts/surveys/SurveyPaperContracts.lean
Add --require-specs for exit 1 when a reachable gadget lacks a source spec.
-/

open Lean FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec

private def sourceRoot (name : String) : String := if isRev name then dropRev name else name

private def survey (path expectedProgram : String) : IO (Json × Bool) := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg path
  let parsed ← match Exercise.Parser.parseChecked src with
    | .error e => throw <| IO.userError s!"{path}: {e}"
    | .ok p => pure p
  unless parsed.programs.any (fun p => p.name == expectedProgram) do
    throw <| IO.userError s!"{path}: missing target program {expectedProgram}"
  let specs ← match Parser.parseSpecFile src with
    | .error e => throw <| IO.userError s!"{path}: {e}"
    | .ok p => pure p.specs
  let mut reports := #[]
  let mut complete := true
  for program in parsed.programs do
    let mut pending := [program.name]
    let mut visited : List String := []
    let mut missing : List String := []
    let mut rows := #[]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      if visited.contains name then continue
      visited := visited ++ [name]
      let body ← if name == program.name then pure program.body else
        match parsed.gadgets.find? (fun g => g.name == name) with
        | some g => pure g.body
        | none => throw <| IO.userError s!"{path}: unresolved reachable gadget {name}"
      let calls := (Exercise.Parser.callsOf body).eraseDups
      pending := pending ++ calls.map sourceRoot
      let row := specs.find? (fun b => b.unit == name)
      if row.isNone then
        missing := missing ++ [name]
        complete := false
      rows := rows.push <| Json.mkObj [
        ("unit", toJson name), ("calls", toJson calls),
        ("hasSpec", toJson row.isSome),
        ("hasAssumes", toJson (row.any (·.assumes.isSome))),
        ("hasEnsures", toJson (row.any (·.ensures.isSome))),
        ("amplitudeBinders", toJson ((row.map fun b =>
          b.binders.filterMap fun (n, bound) => if bound.isNone then some n else none).getD []))]
    reports := reports.push <| Json.mkObj [
      ("program", toJson program.name),
      ("directCallSites", toJson (Exercise.Parser.callsOf program.body)),
      ("reachableGadgets", toJson (visited.length - 1)),
      ("missingSpecs", toJson missing), ("units", .arr rows)]
  return (Json.mkObj [("source", toJson path), ("programs", .arr reports)], complete)

def main (args : List String) : IO UInt32 := do
  let paths := [("FormalRV/Audit/GidneyEkera2021/GE2021.prog", "ge2021Ideal"),
    ("FormalRV/Audit/CainXu2026/CainXu2026.prog", "cainxu2026"),
    ("FormalRV/Audit/Gidney2025/Gidney2025.prog", "gidney2025")]
  let mut reports := #[]
  let mut complete := true
  for (path, program) in paths do
    let (report, ok) ← survey path program
    reports := reports.push report
    complete := complete && ok
  IO.println <| (Json.mkObj [
    ("scope", toJson "source contract coverage, not semantic closure"),
    ("allReachableGadgetsHaveSpecs", toJson complete), ("papers", .arr reports)]).pretty
  return if args.contains "--require-specs" && !complete then 1 else 0
