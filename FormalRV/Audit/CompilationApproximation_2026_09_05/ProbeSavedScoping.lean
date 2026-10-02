import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpec.Core.ProgramSource

/-! Read-only diagnostics of the actual saved target path. Runtime results are not Lean
semantic certificates: this distinguishes parser, synthesis resolution, and scoper refusal. -/

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc

/-- Locate the first refused operation using the actual allocator for all successful
prefixes. The returned text is diagnostic evidence, not a replacement allocator. -/
def failureAt (gs : PPMGadgetEnv) : Nat → GExpr → AMap → QParamPPMAST → String
  | 0, _, _, _ => "fuel exhausted"
  | fuel+1, base, am, p =>
    if (inlineAt gs (fuel+1) base am p).isSome then "accepted" else
    match p with
    | .app a b =>
      match inlineAt gs fuel base am a with
      | none => failureAt gs fuel base am a
      | some (_, next, am') => failureAt gs fuel next am' b
    | .cond _ b => "measured conditional / " ++ failureAt gs fuel base am b
    | .ite _ a b =>
      match inlineAt gs fuel base am a with
      | none => "parameter then / " ++ failureAt gs fuel base am a
      | some (_, next, _) => "parameter else / " ++ failureAt gs fuel next am b
    | .embed off b => "embed / " ++
        failureAt gs fuel base am (b.substEWithAvoid (off.freeVars []) [])
    | .forRange v lo hi b | .forRangeH v lo hi b =>
      match inlineAt gs fuel (.lit 0) [] b with
      | none => s!"loop {v} footprint / " ++ failureAt gs fuel (.lit 0) [] b
      | some (_, width, _) =>
        match loopFootprint v hi width with
        | none => s!"loop {v}: unbounded footprint"
        | some pitch =>
          if !loopLayoutOK v lo base pitch then s!"loop {v}: layout refused" else
          "loop body / " ++ failureAt gs fuel
            (addIndex base (mulIndex (loopOrdinal v lo) pitch)) [] b
    | .forRangeDown v hi b =>
      match inlineAt gs fuel (.lit 0) [] b with
      | none => s!"descending loop {v} footprint / " ++ failureAt gs fuel (.lit 0) [] b
      | some (_, width, _) =>
        match loopFootprint v hi width with
        | none => s!"descending loop {v}: unbounded footprint"
        | some pitch =>
          if !loopLayoutOK v (.lit 0) base pitch then s!"descending loop {v}: layout refused"
          else "descending body / " ++
            failureAt gs fuel (addIndex base (mulIndex (.var v) pitch)) [] b
    | .call name args place =>
      match gs.find? (fun g => g.name == name) with
      | none => s!"missing callee {name}"
      | some g =>
        if g.params.length != args.length then s!"callee {name}: arity mismatch" else
        let b := g.body.substEWithAvoid (base.freeVars [] ++ place.freeVars []) (g.params.zip args)
        if (inlineAt gs fuel base [] b).isNone then
          s!"call {name} / " ++ failureAt gs fuel base [] b
        else s!"callee {name}: unsupported data placement {repr place}"
    | .measP ps _ | .frameP ps => s!"unbound ancilla in Pauli axis {repr ps}"
    | .prepMagic sp _ => s!"unsupported preparation {repr sp}"
    | _ => s!"unsupported syntax {repr p}"

def main (args : List String) : IO Unit := do
  let paths := if args.isEmpty then
    ["FormalRV/Examples/Lookup/Lookup.qppm", "FormalRV/Examples/Shor/Shor.qppm",
     "FormalRV/Audit/GidneyEkera2021/GE2021.qppm",
     "FormalRV/Audit/Gidney2025/Gidney2025.qppm",
     "FormalRV/Audit/CainXu2026/CainXu2026.qppm"] else args
  for path in paths do
    IO.println s!"START\t{path}"
    let text ← FormalRV.ProgramSource.readText path
    let .ok file := Parser.parseFile text
      | IO.println s!"PARSE-REFUSED\t{path}"
        continue
    let some gs := Synthesis.resolveGadgets Synthesis.truncate file.gadgets
      | IO.println s!"LIBRARY-RESOLUTION-REFUSED\t{path}"
        continue
    let some body := Synthesis.resolve Synthesis.truncate file.prog
      | IO.println s!"PROGRAM-RESOLUTION-REFUSED\t{path}"
        continue
    for fuel in [64, 128, 512] do
      let result := ScopedCalls.inlineCallsScoped gs fuel body
      IO.println s!"SCOPING\t{path}\t{fuel}\t{if result.isSome then "accepted" else "refused"}"
    IO.println s!"FIRST-FAILURE\t{path}\t{failureAt gs 512 (.lit 0) [] body}"
    IO.println s!"DONE\t{path}"
