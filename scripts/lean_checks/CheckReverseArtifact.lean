import FormalRV.QParamPPM.File
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamPPM

def readArtifact (path : String) : IO QppmFile := do
  match Parser.parseFile (← FormalRV.ProgramSource.readText path) with
  | .error e => throw <| IO.userError e
  | .ok f => return f

partial def callNames : QParamPPMAST → List String
  | .call n _ _ => [n]
  | .app a b | .ite _ a b => callNames a ++ callNames b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b |
    .embed _ b | .cond _ b => callNames b
  | .condNot _ b => callNames b
  | _ => []

def main : IO Unit := do
  let before ← readArtifact
    "archive/CompilationApproximation_2026_09_05/ex-grover-before-reverse.txt"
  let after ← readArtifact "FormalRV/Examples/Grover/GroverLegacy.qppm"
  unless decide (before.prog = after.prog ∧ before.qubits = after.qubits ∧
      before.cwidth = after.cwidth) && before.params == after.params do
    throw <| IO.userError "reverse materialization changed the existing program or parameters"
  for g in before.gadgets do
    unless after.gadgets.any (fun d => d.name == g.name && d.params == g.params &&
        decide (d.body = g.body)) do
      throw <| IO.userError s!"changed or removed source gadget {g.name}"
  let names := after.gadgets.map (·.name)
  unless names.contains "!rev!andChain" do
    throw <| IO.userError "missing separately compiled reverse definition"
  let calls := callNames after.prog ++ after.gadgets.flatMap (fun g => callNames g.body)
  unless calls.all names.contains do
    throw <| IO.userError "a call still has no exact-name definition"
  unless (callNames (ToCirc.inlineCalls after.gadgets 64 after.prog)).isEmpty do
    throw <| IO.userError "actual target inliner left an unresolved call"
  IO.println "GroverLegacy: original program/gadgets preserved; all calls resolve, including uncompute"
