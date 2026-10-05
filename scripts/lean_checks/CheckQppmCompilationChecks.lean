import FormalRV.QParamSpecPPM.Surface.CompilationChecks
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.ProgramSource

/-! Check that no artifact's spec block contains a `verify` line (not specification syntax).
By default this is a read-only corpus check. The optional `--write` migration removes such lines,
preserving every other line byte-for-byte, and checks the reader's program/gadget/parameter/spec
views before writing.
-/

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SourceSpecs

def addChecks (txt : String) : Except String String := do
  let mut inside := false
  let mut inserted := false
  let mut out : List String := []
  for line in txt.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "spec " && t.endsWith ":" then
      if inside && !inserted then throw "spec without a resource line; manual placement required"
      inside := true
      inserted := false
    else if inside && !t.isEmpty && !line.startsWith " " then
      if !inserted then throw "spec without a resource line; manual placement required"
      inside := false
    if inside && t.startsWith "resource " then
      if inserted then throw "duplicate resource line in spec"
      out := out ++ CompilationChecks.render
      inserted := true
    if !(inside && CompilationChecks.isCheckLine line) then out := out ++ [line]
  if inside && !inserted then throw "spec without a resource line; manual placement required"
  return String.intercalate "\n" out

def parseOrThrow (path txt : String) : IO QppmFile :=
  match Parser.parseFile txt with
  | .error e => throw <| IO.userError s!"{path}: {e}"
  | .ok f => pure f

def main (args : List String) : IO Unit := do
  let write := args == ["--write"]
  if !args.isEmpty && !write then throw <| IO.userError "usage: [--write]"
  let mut count := 0
  for nm in corpusUnits do
    let path := dstOf nm
    let before ← FormalRV.ProgramSource.readText path
    let f ← parseOrThrow path before
    let after ← if write then
      match addChecks before with
      | .error e => throw <| IO.userError s!"{path}: {e}"
      | .ok txt => pure txt
      else pure before
    let g ← parseOrThrow path after
    unless f.params == g.params && f.amps == g.amps && f.defines == g.defines &&
        decide (f.qubits = g.qubits ∧ f.cwidth = g.cwidth ∧ f.prog = g.prog ∧
          f.gadgets.map (fun d => (d.name, d.params, d.body)) =
            g.gadgets.map (fun d => (d.name, d.params, d.body))) &&
        f.resource? == g.resource? && f.requires? == g.requires? do
      throw <| IO.userError s!"{path}: migration changed the program or its resource declarations"
    unless (f.specs.map (fun (n, ls) => (n, CompilationChecks.semanticPart ls))) ==
        (g.specs.map (fun (n, ls) => (n, CompilationChecks.semanticPart ls))) do
      throw <| IO.userError s!"{path}: migration changed a specification assertion or error budget"
    for (unit, lines) in g.specs do
      match CompilationChecks.readComplete lines with
      | .error e => throw <| IO.userError s!"{path}, {unit}: {e}"
      | .ok _ => count := count + 1
    if write && before != after then
      unless (← FormalRV.ProgramSource.readText path) == before do
        throw <| IO.userError s!"{path}: changed during migration; retry against the new contents"
      FormalRV.ProgramSource.writeText path after
  IO.println s!"{corpusUnits.length} artifacts, {count} spec blocks free of `verify` lines; \
programs, parameters, source assertions, error budgets and resources preserved"
