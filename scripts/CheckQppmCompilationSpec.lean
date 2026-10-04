import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

/-! Strict same-file compilation-spec checks, including negative controls. This script checks
declarations and parsing only; the quantum proof is `RzLadderCheckedCompilation.verified`. -/

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SourceSpecs

def main : IO Unit := do
  let mut count := 0
  let mut unstated := 0
  for nm in corpusUnits do
    let path := dstOf nm
    let txt ← FormalRV.ProgramSource.readText path
    let f ← match Parser.parseFile txt with
      | .error e => throw <| IO.userError s!"{path}: {e}"
      | .ok f => pure f
    for (unit, lines) in f.specs do
      match SpecParse.checkedBlockOf f unit with
      | .error e =>
        if lines.any (fun l => l.trimAscii.toString.startsWith "requires ") then
          throw <| IO.userError s!"{path}, {unit}: {e}"
        unstated := unstated + 1
        continue
      | .ok _ => count := count + 1
      if count > 1 then continue
      let stripped := CompilationChecks.semanticPart lines
      for bad in [stripped, stripped ++ ["  verify source-spec"],
          lines ++ ["  verify trust-me"], lines ++ ["  verify source-spec"]] do
        let badFile := { f with specs := [(unit, bad)] }
        if (SpecParse.checkedBlockOf badFile unit).isOk then
          throw <| IO.userError s!"{path}, {unit}: accepted missing, partial, unknown or duplicate proof"
      if (SpecParse.checkedBlockOf { f with specs := [(unit, lines), (unit, lines)] } unit).isOk then
        throw <| IO.userError s!"{path}, {unit}: accepted an ambiguous duplicated spec block"
  IO.println s!"{count} strict same-file spec parses; all five refusal controls rejected"
  IO.println s!"{unstated} resource-only rows remain refused because no source `requires` was stated"
