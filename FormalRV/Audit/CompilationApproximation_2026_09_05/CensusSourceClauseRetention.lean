import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpec.Core.ProgramSource

/-!
Read-only census of mapped source/target specification presence. Run from the Lake root with
`lake env lean --run FormalRV/Audit/CompilationApproximation_2026_09_05/CensusSourceClauseRetention.lean`.
Add `--include-papers` to include the three separately labelled paper mappings. This uses actual
source program/spec parsers and the strict prepared target-row parser. Parse errors, missing
files/rows and duplicate rows are reported explicitly; no missing result defaults to a success.
The output is tab-separated runtime evidence, not a semantic compilation proof.
-/

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.Core

private def clean (s : String) : String :=
  ((s.replace "\t" " ").replace "\n" " ").replace "\r" ""

private def emit (fields : List String) : IO Unit :=
  IO.println (String.intercalate "\t" (fields.map clean))

private def missing (assumes ensures : Bool) : String :=
  String.intercalate "," <|
    (if assumes then [] else ["assumes"]) ++ (if ensures then [] else ["ensures"])

private def inspect (nm : String) : IO Unit := do
  let lane := if SourceSpecs.isPaper nm then "paper"
    else if nm.endsWith "Legacy" then "exercise" else "primary"
  let sourcePath := SourceSpecs.srcOf nm
  let targetPath := SourceSpecs.dstOf nm
  emit ["PAIR", lane, nm, sourcePath, targetPath]
  if !(← (sourcePath : System.FilePath).pathExists) then
    emit ["FILE", lane, nm, "missing-source", sourcePath]
    return
  if !(← (targetPath : System.FilePath).pathExists) then
    emit ["FILE", lane, nm, "missing-target", targetPath]
    return
  let sourceText ← try SourceLoad.loadProg sourcePath catch e =>
    emit ["FILE", lane, nm, "source-load-error", e.toString]
    return
  let sourceProgram ← match Exercise.Parser.parseFile sourceText with
    | .ok f => pure f
    | .error e =>
        emit ["FILE", lane, nm, "source-program-parse-error", e]
        return
  let sourceFile ← match FormalRV.QParamSpec.QParamSpec.Parser.parseSpecFile sourceText with
    | .ok f => pure f
    | .error e =>
        emit ["FILE", lane, nm, "source-spec-parse-error", e]
        return
  let targetText ← FormalRV.ProgramSource.readText targetPath
  let targetFile ← match Parser.parseFile targetText with
    | .ok f => pure f
    | .error e =>
        emit ["FILE", lane, nm, "target-file-parse-error", e]
        return
  let prepared ← match SpecParse.prepareFile targetFile with
    | .ok f => pure f
    | .error e =>
        emit ["FILE", lane, nm, "target-definitions-parse-error", e]
        return
  emit ["COUNTS", lane, nm, toString sourceFile.specs.length,
    toString targetFile.specs.length, sourceProgram.progName]
  for source in sourceFile.specs do
    if source.assumes.isNone || source.ensures.isNone then
      emit ["ROW", lane, nm, source.unit, "-", "source-incomplete",
        missing source.assumes.isSome source.ensures.isSome]
      continue
    let targetUnit := if source.unit == sourceProgram.progName then "program" else source.unit
    if (sourceFile.specs.filter (fun row ↦ row.unit == source.unit)).length != 1 then
      emit ["ROW", lane, nm, source.unit, targetUnit, "duplicate-source-row", ""]
      continue
    let rows := targetFile.specs.filter (fun row ↦ row.1 == targetUnit)
    if rows.isEmpty then
      emit ["ROW", lane, nm, source.unit, targetUnit, "missing-target-row", ""]
      continue
    if rows.length != 1 then
      emit ["ROW", lane, nm, source.unit, targetUnit, "duplicate-target-row", ""]
      continue
    match SpecParse.checkedBlockWithOutcomePrepared prepared targetUnit with
    | .error e => emit ["ROW", lane, nm, source.unit, targetUnit, "target-row-parse-error", e]
    | .ok (target, _, _, _) =>
        let lacks := missing target.assumes.isSome target.ensures.isSome
        emit ["ROW", lane, nm, source.unit, targetUnit,
          if lacks.isEmpty then "both-retained" else "target-missing-clauses", lacks]
  emit ["DONE", lane, nm]

def main (args : List String) : IO Unit := do
  let start ← IO.monoMsNow
  emit ["METHOD", "SourceSpecs.corpusUnits/srcOf/dstOf; SourceLoad.loadProg; " ++
    "Exercise.Parser.parseFile; QParamSpec.Parser.parseSpecFile; " ++
    "Qppm.Parser.parseFile; SpecParse.prepareFile/checkedBlockWithOutcomePrepared"]
  for nm in SourceSpecs.corpusUnits do
    if (SourceSpecs.dstOf nm).startsWith "FormalRV/Examples/" || args.contains "--include-papers" then
      try inspect nm catch e => emit ["UNHANDLED", nm, e.toString]
  emit ["ELAPSED_MS", toString ((← IO.monoMsNow) - start)]
