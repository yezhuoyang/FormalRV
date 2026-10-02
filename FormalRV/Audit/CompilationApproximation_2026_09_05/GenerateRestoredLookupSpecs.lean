import FormalRV.QParamSpecPPM.BoundContract
import FormalRV.QParamSpecPPM.SpecErrorSurface
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

/-! Re-emit authored lookup clauses using the shared checked emitter. This prints a repair
plan; applying it must preserve executable text and resource rows. Only authored exact-source
rows with a zero compiler budget are selected. Missing specs and approximate sources are errors.
-/

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser

def main (args : List String) : IO Unit := do
  let [root, output] := args | throw (IO.userError "expected repository root and JSON output path")
  let entries := [
    ("FormalRV/Examples/Lookup/Lookup.prog", "FormalRV/Examples/Lookup/Lookup.qppm",
      [("unaryQROMSegCoh", "unaryQROMSegCoh"), ("unaryQROMCoh", "unaryQROMCoh"),
        ("lookup", "program")])]
  let mut rows : Array Lean.Json := #[]
  for (sourcePath, targetPath, units) in entries do
    let source ← FormalRV.QParamSpec.Core.SourceLoad.loadProg (root ++ "/" ++ sourcePath)
    let target ← FormalRV.ProgramSource.readText (root ++ "/" ++ targetPath)
    let .ok file := FormalRV.QParamPPM.Parser.parseFile target
      | throw (IO.userError s!"target refused: {targetPath}")
    let .ok (targetDefs, targetPDefs) := SpecParse.envOf file
      | throw (IO.userError "target definitions refused")
    let (amps, defines) := SourceSpecs.headerTablesOf source
    let .ok (sourceDefs, sourcePDefs) := SpecParse.envOf { file with amps, defines }
      | throw (IO.userError "source definitions refused")
    if Lean.toExpr sourceDefs != Lean.toExpr targetDefs ||
        Lean.toExpr sourcePDefs != Lean.toExpr targetPDefs || amps != file.amps then
      throw (IO.userError "source and target specification environments differ")
    let pc : PCtx := { amps, pdefs := sourcePDefs }
    for (sourceUnit, targetUnit) in units do
      let [( _, sourceLines)] := (SourceSpecs.specBlocksOf source).filter
          (fun row ↦ row.1 == sourceUnit)
        | throw (IO.userError s!"expected one authored source row: {sourceUnit}")
      let .ok original := SpecErrorSurface.read pc targetUnit sourceLines
        | throw (IO.userError s!"source semantic row refused: {sourceUnit}")
      if original.quantumText.isSome || original.block.assumes.isNone ||
          original.block.ensures.isNone then
        throw (IO.userError "this repair requires an authored exact quantum triple")
      let .ok fields := BoundContract.resourceFieldsOf file targetUnit
        | throw (IO.userError "saved resource row refused")
      let [( _, compilerText)] := fields.filter (fun field ↦ field.1 == "synthEps")
        | throw (IO.userError "expected one compiler-error field")
      let .ok compiler := parseExpr pc compilerText
        | throw (IO.userError "saved compiler-error expression refused")
      if (SpecErrorEmission.compilerOption compiler).isSome then
        throw (IO.userError "this exact compiler repair requires zero synthEps")
      let .ok emitted := SpecErrorSurface.annotate pc targetUnit compilerText "1" sourceLines
        | throw (IO.userError s!"checked emission refused: {sourceUnit}")
      let [( _, oldLines)] := file.specs.filter (fun row ↦ row.1 == targetUnit)
        | throw (IO.userError "expected one target row")
      let resource := (logicalLines (specKeywords ++ ["∀", "∃", "verify"])
        oldLines).filter (fun line ↦ line.trimAscii.toString.startsWith "resource")
      if resource.length != 1 then throw (IO.userError "expected one complete resource row")
      rows := rows.push (Lean.Json.mkObj [
        ("source", sourcePath), ("source_unit", sourceUnit), ("target", targetPath),
        ("unit", targetUnit), ("lines", Lean.toJson
          (emitted.lines ++ resource.map (fun line ↦ "  " ++ line.trimAscii.toString)))])
  IO.FS.writeFile output ((Lean.Json.arr rows).pretty ++ "\n")
  IO.println s!"Generated {rows.size} checked source-clause repairs."
