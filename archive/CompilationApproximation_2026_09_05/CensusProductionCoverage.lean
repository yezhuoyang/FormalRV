import FormalRV.QParamSpecPPM.ProductionFrontend
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

/-! Read-only coverage evidence over the shared corpus map. Every source gadget and program
gets a row. Successful syntax compilation or an empty obstacle list is not a semantic proof:
generated arithmetic, allocation, source-spec and saved-artifact obligations still remain.
Raw syntax mismatches may require a verified prepass or normalization, so they are not by
themselves reported as compiler bugs. -/

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

private def clean (s : String) : String :=
  (s.replace "\t" " ").replace "\n" " " |>.replace "\r" ""

private def emit (fields : List String) : IO Unit :=
  IO.println (String.intercalate "\t" (fields.map clean))

private def beginsRun : Circ → Bool
  | .seq a _ => beginsRun a
  | c => ProductionFrontend.coherent c

private def endsRun : Circ → Bool
  | .seq _ b => endsRun b
  | c => ProductionFrontend.coherent c

private def obstacles : Circ → List String
  | .Rz .. | .measure .. | .skip => []
  | c => if ProductionFrontend.coherent c then
      if ScopedCheckedRunIntervals.backendCheck c then [] else ["synthesis-in-run"]
    else match c with
    | .seq a b =>
        (if endsRun a && beginsRun b then ["pending-run-boundary"] else []) ++
          obstacles a ++ obstacles b
    | .forRange _ _ _ b | .forRangeH _ _ _ b => obstacles b
    | .ite _ a b => obstacles a ++ obstacles b
    | .call name _ place =>
        (if isRev name then ["reverse-call"] else []) ++
          (if place == MapExpr.idM then [] else ["placed-call"])
    | .forRangeDown _ _ b => "descending-dispatch" :: obstacles b
    | .cif _ b => "retained-classical-invariant" :: obstacles b
    | .embed _ b => "embedding-dispatch" :: obstacles b
    | .ctrl _ b => "source-control-prepass" :: obstacles b
    | _ => ["unsupported-source-form"]

private def inspectUnit (nm name : String) (src : Circ)
    (saved : Option QParamPPMAST) : IO Unit := do
  let raw := Circ.toQParamPPMAST src
  let comparison := match raw, saved with
    | some p, some q => if DJTransport.railNorm p == DJTransport.railNorm q then
        "normalized-syntax-equal" else "normalized-syntax-different"
    | none, _ => "source-compiler-refused"
    | _, none => "missing-saved-unit"
  emit ["UNIT", nm, name, comparison, String.intercalate "," (obstacles src).eraseDups,
    "semantic-proof-not-inferred"]

private def inspect (nm : String) : IO Unit := do
  let src := SourceSpecs.srcOf nm
  let dst := SourceSpecs.dstOf nm
  emit ["PAIR", nm, src, dst]
  let text ← FormalRV.QParamSpec.Core.SourceLoad.loadProg src
  let .ok source := Exercise.Parser.parseChecked text
    | emit ["ERROR", nm, "checked-source-parser-refused"]
      return
  let text ← FormalRV.ProgramSource.readText dst
  let .ok target := FormalRV.QParamPPM.Parser.parseFile text
    | emit ["ERROR", nm, "target-parser-refused"]
      return
  inspectUnit nm "program" source.prog (some target.prog)
  for g in source.env do
    inspectUnit nm g.name g.body ((target.gadgets.find? (·.name == g.name)).map (·.body))
  for pg in target.gadgets do
    if !(source.env.any (·.name == pg.name)) then
      emit ["TARGET_ONLY", nm, pg.name, "needs-prepass-provenance-or-separate-source"]
  emit ["DONE", nm]

def main (args : List String) : IO Unit := do
  emit ["METHOD", "shared SourceSpecs map; checked source parser; actual pending compiler; " ++
    "saved target parser; existing railNorm; direct frontend obstacles; no semantic inference"]
  for nm in SourceSpecs.corpusUnits do
    if args.isEmpty || args.contains nm then
      try inspect nm catch e => emit ["ERROR", nm, e.toString]
