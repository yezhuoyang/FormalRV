import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamSpec.Core.ProgramSource

/-! Select actual source and saved gadget syntax without reflecting unrelated libraries.
This reuses the existing parsers and reflection instances. The declarations are input data;
kernel-checked compilation and semantic proofs must still be constructed separately. -/

namespace FormalRV.QParamSpecPPM.ProductionReflection

open Lean Elab Command FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

syntax "production_unit " ident " from " str " to " str " for " str : command

elab_rules : command
  | `(production_unit $nm:ident from $src:str to $dst:str for $unit:str) => do
    let text ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg src.getString)
    let .ok source := Exercise.Parser.parseChecked text
      | throwError "production_unit: source failed the existing checked parser: {src.getString}"
    let text ← liftM (m := IO) (FormalRV.ProgramSource.readText dst.getString)
    let .ok target := FormalRV.QParamPPM.Parser.parseFile text
      | throwError "production_unit: saved artifact failed its parser: {dst.getString}"
    let [g] := source.env.filter (·.name == unit.getString)
      | throwError "production_unit: source gadget is missing or duplicated: {unit.getString}"
    let [pg] := target.gadgets.filter (·.name == unit.getString)
      | throwError "production_unit: target gadget is missing or duplicated: {unit.getString}"
    liftTermElabM do
      let name := (← getCurrNamespace) ++ nm.getId
      Lean.addAndCompile (.defnDecl {
        name := name.appendAfter "_source", levelParams := [], type := mkConst ``GadgetDef
        value := toExpr g, hints := .abbrev, safety := .safe })
      Lean.addAndCompile (.defnDecl {
        name := name.appendAfter "_target", levelParams := [], type := mkConst ``PPMGadget
        value := toExpr pg, hints := .abbrev, safety := .safe })

end FormalRV.QParamSpecPPM.ProductionReflection
