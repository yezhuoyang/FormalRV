import FormalRV.QParamSpecPPM.ProductionReflection
import FormalRV.QParamPPM.ClosedBranchScoping
import FormalRV.QParamPPM.Synthesis
import FormalRV.QParamSpec.Core.ProgramSource

/-! Cache syntax, not semantic evidence. The same existing parsers, compiler, resolver and
scoper compute these reflected constants. Clients must prove their equations against the
source and saved artifact in the kernel before using them in a compilation certificate. -/

namespace FormalRV.QParamSpecPPM.ClosedCompilationReflection

open Lean Elab Command FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

syntax "closed_compilation_data " ident " from " str " to " str " for " str
  " at_depth " num " scope_fuel " num : command

syntax "closed_compilation_data " ident " from " str " to " str " for " str
  " with_args " "[" num,* "]" " scope_fuel " num : command

private def emit (nm : Name) (src dst unit : String) (fuel : Nat)
    (arguments : List String → List GExpr) : CommandElabM Unit := do
    let text ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg src)
    let .ok source := Exercise.Parser.parseChecked text
      | throwError "closed_compilation_data: source parse failed"
    let text ← liftM (m := IO) (FormalRV.ProgramSource.readText dst)
    let .ok target := Parser.parseFile text
      | throwError "closed_compilation_data: target parse failed"
    let [g] := source.env.filter (·.name == unit)
      | throwError "closed_compilation_data: missing or duplicate source gadget"
    let [pg] := target.gadgets.filter (·.name == unit)
      | throwError "closed_compilation_data: missing or duplicate target gadget"
    let some body := Circ.toQParamPPMAST g.body
      | throwError "closed_compilation_data: source compilation failed"
    let compiler : PPMGadget := ⟨g.name, g.params, body⟩
    let some compilerGs := Synthesis.resolveGadgets Synthesis.truncate [compiler]
      | throwError "closed_compilation_data: compiler library resolution failed"
    let some targetGs := Synthesis.resolveGadgets Synthesis.truncate [pg]
      | throwError "closed_compilation_data: saved library resolution failed"
    let sourceArgs := arguments g.params
    let targetArgs := arguments pg.params
    unless sourceArgs.length == g.params.length && targetArgs.length == pg.params.length do
      throwError "closed_compilation_data: argument count does not match the saved declarations"
    let some sourceResult := ClosedBranchScoping.inlineAt compilerGs fuel (.lit 0) []
        (.call g.name sourceArgs MapExpr.idM)
      | throwError "closed_compilation_data: source scoping failed"
    let some targetResult := ClosedBranchScoping.inlineCallsScoped targetGs fuel
        (.call pg.name targetArgs MapExpr.idM)
      | throwError "closed_compilation_data: target scoping failed"
    liftTermElabM do
      let name := (← getCurrNamespace) ++ nm
      let add (suffix : String) (type value : Expr) := Lean.addAndCompile (.defnDecl {
        name := name.appendAfter suffix, levelParams := [], type, value,
        hints := .regular 0, safety := .safe })
      add "_compiler" (mkConst ``PPMGadget) (toExpr compiler)
      add "_compilerGs" (mkApp (mkConst ``List [.zero]) (mkConst ``PPMGadget))
        (toExpr compilerGs)
      add "_targetGs" (mkApp (mkConst ``List [.zero]) (mkConst ``PPMGadget)) (toExpr targetGs)
      add "_sourceOut" (mkConst ``QParamPPMAST) (toExpr sourceResult.1)
      add "_sourceNext" (mkConst ``GExpr) (toExpr sourceResult.2.1)
      add "_sourceMap" (mkConst ``ScopedCalls.AMap) (toExpr sourceResult.2.2)
      add "_targetOut" (mkConst ``QParamPPMAST) (toExpr targetResult.1)
      add "_targetWidth" (mkConst ``GExpr) (toExpr targetResult.2)

elab_rules : command
  | `(closed_compilation_data $nm:ident from $src:str to $dst:str for $unit:str
      at_depth $depthStx:num scope_fuel $fuelStx:num) =>
    emit nm.getId src.getString dst.getString unit.getString fuelStx.getNat
      (fun ps ↦ ps.map fun p ↦ if p == "d" then .lit depthStx.getNat else .var p)
  | `(closed_compilation_data $nm:ident from $src:str to $dst:str for $unit:str
      with_args [$args:num,*] scope_fuel $fuelStx:num) =>
    emit nm.getId src.getString dst.getString unit.getString fuelStx.getNat
      (fun _ ↦ args.getElems.toList.map (fun n ↦ .lit n.getNat))

end FormalRV.QParamSpecPPM.ClosedCompilationReflection
