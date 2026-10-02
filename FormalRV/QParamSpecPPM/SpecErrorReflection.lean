import FormalRV.QParamSpecPPM.SpecErrorSurface
import FormalRV.QParamSpec.Core.ProgramSource

/-!
Reflected companion to error-row emission. The command uses the existing file parser and emitter
at elaboration time, then reflects data only. As with `qppm_compilation_def`, the parser and
`ToExpr` are the frontend trust boundary. No equation about executing a partial parser is asserted.
The separate `Reviewed` certificate checks the reflected recurrence in Lean's kernel. Complete
written check names remain obligations; they are not proofs of their semantic meanings.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecErrorReflection

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

/-- Kernel-checkable facts about independently reflected source and emitted row data. -/
structure Reviewed (source target : SpecBlock) (compiler continuity : SExpr)
    (sourceProbability probabilityCompiler targetProbability : Option SExpr)
    (checks : List CompilationChecks.Check) : Prop where
  transformation : target =
    SpecErrorEmission.block (SpecErrorEmission.compilerOption compiler) continuity source
  probability_transformation : targetProbability =
    SpecErrorEmission.combine probabilityCompiler (.lit 1) sourceProbability
  checks_complete : CompilationChecks.complete checks = true

theorem Reviewed.sameClauses {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (h : Reviewed source target compiler continuity sourceProbability probabilityCompiler
      targetProbability checks) : ApproximateSpec.SameClauses source target := by
  rw [h.transformation]
  exact SpecErrorEmission.sameClauses _ _ _

theorem Reviewed.eight_obligations {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (h : Reviewed source target compiler continuity sourceProbability probabilityCompiler
      targetProbability checks) (k : CompilationChecks.Check) : k ∈ checks :=
  CompilationChecks.complete_covers h.checks_complete k

theorem Reviewed.totalErrorMatches {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (h : Reviewed source target compiler continuity sourceProbability probabilityCompiler
      targetProbability checks) (s t : Assertion)
    (hs : source.ensures = some s) (ht : target.ensures = some t) :
    SpecErrorEmission.TotalErrorMatches s compiler continuity t := by
  have hp := congrArg SpecBlock.ensures h.transformation
  simp only [SpecErrorEmission.block, hs, ht, Option.map_some] at hp
  rw [Option.some.inj hp]
  rfl

/-- Reflect a selected actual row and its reannotation. The command declares `name` (target),
`name_source`, paired `name_defs`, the two raw line lists, all error expressions and check names.
The caller must separately prove `Reviewed`; the command never inserts a parser equation or
an unchecked proof. The explicit readout continuity is a separate probability-column obligation.
-/
syntax (name := qppmErrorReannotationDef)
  "qppm_error_reannotation_def " ident " from " str " for " str
    " error_bounds[" str ", " str ", " str "]" : command

open Lean Lean.Elab Lean.Elab.Command in
@[command_elab qppmErrorReannotationDef]
def elabQppmErrorReannotationDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_error_reannotation_def $nm:ident from $path:str for $unit:str
      error_bounds[$ctext:str, $ltext:str, $rtext:str]) => do
    let text ← liftM (m := IO) (FormalRV.ProgramSource.readText path.getString)
    let file ← match FormalRV.QParamPPM.Parser.parseFile text with
      | .ok file => pure file
      | .error e => throwError "{path.getString}: {e}"
    let (defs, pdefs) ← match SpecParse.envOf file with
      | .ok pair => pure pair
      | .error e => throwError "{path.getString}: {e}"
    if (file.specs.filter (fun row ↦ row.1 == unit.getString)).length != 1 then
      throwError "expected exactly one spec {unit.getString}"
    let some (_, original) := file.specs.find? (fun row ↦ row.1 == unit.getString)
      | throwError "missing spec {unit.getString}"
    let emitted ← match SpecErrorSurface.annotate { amps := file.amps, pdefs } unit.getString
        ctext.getString ltext.getString original (some rtext.getString) with
      | .ok emitted => pure emitted
      | .error e => throwError "{path.getString}: {e}"
    liftTermElabM do
      let name := (← getCurrNamespace) ++ nm.getId
      let add (suffix : String) (type value : Expr) :=
        Lean.addAndCompile (.defnDecl {
          name := name.appendAfter suffix, levelParams := [], type, value,
          hints := .abbrev, safety := .safe })
      add "" (mkConst ``SpecBlock) (toExpr emitted.target.block)
      add "_source" (mkConst ``SpecBlock) (toExpr emitted.source.block)
      add "_defs" (mkConst ``DefEnv) (toExpr defs)
      add "_original" (mkApp (mkConst ``List [0]) (mkConst ``String)) (toExpr original)
      add "_lines" (mkApp (mkConst ``List [0]) (mkConst ``String)) (toExpr emitted.lines)
      add "_compiler" (mkConst ``SExpr) (toExpr emitted.compilerExpression)
      add "_continuity" (mkConst ``SExpr) (toExpr emitted.continuity)
      add "_sourceProbability" (mkApp (mkConst ``Option [0]) (mkConst ``SExpr))
        (toExpr emitted.source.probability)
      add "_probabilityCompiler" (mkApp (mkConst ``Option [0]) (mkConst ``SExpr))
        (toExpr emitted.probabilityCompiler)
      add "_outcomeError" (mkApp (mkConst ``Option [0]) (mkConst ``SExpr))
        (toExpr emitted.target.probability)
      add "_checks" (mkApp (mkConst ``List [0]) (mkConst ``CompilationChecks.Check))
        (toExpr emitted.checks)
  | _ => throwUnsupportedSyntax

#verify_clean Reviewed.sameClauses
#verify_clean Reviewed.eight_obligations
#verify_clean Reviewed.totalErrorMatches

end FormalRV.QParamSpecPPM.SpecErrorReflection
