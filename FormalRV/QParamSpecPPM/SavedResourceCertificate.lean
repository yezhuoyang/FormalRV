import FormalRV.QParamSpecPPM.GeneratedResourceColumn
import FormalRV.QParamSpecPPM.SSAReservation
import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.SpecErrorReflection

/-! Resource proofs attach to the same saved synthesis/scoping stage used by both semantic
producers. Neither the instruction tree nor its ancilla reservation can be exchanged for a
handwritten resource model. The reviewed error expression retains source approximation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionSavedFrontend

open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

theorem Stage.resource_column_local {ctx : Context} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (s : Stage ctx rawGs saved) (dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column)
    (emitted : GeneratedResourceColumn.emit s.out s.width dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (context : Ctx)
    (hc : GeneratedResourceColumn.Inputs env ctx.ae context s.out s.width dataEnd)
    (ssa : ∀ r, SSAReservation.conditions r env ctx.ae 0 s.out) :
    column.bound = .upper ∧ column.synthEps = compiler ∧
      AuthoredResourceColumn.CorrectAt column de fuel context s.out s.width dataEnd env ctx.ae ∧
      (∀ choose, (ResourceUsage.costAt false choose env ctx.ae s.out).LE
        (column.cost de fuel context)) ∧
      (∀ r, (SSAReservation.writes r env ctx.ae s.out).Nodup ∧
        ∀ x ∈ SSAReservation.writes r env ctx.ae s.out,
          x < (SSAReservation.width r s.out).eval env ctx.ae) := by
  obtain ⟨upper, budget, supported, counts⟩ :=
    GeneratedResourceColumn.correctAt_local _ _ _ _ _ emitted de fuel env ctx.ae context hc
  refine ⟨upper, budget, counts, ?_, ?_⟩
  · intro choose
    rw [← counts.reserved_eq]
    exact ResourceUsage.execution_le_reserved _ _ _ _
  · exact SSAReservation.Verified.ssa ⟨supported, ssa⟩

theorem Stage.resource_column {ctx : Context} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (s : Stage ctx rawGs saved) (dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column)
    (emitted : GeneratedResourceColumn.emit s.out s.width dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (context : Ctx)
    (hc : ResourceExpressions.IndexContext env ctx.ae context)
    (ssa : ∀ r, SSAReservation.conditions r env ctx.ae 0 s.out) :
    column.bound = .upper ∧ column.synthEps = compiler ∧
      AuthoredResourceColumn.CorrectAt column de fuel context s.out s.width dataEnd env ctx.ae ∧
      (∀ choose, (ResourceUsage.costAt false choose env ctx.ae s.out).LE
        (column.cost de fuel context)) ∧
      (∀ r, (SSAReservation.writes r env ctx.ae s.out).Nodup ∧
        ∀ x ∈ SSAReservation.writes r env ctx.ae s.out,
          x < (SSAReservation.width r s.out).eval env ctx.ae) :=
  s.resource_column_local dataEnd compiler column emitted de fuel env context
    (GeneratedResourceColumn.Inputs.ofContext hc _ _ _) ssa

/-- The reviewed total error equation also applies to contexts with arbitrary real error
arrays; it needs no global or local index-context premise. -/
theorem Stage.reviewed_resource_error_local {ctx : Context} {rawGs : PPMGadgetEnv}
    {saved : QParamPPMAST} (s : Stage ctx rawGs saved) (dataEnd : GExpr)
    {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    (column : AuthoredResourceColumn.Column)
    (emitted : GeneratedResourceColumn.emit s.out s.width dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (context : Ctx)
    (sourcePost targetPost : Assertion)
    (hs : source.ensures = some sourcePost) (ht : target.ensures = some targetPost)
    (hreal : (SExpr.evalF de fuel context continuity).im = 0) :
    ApproximateSpec.errorValue de fuel context targetPost =
      (SExpr.evalF de fuel context column.synthEps).re +
        (SExpr.evalF de fuel context continuity).re *
          ApproximateSpec.errorValue de fuel context sourcePost := by
  rw [GeneratedResourceColumn.compiler_expression _ _ _ _ _ emitted]
  exact (reviewed.totalErrorMatches sourcePost targetPost hs ht).value de fuel context hreal

/-- The resource column and reviewed quantum row share the compiler expression while the
quantum row includes the full inherited source tolerance. This uses the already proved
review transformation; it does not equate `synthEps` with the total target error. -/
theorem Stage.reviewed_resource_error {ctx : Context} {rawGs : PPMGadgetEnv}
    {saved : QParamPPMAST} (s : Stage ctx rawGs saved) (dataEnd : GExpr)
    {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    (column : AuthoredResourceColumn.Column)
    (emitted : GeneratedResourceColumn.emit s.out s.width dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (context : Ctx)
    (hc : ResourceExpressions.IndexContext env ctx.ae context)
    (sourcePost targetPost : Assertion)
    (hs : source.ensures = some sourcePost) (ht : target.ensures = some targetPost)
    (hreal : (SExpr.evalF de fuel context continuity).im = 0) :
    ApproximateSpec.errorValue de fuel context targetPost =
      (SExpr.evalF de fuel context column.synthEps).re +
        (SExpr.evalF de fuel context continuity).re *
          ApproximateSpec.errorValue de fuel context sourcePost := by
  rw [(GeneratedResourceColumn.correctAt _ _ _ _ _ emitted de fuel env ctx.ae context hc).2.1]
  exact (reviewed.totalErrorMatches sourcePost targetPost hs ht).value de fuel context hreal

#verify_clean Stage.resource_column_local
#verify_clean Stage.resource_column
#verify_clean Stage.reviewed_resource_error_local
#verify_clean Stage.reviewed_resource_error

end FormalRV.QParamSpecPPM.ProductionSavedFrontend
