import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation
import FormalRV.QParamSpecPPM.CitedCallFrontend
import FormalRV.QParamSpecPPM.ProductionConditions

/-! Parameter branches retain both callee checks and select the executed arm's positive error.
This exercises the real frontend, compiler and producer, not a separately postulated channel. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedBranchRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ProductionConditions

def context : ProductionDraft.Context :=
  ⟨CitedCallApproximation.sourceGs, CitedCallApproximation.rawGs,
    CitedCallApproximation.targetGs, Synthesis.truncate, 3, [], 4, 2, 3,
    .lit 2, .lit 2, .lit 3⟩

def source : Circ := .ite (.isZero (.var "flag"))
  (.call "phase" [.lit 1, .var "left"] MapExpr.idM)
  (.call "phase" [.lit 1, .var "right"] MapExpr.idM)

def target : QParamPPMAST := .ite (.isZero (.var "flag"))
  (.call "phase" [.lit 1, .var "left"] MapExpr.idM)
  (.call "phase" [.lit 1, .var "right"] MapExpr.idM)

def parameters (flag left right : Nat) : VarEnv :=
  [("flag", flag), ("left", left), ("right", right)]

noncomputable def draft :
    CitedCallDraft.Draft context 3 3 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  (CitedCallFrontend.build context (CitedCallFrontend.localBodies context) 3 3
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).get (by qppm_kernel_rfl)

theorem conditions (flag left right : Nat) : draft.conditions (parameters flag left right) := by
  qppm_discharge_conditions [context, parameters, GExpr.subst]

noncomputable def generated :
    CitedCallDraft.Generated context CitedCallApproximation.rawGs 3 source where
  compiled := (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)
  library := CitedCallApproximation.library_resolved
  draft := draft

theorem selected_error (flag left right : Nat) :
    (draft.bounds (parameters flag left right)).error =
      if flag = 0 then RzTruncationPacket.error left else RzTruncationPacket.error right := by
  change (if (GPred.isZero (.var "flag")).eval (parameters flag left right) [] then
    (⟨RzTruncationPacket.error left, 1, 1, 1⟩ : ScopedProductionCore.Bounds)
    else ⟨RzTruncationPacket.error right, 1, 1, 1⟩).error = _
  by_cases h : flag = 0 <;> simp [h, GPred.eval, nexpr_eval, parameters]

theorem error_positive (flag left right : Nat) :
    0 < (draft.bounds (parameters flag left right)).error := by
  rw [selected_error]
  split <;> exact RzTruncationPacket.error_pos _

theorem compiler_correct (flag left right : Nat) :
    ∃ S actual : BaseCom 4,
      PendingCompiler.SourceAt CitedCallApproximation.sourceGs 3 [] 4
        (parameters flag left right) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate CitedCallApproximation.rawGs 3 [] 4
        (.lit 2) (.lit 2) (.lit 3) (parameters flag left right) target = some actual ∧
      ∃ J : DensityMat 4 → DensityMat 4,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 2) actual S J
          (if flag = 0 then RzTruncationPacket.error left
            else RzTruncationPacket.error right) := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ :=
    generated.correct (parameters flag left right) (conditions flag left right)
  refine ⟨S, actual, hs, ht, J, ?_⟩
  rw [← selected_error]
  exact hj

#verify_clean conditions
#verify_clean generated
#verify_clean selected_error
#verify_clean error_positive
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedBranchRegression
