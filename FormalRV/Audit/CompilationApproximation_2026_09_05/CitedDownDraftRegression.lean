import FormalRV.QParamSpecPPM.CitedBackwardFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation

/-! Automatic descending call drafting consumes the stronger body certificate and a layout
catalog. Its actual compiler endpoint retains the finite sum of positive truncation errors. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownDraftRegression

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open CitedCallApproximation (phase sourceGs rawGs targetPhase targetGs library_resolved)

def context : ProductionDraft.Context :=
  ⟨sourceGs, rawGs, targetGs, Synthesis.truncate, 3, [], 4, 2, 3, .lit 2, .lit 2, .lit 3⟩
def sourceBody : Circ := .call "phase" [.lit 1, .var "i"] MapExpr.idM
def targetBody : QParamPPMAST := .call "phase" [.lit 1, .var "i"] MapExpr.idM
def source : Circ := .forRangeDown "i" (.var "n") sourceBody
def target : QParamPPMAST := .forRangeDown "i" (.var "n") targetBody

def bodySummary : CitedScopeSummary.Summary targetGs 2 ⟨.lit 0, []⟩ targetBody :=
  CitedScopeSummary.Summary.call (pg := targetPhase) rfl rfl
    (CitedScopeSummary.Summary.local (out := .nop) (after := ⟨.lit 0, []⟩) rfl rfl)

def entry : CitedBackwardFrontend.Entry context where
  key := ⟨2, .lit 0, [], .lit 0, [], .lit 0, "i", .var "n", targetBody⟩
  certificate := CitedAllocationSummary.downLayout bodySummary (.lit 0) rfl rfl bodySummary rfl
    ⟨.skip, ⟨.add (.lit 0) (.mul (.var "i") (.lit 0)), []⟩, rfl⟩

noncomputable def draft : CitedBackwardDraft.Draft context 3 3
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target :=
  (CitedBackwardFrontend.build context (CitedBackwardFrontend.localBodies context)
    (CitedBackwardFrontend.catalog context [entry]) 3 3
    ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).get (by qppm_kernel_rfl)

def parameters (n : Nat) : VarEnv := [("n", n)]

theorem conditions (n : Nat) : draft.conditions (parameters n) := by
  qppm_discharge_conditions [context, parameters, GExpr.subst]

noncomputable def generated : CitedBackwardDraft.Generated context rawGs 3 source where
  compiled := (CitedCompile.compile Synthesis.truncate source).get (by qppm_kernel_rfl)
  library := library_resolved
  draft := draft

theorem error_sum (n : Nat) : (draft.bounds (parameters n)).error =
    ((List.range n).map RzTruncationPacket.error).sum := by
  change (ScopedProductionCore.Bounds.down
    (fun k ↦ ⟨RzTruncationPacket.error k, 1, 1, 1⟩) n).error = _
  rw [ScopedProductionCore.Bounds.down_unit]

theorem compiler_correct (n : Nat) : ∃ S actual : BaseCom 4,
    PendingCompiler.SourceAt sourceGs 3 [] 4 (parameters n) 0 source S ∧
    ScopedInterpretation.denote Synthesis.truncate rawGs 3 [] 4
      (.lit 2) (.lit 2) (.lit 3) (parameters n) generated.compiled.raw = some actual ∧
    ∃ J : DensityMat 4 → DensityMat 4,
      Junk.ApproxLowersUpToJunkOn
        (RegionComposition.pool 3 (draft.lo (parameters n)) (draft.hi (parameters n))) actual S J
        ((List.range n).map RzTruncationPacket.error).sum := by
  rw [← error_sum]
  exact (generated.correct (parameters n) (conditions n)).2

theorem missing_layout_refused :
    (CitedBackwardFrontend.build context (CitedBackwardFrontend.localBodies context)
      (CitedBackwardFrontend.catalog context []) 3 3
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).isSome = false := by
  qppm_kernel_rfl

theorem missing_body_refused :
    (CitedBackwardFrontend.build context (fun _ _ _ _ _ _ _ _ ↦ none)
      (CitedBackwardFrontend.catalog context [entry]) 3 3
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) source target).isSome = false := by
  qppm_kernel_rfl

#verify_clean entry
#verify_clean draft
#verify_clean conditions
#verify_clean generated
#verify_clean error_sum
#verify_clean compiler_correct
#verify_clean missing_layout_refused
#verify_clean missing_body_refused

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownDraftRegression
