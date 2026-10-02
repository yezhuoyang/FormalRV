import FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthScoping
import FormalRV.QParamSpecPPM.ClosedProductionCompile

/-! Construct the existing target stage for every depth of the actual saved Lookup gadget.
The width is the counter returned by that stage. This is a staging and reservation theorem;
quantum certificates and physical wire admission remain separate obligations. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthStage

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedQromData QromTargetParameters QromAllDepthScoping
open ProductionDraft (Context)

theorem library (policy : Synthesis.Policy) :
    Synthesis.resolveGadgets policy [lookup_target] = some [lookup_target] := by
  qppm_kernel_rfl

theorem staging (ctx : Context) (d : Nat) (p : Parameters)
    (hn : p.depth.1.eval [] [] = d) (hf : 95*d+512 ≤ ctx.tf) :
    ∃ s : ClosedProductionCompile.Stage ctx [lookup_target]
        (.call lookup_target.name p.args MapExpr.idM),
      ClosedProductionCompile.stage ctx [lookup_target]
        (.call lookup_target.name p.args MapExpr.idM) = some s ∧
      ∀ env ae, s.width.eval env ae = sites d (p.width.1.eval [] []) := by
  obtain ⟨out,width,h,hc,hw⟩ := scoping [lookup_target] (by simp) d ctx.tf p hn
    (.lit 0) [] rfl hf
  have hs : ClosedBranchScoping.inlineCallsScoped [lookup_target] ctx.tf
      (.call lookup_target.name p.args MapExpr.idM) = some (out,width) := by
    simp [ClosedBranchScoping.inlineCallsScoped, h]
  refine ⟨⟨[lookup_target], .call lookup_target.name p.args MapExpr.idM, out, width,
    library ctx.policy, rfl, hs⟩, ?_, ?_⟩
  · unfold ClosedProductionCompile.stage
    split
    next hg => rw [library ctx.policy] at hg; cases hg
    next gadgets hg =>
      have he : gadgets = [lookup_target] :=
        Option.some.inj (hg.symm.trans (library ctx.policy))
      subst gadgets
      dsimp only [Synthesis.resolve]
      split
      next ht => rw [hs] at ht; cases ht
      next out' width' ht =>
        cases Option.some.inj (ht.symm.trans hs)
        rfl
  · intro env ae
    rw [closedE_eval width hc env ae]
    simpa [nexpr_eval] using hw

#verify_clean library
#verify_clean staging

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromAllDepthStage
