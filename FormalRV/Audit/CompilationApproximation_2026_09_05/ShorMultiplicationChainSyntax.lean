import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationLayoutContracts

/-! Exact carry-chain body substitution at arbitrary caller sites. The explicit hygiene
hypothesis prevents the target substitution from renaming the local loop binder. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def bindings : List (String × GExpr) :=
  [("n", .var "bits"), ("base", .lit 2),
    ("__cw", .var "__cw"), ("__anc", .var "__anc")]

theorem binder_pin (body : QParamPPMAST) (site : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.underBinder bindings "k" body (site.freeVars []) = ("k", bindings) := by
  simp [QParamPPMAST.underBinder, bindings, FormalRV.Symbolic.NExpr.freeVars, hs]

theorem majority_source_pin :
    Circ.forRangeH "k" (.lit 0) (.var "bits") (ShorMultiplicationCarry.source .maj) =
      ScopedCallBoundary.sourceBody ShorMajorityChain.gadget ShorMultiplicationAdder.args := by
  qppm_kernel_rfl

theorem majority_target_pin (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.forRangeH "k" (.lit 0) (.var "bits") (ShorMultiplicationCarry.target .maj) =
      ScopedCallBoundary.targetBody ShorMajorityChain.parentGadget
        ShorMultiplicationAdder.args site := by
  have shape : ShorMajorityChain.parentGadget.body = ShorMajorityChain.target := by
    qppm_kernel_rfl
  have params : ShorMajorityChain.parentGadget.params.zip ShorMultiplicationAdder.args =
      bindings := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [shape, params]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  rw [hm, List.append_nil]
  change _ = ShorMajorityChain.target.substEWithAvoid (site.freeVars []) bindings
  unfold ShorMajorityChain.target
  rw [QParamPPMAST.substEWithAvoid, binder_pin _ site hs]
  qppm_kernel_rfl

theorem unmajority_source_pin :
    Circ.forRangeDown "k" (.var "bits") (ShorMultiplicationCarry.source .uma) =
      ScopedCallBoundary.sourceBody (ShorCarryChain.gadget .unmajority)
        ShorMultiplicationAdder.args := by
  qppm_kernel_rfl

theorem unmajority_target_pin (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    QParamPPMAST.forRangeDown "k" (.var "bits") (ShorMultiplicationCarry.target .uma) =
      ScopedCallBoundary.targetBody (ShorCarryChain.parentGadget .unmajority)
        ShorMultiplicationAdder.args site := by
  have shape : (ShorCarryChain.parentGadget .unmajority).body =
      ShorCarryChain.target .unmajority := by qppm_kernel_rfl
  have params : (ShorCarryChain.parentGadget .unmajority).params.zip
      ShorMultiplicationAdder.args = bindings := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [shape, params]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  rw [hm, List.append_nil]
  change _ = (ShorCarryChain.target .unmajority).substEWithAvoid (site.freeVars []) bindings
  unfold ShorCarryChain.target
  rw [QParamPPMAST.substEWithAvoid, binder_pin _ site hs]
  qppm_kernel_rfl

#verify_clean binder_pin
#verify_clean majority_source_pin
#verify_clean majority_target_pin
#verify_clean unmajority_source_pin
#verify_clean unmajority_target_pin

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChain
