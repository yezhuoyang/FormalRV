import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
import FormalRV.QParamSpecPPM.CertifiedLoopConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
attribute [local irreducible] ShorPrintedMCPEncodeLeaf.called certificateAt

theorem conditions_iff (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "r" ∉ site.freeVars []) (env : VarEnv) :
    (certificateAt dim D R M cmap off site record hs).packet.conditions
      env ↔
      D ≤ R + record.eval env [] ∧
      R + record.eval env [] + recordStep.eval env [] *
        (GExpr.var "bits").eval env [] ≤ M ∧ M < dim ∧
      ∀ w < (GExpr.var "bits").eval env [],
        let inner := ("r", w) :: env
        let c := ShorPrintedMCPEncodeLeaf.called dim D R M cmap off
          (insideSite site) (insideRecord record)
        off.eval inner [] = off.eval env [] ∧
        c.packet.lo inner = R + record.eval env [] + recordStep.eval env [] * w ∧
        c.packet.hi inner = R + record.eval env [] + recordStep.eval env [] * (w + 1) ∧
        c.packet.conditions inner := by
  let c := ShorPrintedMCPEncodeLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hc : child dim D R M off
      ⟨insideSite site, []⟩ ⟨insideRecord record, cmap⟩ = some c := by
    unfold child
    rfl
  have hw := ShorPrintedMCPEncodeLeaf.width_same dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "r" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    exact bounded
  have hy : loopLayoutOK "r" (.lit 0) site (.lit 61) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  have result := CertifiedPacket.deriveLoop_conditions
    (ctx := ShorPrintedReadout.printedContext dim D R M) (sf := 31) (tf := 1025)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "r" (.lit 0) (.var "bits")
    count (child dim D R M off)
    (.lit 61) footprint hy c hc hw hbound
    (certificateAt dim D R M cmap off site record hs)
    (by unfold certificateAt; exact (Option.some_get _).symm) env
  simpa only [ShorPrintedReadout.printedContext, ShorLocalCallees.context, nexpr_eval,
    Nat.sub_zero, Nat.zero_add, count,
    recordStep] using result

#verify_clean conditions_iff
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
