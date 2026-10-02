import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeCall
import FormalRV.QParamSpecPPM.CertifiedUnitBounds

/-! Complete unit bounds of the actual printed MCP encoding calls, including their loop. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore

namespace ShorPrintedMCPEncodeLeaf
theorem unit_bounds (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv) :
    (called dim D R M cmap off site record).packet.bounds env = Bounds.exact := rfl
#verify_clean unit_bounds
end ShorPrintedMCPEncodeLeaf

namespace ShorPrintedMCPEncodeLoop
attribute [local irreducible] ShorPrintedMCPEncodeLeaf.called certificateAt

theorem unit_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "r" ∉ site.freeVars []) (env : VarEnv) :
    (certificateAt dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  let c := ShorPrintedMCPEncodeLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  trans Bounds.loop (fun k ↦ c.packet.bounds (("r", 0 + k) :: env))
    ((GExpr.var "bits").eval env [] - 0)
  · refine CertifiedPacket.deriveLoop_bounds
      (ctx := ShorPrintedReadout.printedContext dim D R M) (sf := 31) (tf := 1025)
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      false "r" (.lit 0) (.var "bits") count (child dim D R M off) (.lit 61)
      footprint ?_ c ?_ ?_ ?_ (certificateAt dim D R M cmap off site record hs) ?_ env
    · simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
    · unfold child
      rfl
    · exact ShorPrintedMCPEncodeLeaf.width_same dim D R M cmap off
        (insideSite site) (insideRecord record)
    · change (FormalRV.QParam.ExprBounds.upperBound "r" (.var "bits") c.width).isSome = true
      rw [ShorPrintedMCPEncodeLeaf.width_same]
      exact bounded
    · unfold certificateAt
      exact (Option.some_get _).symm
  · apply Bounds.loop_exact
    intro k
    exact ShorPrintedMCPEncodeLeaf.unit_bounds _ _ _ _ _ _ _ _ _

#verify_clean unit_bounds
end ShorPrintedMCPEncodeLoop

namespace ShorPrintedMCPEncodeCall
attribute [local irreducible] ShorPrintedMCPEncodeLoop.certificateAt

theorem reverse_unit_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "r" ∉ site.freeVars []) (env : VarEnv) :
    (reverseCalled dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  rw [reverseCalled, CertifiedPacket.callWithEntryBodies_bounds]
  exact ShorPrintedMCPEncodeLoop.unit_bounds _ _ _ _ _ _ _ _ _ _

attribute [local irreducible] reverseCalled

theorem unit_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "r" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact reverse_unit_bounds _ _ _ _ _ _ _ _ _ _

#verify_clean reverse_unit_bounds
#verify_clean unit_bounds
end ShorPrintedMCPEncodeCall
end FormalRV.Audit.CompilationApproximation_2026_09_05
