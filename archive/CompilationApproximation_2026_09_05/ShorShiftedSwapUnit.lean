import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCall
import FormalRV.QParamSpecPPM.CertifiedUnitBounds

/-! The shifted accumulator-swap loop has zero error and unit amplification, including its
retained controlled-swap calls. Quantitative composition uses the actual loop certificate. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore

theorem ShorShiftedSwapLeaf.unit_bounds (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv) :
    (called dim D R M cmap off site record).packet.bounds env = Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  rfl

namespace ShorShiftedSwapLoop
attribute [local irreducible] ShorShiftedSwapLeaf.called certificateAt

theorem unit_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (certificateAt dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  let c := ShorShiftedSwapLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  trans Bounds.loop (fun k ↦ c.packet.bounds (("s", 0 + k) :: env))
    ((GExpr.var "bits").eval env [] - 0)
  · refine CertifiedPacket.deriveLoop_bounds
      (ctx := ShorLocalCallees.context dim D R M) (sf := 31) (tf := 142)
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      false "s" (.lit 0) (.var "bits") count (child dim D R M off)
      (.lit 61) footprint ?_ c ?_ ?_ ?_ (certificateAt dim D R M cmap off site record hs)
      ?_ env
    · simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
    · unfold child
      rfl
    · exact ShorShiftedSwapLeaf.width_same dim D R M cmap off
        (insideSite site) (insideRecord record)
    · change (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits") c.width).isSome = true
      rw [ShorShiftedSwapLeaf.width_same]
      exact bounded
    · unfold certificateAt
      exact (Option.some_get _).symm
  · apply Bounds.loop_exact
    intro k
    exact ShorShiftedSwapLeaf.unit_bounds dim D R M cmap off
      (insideSite site) (insideRecord record) _

#verify_clean unit_bounds
end ShorShiftedSwapLoop

theorem ShorShiftedSwapCall.unit_bounds (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact ShorShiftedSwapLoop.unit_bounds dim D R M cmap off site record hs env

#verify_clean ShorShiftedSwapLeaf.unit_bounds
#verify_clean ShorShiftedSwapCall.unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05
