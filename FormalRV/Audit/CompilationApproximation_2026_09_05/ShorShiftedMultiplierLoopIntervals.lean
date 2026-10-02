import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoopOutputs
import FormalRV.QParamSpecPPM.CertifiedLoopIntervals

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorShiftedMultiplierLayout (sitePitch recordStep insideSite insideRecord)
attribute [local irreducible] ShorShiftedModularComposition.called certificateAt

theorem intervals (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) (env : VarEnv) :
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.lo env =
        R + record.eval env [] ∧
      (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.hi env =
        R + record.eval env [] +
          (2868 * (GExpr.var "bits").eval env [] + 189) * (GExpr.var "bits").eval env [] := by
  let c := ShorShiftedModularComposition.called value modulus dim D R M cmap off
    (insideSite site) (insideRecord dim D R M record) hv hn hb hk
  have hc : child value modulus dim D R M off hv hn
      ⟨insideSite site, []⟩ ⟨insideRecord dim D R M record, cmap⟩ = some c := by
    unfold child
    simp only [dif_pos hb, dif_pos hk]
    rfl
  have hw := ShorShiftedModularComposition.width_formula value modulus dim D R M cmap off
    (insideSite site) (insideRecord dim D R M record) hv hn hb hk
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "w" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    have h := ShorShiftedModularComposition.bounded_width dim D R M
    simpa only [ShorShiftedModularComposition.counted,
      ShorShiftedModularComposition.width_formula] using h
  have h := CertifiedPacket.deriveLoop_intervals
    (ctx := ShorLocalCallees.context dim D R M) (sf := 37) (tf := 146)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "w" (.lit 0) (.var "bits")
    (count value modulus dim D R M hv hn) (child value modulus dim D R M off hv hn)
    sitePitch ShorShiftedMultiplierLayout.footprint hy c hc hw hbound
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk)
    (by unfold certificateAt; exact (Option.some_get _).symm) env
  change (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.lo
      env = R + record.eval env [] ∧
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.hi env =
      R + record.eval env [] + (recordStep dim D R M).eval env [] *
        (GExpr.var "bits").eval env [] at h
  simpa only [ShorShiftedMultiplierLayout.record_scalar] using h

#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
