import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
import FormalRV.QParamSpecPPM.CertifiedLoopConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorShiftedMultiplierLayout (sitePitch recordStep insideSite insideRecord)
attribute [local irreducible] ShorShiftedModularComposition.called certificateAt

theorem conditions_iff (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) (env : VarEnv) :
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.conditions
      env ↔
      D ≤ R + record.eval env [] ∧
      R + record.eval env [] + (recordStep dim D R M).eval env [] *
        (GExpr.var "bits").eval env [] ≤ M ∧ M < dim ∧
      ∀ w < (GExpr.var "bits").eval env [],
        let inner := ("w", w) :: env
        let c := ShorShiftedModularComposition.called value modulus dim D R M cmap off
          (insideSite site) (insideRecord dim D R M record) hv hn hb hk
        off.eval inner [] = off.eval env [] ∧
        c.packet.lo inner = R + record.eval env [] + (recordStep dim D R M).eval env [] * w ∧
        c.packet.hi inner = R + record.eval env [] + (recordStep dim D R M).eval env [] * (w + 1) ∧
        c.packet.conditions inner := by
  let c := ShorShiftedModularComposition.called value modulus dim D R M cmap off
    (insideSite site) (insideRecord dim D R M record) hv hn hb hk
  have hc : child value modulus dim D R M off hv hn
      ⟨insideSite site, []⟩ ⟨insideRecord dim D R M record, cmap⟩ = some c := by
    unfold child
    simp only [dif_pos rfl, dif_pos hb, dif_pos hk]
    rfl
  have hw := ShorShiftedModularComposition.width_formula value modulus dim D R M cmap off
    (insideSite site) (insideRecord dim D R M record) hv hn hb hk
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "w" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    have h := ShorShiftedModularComposition.bounded_width dim D R M
    simpa only [ShorShiftedModularComposition.counted,
      ShorShiftedModularComposition.width_formula] using h
  have result := CertifiedPacket.deriveLoop_conditions
    (ctx := ShorLocalCallees.context dim D R M) (sf := 37) (tf := 146)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "w" (.lit 0) (.var "bits")
    (count value modulus dim D R M hv hn) (child value modulus dim D R M off hv hn)
    sitePitch ShorShiftedMultiplierLayout.footprint hy c hc hw hbound
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk)
    (by unfold certificateAt; exact (Option.some_get _).symm) env
  simpa only [ShorLocalCallees.context, nexpr_eval, Nat.sub_zero, Nat.zero_add, count,
    recordStep] using result

#verify_clean conditions_iff
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
