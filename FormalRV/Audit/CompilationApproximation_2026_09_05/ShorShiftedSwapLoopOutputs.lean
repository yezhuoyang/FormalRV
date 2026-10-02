import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLoop
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata
import FormalRV.QParamSpecPPM.CertifiedLoopSizeExact
import FormalRV.QParamSpecPPM.CertifiedLoopIntervals

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
attribute [local irreducible] ShorShiftedSwapLeaf.called certificateAt

def finalScope (site : GExpr) : Scope :=
  ⟨addIndex site (mulIndex (.sub (.var "bits") (.lit 0)) (.lit 61)), []⟩

def finalRecords (cmap : CMap) (record : GExpr) : Cursor :=
  ⟨.add record (.mul (.sub (.var "bits") (.lit 0)) recordStep), cmap⟩

theorem exits (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) :
    (certificateAt dim D R M cmap off site record hs).packet.after = finalScope site ∧
      (certificateAt dim D R M cmap off site record hs).packet.records =
        finalRecords cmap record := by
  let c := ShorShiftedSwapLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hc : child dim D R M off
      ⟨insideSite site, []⟩ ⟨insideRecord record, cmap⟩ = some c := by
    unfold child
    rfl
  have hw := ShorShiftedSwapLeaf.width_same dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    exact bounded
  have hy : loopLayoutOK "s" (.lit 0) site (.lit 61) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  exact CertifiedPacket.deriveLoop_metadata
    (ctx := ShorLocalCallees.context dim D R M) (sf := 31) (tf := 142)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "s" (.lit 0) (.var "bits")
    count (child dim D R M off) (.lit 61) footprint hy c hc hw hbound
    (certificateAt dim D R M cmap off site record hs)
    (by unfold certificateAt; exact (Option.some_get _).symm)

#verify_clean exits

theorem width_formula (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) :
    (certificateAt dim D R M cmap off site record hs).width =
      .mul (.sub (.var "bits") (.lit 0)) recordStep := by
  let c := ShorShiftedSwapLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hc : child dim D R M off
      ⟨insideSite site, []⟩ ⟨insideRecord record, cmap⟩ = some c := by
    unfold child
    rfl
  have hw := ShorShiftedSwapLeaf.width_same dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    exact bounded
  have hy : loopLayoutOK "s" (.lit 0) site (.lit 61) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  exact CertifiedPacket.deriveLoop_width
    (ctx := ShorLocalCallees.context dim D R M) (sf := 31) (tf := 142)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "s" (.lit 0) (.var "bits")
    count (child dim D R M off) (.lit 61) footprint hy c hc hw hbound
    (certificateAt dim D R M cmap off site record hs)
    (by unfold certificateAt; exact (Option.some_get _).symm)

#verify_clean width_formula

theorem isExact (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) :
    (certificateAt dim D R M cmap off site record hs).packet.isExact = true := by
  let c := ShorShiftedSwapLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hc : child dim D R M off
      ⟨insideSite site, []⟩ ⟨insideRecord record, cmap⟩ = some c := by
    unfold child
    rfl
  have hw := ShorShiftedSwapLeaf.width_same dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    exact bounded
  have hy : loopLayoutOK "s" (.lit 0) site (.lit 61) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  have h := CertifiedPacket.deriveLoop_isExact
    (ctx := ShorLocalCallees.context dim D R M) (sf := 31) (tf := 142)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "s" (.lit 0) (.var "bits")
    count (child dim D R M off) (.lit 61) footprint hy c hc hw hbound
    (certificateAt dim D R M cmap off site record hs)
    (by unfold certificateAt; exact (Option.some_get _).symm)
  rw [h]
  exact ShorShiftedSwapLeaf.isExact dim D R M cmap off (insideSite site) (insideRecord record)

#verify_clean isExact

theorem intervals (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (certificateAt dim D R M cmap off site record hs).packet.lo env = R + record.eval env [] ∧
      (certificateAt dim D R M cmap off site record hs).packet.hi env =
        R + record.eval env [] + 183 * (GExpr.var "bits").eval env [] := by
  let c := ShorShiftedSwapLeaf.called dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hc : child dim D R M off
      ⟨insideSite site, []⟩ ⟨insideRecord record, cmap⟩ = some c := by
    unfold child
    rfl
  have hw := ShorShiftedSwapLeaf.width_same dim D R M cmap off
    (insideSite site) (insideRecord record)
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "s" (.var "bits") c.width).isSome =
      true := by
    rw [hw]
    exact bounded
  have hy : loopLayoutOK "s" (.lit 0) site (.lit 61) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  have h := CertifiedPacket.deriveLoop_intervals
    (ctx := ShorLocalCallees.context dim D R M) (sf := 31) (tf := 142)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "s" (.lit 0) (.var "bits")
    count (child dim D R M off) (.lit 61) footprint hy c hc hw hbound
    (certificateAt dim D R M cmap off site record hs)
    (by unfold certificateAt; exact (Option.some_get _).symm) env
  change (certificateAt dim D R M cmap off site record hs).packet.lo env =
      R + record.eval env [] ∧
    (certificateAt dim D R M cmap off site record hs).packet.hi env =
      R + record.eval env [] + recordStep.eval env [] * (GExpr.var "bits").eval env [] at h
  simpa only [record_scalar] using h

#verify_clean intervals

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapLoop
