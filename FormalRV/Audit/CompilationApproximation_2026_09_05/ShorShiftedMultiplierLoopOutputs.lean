import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata
import FormalRV.QParamSpecPPM.CertifiedLoopSizeExact

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorShiftedMultiplierLayout (sitePitch recordStep insideSite insideRecord)
attribute [local irreducible] ShorShiftedModularComposition.called certificateAt

def finalScope (site : GExpr) : Scope :=
  ⟨addIndex site (mulIndex (.sub (.var "bits") (.lit 0)) sitePitch), []⟩

noncomputable def finalRecords (dim D R M : Nat) (cmap : CMap) (record : GExpr) : Cursor :=
  ⟨.add record (.mul (.sub (.var "bits") (.lit 0)) (recordStep dim D R M)), cmap⟩

theorem exits (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) :
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.after =
        finalScope site ∧
      (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.records =
        finalRecords dim D R M cmap record := by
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
  exact CertifiedPacket.deriveLoop_metadata
    (ctx := ShorLocalCallees.context dim D R M) (sf := 37) (tf := 146)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "w" (.lit 0) (.var "bits")
    (count value modulus dim D R M hv hn) (child value modulus dim D R M off hv hn)
    sitePitch ShorShiftedMultiplierLayout.footprint hy c hc hw hbound
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk)
    (by unfold certificateAt; exact (Option.some_get _).symm)

#verify_clean exits

theorem width_formula (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) :
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).width =
      .mul (.sub (.var "bits") (.lit 0)) (recordStep dim D R M) := by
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
  exact CertifiedPacket.deriveLoop_width
    (ctx := ShorLocalCallees.context dim D R M) (sf := 37) (tf := 146)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "w" (.lit 0) (.var "bits")
    (count value modulus dim D R M hv hn) (child value modulus dim D R M off hv hn)
    sitePitch ShorShiftedMultiplierLayout.footprint hy c hc hw hbound
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk)
    (by unfold certificateAt; exact (Option.some_get _).symm)

#verify_clean width_formula

theorem isExact (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) :
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.isExact =
      true := by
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
  have h := CertifiedPacket.deriveLoop_isExact
    (ctx := ShorLocalCallees.context dim D R M) (sf := 37) (tf := 146)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "w" (.lit 0) (.var "bits")
    (count value modulus dim D R M hv hn) (child value modulus dim D R M off hv hn)
    sitePitch ShorShiftedMultiplierLayout.footprint hy c hc hw hbound
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk)
    (by unfold certificateAt; exact (Option.some_get _).symm)
  rw [h]
  exact ShorShiftedModularComposition.isExact value modulus dim D R M cmap off
    (insideSite site) (insideRecord dim D R M record) hv hn hb hk

#verify_clean isExact
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
