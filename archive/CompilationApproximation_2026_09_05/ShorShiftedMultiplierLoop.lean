import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLayout
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorLocalCallees (context)
open ShorShiftedMultiplierLayout (sitePitch recordStep insideSite insideRecord)
attribute [local irreducible] ShorShiftedModularComposition.called

noncomputable def count (value modulus : GExpr) (dim D R M : Nat)
    (hv : "b" ∉ value.freeVars []) (hn : "b" ∉ modulus.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 146 ⟨.lit 0, []⟩
      (.call "!ctl!cAddModN" (ShorShiftedModularComposition.args value modulus) MapExpr.idM) where
  out := (ShorShiftedModularComposition.called value modulus dim D R M []
    (.lit 0) (.lit 0) (.lit 0) hv hn (by decide) (by decide)).out
  after := ShorShiftedModularComposition.finalScope (.lit 0)
  records := ShorShiftedModularComposition.recordWidth dim D R M
  scope := by
    have h := (ShorShiftedModularComposition.called value modulus dim D R M []
      (.lit 0) (.lit 0) (.lit 0) hv hn (by decide) (by decide)).scope_eq
    rw [(ShorShiftedModularComposition.exits value modulus dim D R M []
      (.lit 0) (.lit 0) (.lit 0) hv hn (by decide) (by decide)).1] at h
    exact h
  width := (ShorShiftedModularComposition.called value modulus dim D R M []
    (.lit 0) (.lit 0) (.lit 0) hv hn (by decide) (by decide)).width_eq.trans
      (ShorShiftedModularComposition.width_formula value modulus dim D R M []
        (.lit 0) (.lit 0) (.lit 0) hv hn (by decide) (by decide))

noncomputable def child (value modulus : GExpr) (dim D R M : Nat) (off : GExpr)
    (hv : "b" ∉ value.freeVars []) (hn : "b" ∉ modulus.freeVars [])
    (s : Scope) (r : Cursor) :
    Option (CertifiedPacket.Certificate (context dim D R M) 37 146 s r off
      (.call "!ctl!cAddModN" (ShorShiftedModularComposition.args value modulus) MapExpr.idM)
      (.call "!ctl!cAddModN" (ShorShiftedModularComposition.args value modulus) MapExpr.idM)) :=
  if hnames : s.names = [] then
    if hb : "b" ∉ s.next.freeVars [] then
      if hk : "k" ∉ s.next.freeVars [] then
        some (CertifiedPacket.atEntry
          (ShorShiftedModularComposition.called value modulus dim D R M r.cmap off
            s.next r.base hv hn hb hk)
          (by cases s; simp_all) (by cases r; rfl))
      else none
    else none
  else none

noncomputable def buildAt (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) :=
  CertifiedPacket.deriveLoop (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
    false "w" (.lit 0) (.var "bits") (count value modulus dim D R M hv hn)
    (child value modulus dim D R M off hv hn)

theorem buildsAt (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) :
    (buildAt value modulus dim D R M cmap off site record hv hn).isSome = true := by
  let rin := insideRecord dim D R M record
  let c := ShorShiftedModularComposition.called value modulus dim D R M cmap
    off (insideSite site) rin hv hn hb hk
  unfold buildAt
  refine CertifiedPacket.deriveLoop_isSome
    (ctx := context dim D R M) (sf := 37) (tf := 146)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "w" (.lit 0) (.var "bits")
    (count value modulus dim D R M hv hn) (child value modulus dim D R M off hv hn)
    sitePitch ShorShiftedMultiplierLayout.footprint hy c ?_ ?_ ?_
  · change child value modulus dim D R M off hv hn
      ⟨insideSite site, []⟩ ⟨rin, cmap⟩ = some c
    unfold child
    simp only [dif_pos rfl, dif_pos hb, dif_pos hk]
    rfl
  · exact ShorShiftedModularComposition.width_formula value modulus dim D R M cmap
      off (insideSite site) rin hv hn hb hk
  · change (FormalRV.QParam.ExprBounds.upperBound "w" (.var "bits") c.width).isSome = true
    rw [ShorShiftedModularComposition.width_formula]
    have h := ShorShiftedModularComposition.bounded_width dim D R M
    simpa only [ShorShiftedModularComposition.counted,
      ShorShiftedModularComposition.width_formula] using h

noncomputable def certificateAt (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) :=
  (buildAt value modulus dim D R M cmap off site record hv hn).get
    (buildsAt value modulus dim D R M cmap off site record hv hn hy hb hk)

#verify_clean count
#verify_clean buildsAt
#verify_clean certificateAt
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
