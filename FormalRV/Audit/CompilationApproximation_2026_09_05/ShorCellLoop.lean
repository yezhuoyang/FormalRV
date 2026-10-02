import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellSiteLayout
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorLocalCallees (context)
open ShorCellLayout (sitePitch insideSite)
attribute [local irreducible] ShorCell.certificate

noncomputable def count (dim D R M : Nat) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 159 ⟨.lit 0, []⟩ ShorCell.target where
  out := (ShorCell.certificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)).out
  after := ShorCell.finalScope (.lit 0)
  records := ShorCell.recordWidth dim D R M
  scope := by
    have h := (ShorCell.certificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)).scope_eq
    rw [(ShorCell.exits dim D R M [] (.lit 0) (.lit 0) (.lit 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)).1] at h
    exact h
  width := (ShorCell.certificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)).width_eq.trans
      (ShorCell.width_formula dim D R M [] (.lit 0) (.lit 0) (.lit 0)
        (by decide) (by decide) (by decide) (by decide) (by decide))

noncomputable def recordStep (dim D R M : Nat) : GExpr :=
  recordPitch "j" (.var "m") (ShorCell.recordWidth dim D R M)

noncomputable def insideRecord (dim D R M : Nat) (record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "j") (.lit 0)) (recordStep dim D R M))

noncomputable def child (dim D R M : Nat) (off : GExpr) (s : Scope) (r : Cursor) :
    Option (CertifiedPacket.Certificate (context dim D R M) 51 159 s r off
      ShorStatements.modCell ShorCell.target) :=
  if hn : s.names = [] then
    if hb : "b" ∉ s.next.freeVars [] then
      if hk : "k" ∉ s.next.freeVars [] then
        if hw : "w" ∉ s.next.freeVars [] then
          if hs : "s" ∉ s.next.freeVars [] then
            if hr : "r" ∉ s.next.freeVars [] then
              some (CertifiedPacket.atEntry
                (ShorCell.certificate dim D R M r.cmap off s.next r.base hb hk hw hs hr)
                (by cases s; simp_all) (by cases r; rfl))
            else none
          else none
        else none
      else none
    else none
  else none

noncomputable def buildAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
    false "j" (.lit 0) (.var "m") (count dim D R M) (child dim D R M off)

theorem buildsAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars []) :
    (buildAt dim D R M cmap off site record).isSome = true := by
  have hb' := ShorCellLayout.inside_fresh "b" site (by decide) (by decide) hb
  have hk' := ShorCellLayout.inside_fresh "k" site (by decide) (by decide) hk
  have hw' := ShorCellLayout.inside_fresh "w" site (by decide) (by decide) hw
  have hs' := ShorCellLayout.inside_fresh "s" site (by decide) (by decide) hs
  have hr' := ShorCellLayout.inside_fresh "r" site (by decide) (by decide) hr
  let c := ShorCell.certificate dim D R M cmap off (insideSite site)
    (insideRecord dim D R M record) hb' hk' hw' hs' hr'
  unfold buildAt
  refine CertifiedPacket.deriveLoop_isSome
    (ctx := context dim D R M) (sf := 51) (tf := 159)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "j" (.lit 0) (.var "m")
    (count dim D R M) (child dim D R M off) sitePitch ShorCellLayout.footprint ?_ c ?_ ?_ ?_
  · simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hj, ShorCellLayout.site_fresh "j" (by decide)]
  · change child dim D R M off ⟨insideSite site, []⟩
      ⟨insideRecord dim D R M record, cmap⟩ = some c
    unfold child
    simp only [dif_pos rfl, dif_pos hb', dif_pos hk', dif_pos hw', dif_pos hs', dif_pos hr']
    rfl
  · exact ShorCell.width_formula dim D R M cmap off (insideSite site)
      (insideRecord dim D R M record) hb' hk' hw' hs' hr'
  · change (FormalRV.QParam.ExprBounds.upperBound "j" (.var "m") c.width).isSome = true
    rw [ShorCell.width_formula]
    exact ShorCell.bounded_width "j" (.var "m") dim D R M (by decide)

noncomputable def certificateAt (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars []) :=
  (buildAt dim D R M cmap off site record).get
    (buildsAt dim D R M cmap off site record hb hk hw hs hr hj)

#verify_clean count
#verify_clean buildsAt
#verify_clean certificateAt
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
