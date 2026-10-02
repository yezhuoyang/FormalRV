import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
import FormalRV.QParamSpecPPM.CertifiedLoopConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorCellLayout (sitePitch insideSite inside_fresh)
attribute [local irreducible] ShorCell.certificate certificateAt

theorem conditions_iff (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars []) (env : VarEnv) :
    (certificateAt dim D R M cmap off site record hb hk hw hs hr hj).packet.conditions env ↔
      D ≤ R + record.eval env [] ∧
      R + record.eval env [] + (recordStep dim D R M).eval env [] *
        (GExpr.var "m").eval env [] ≤ M ∧ M < dim ∧
      ∀ j < (GExpr.var "m").eval env [],
        let inner := ("j", j) :: env
        let c := ShorCell.certificate dim D R M cmap off
          (insideSite site) (insideRecord dim D R M record)
          (inside_fresh "b" site (by decide) (by decide) hb)
          (inside_fresh "k" site (by decide) (by decide) hk)
          (inside_fresh "w" site (by decide) (by decide) hw)
          (inside_fresh "s" site (by decide) (by decide) hs)
          (inside_fresh "r" site (by decide) (by decide) hr)
        off.eval inner [] = off.eval env [] ∧
        c.packet.lo inner = R + record.eval env [] + (recordStep dim D R M).eval env [] * j ∧
        c.packet.hi inner = R + record.eval env [] + (recordStep dim D R M).eval env [] * (j + 1) ∧
        c.packet.conditions inner := by
  have hb' := inside_fresh "b" site (by decide) (by decide) hb
  have hk' := inside_fresh "k" site (by decide) (by decide) hk
  have hw' := inside_fresh "w" site (by decide) (by decide) hw
  have hs' := inside_fresh "s" site (by decide) (by decide) hs
  have hr' := inside_fresh "r" site (by decide) (by decide) hr
  let c := ShorCell.certificate dim D R M cmap off (insideSite site)
    (insideRecord dim D R M record) hb' hk' hw' hs' hr'
  have hc : child dim D R M off ⟨insideSite site, []⟩
      ⟨insideRecord dim D R M record, cmap⟩ = some c := by
    unfold child
    simp only [dif_pos rfl, dif_pos hb', dif_pos hk', dif_pos hw', dif_pos hs', dif_pos hr']
    rfl
  have hwidth := ShorCell.width_formula dim D R M cmap off (insideSite site)
    (insideRecord dim D R M record) hb' hk' hw' hs' hr'
  have hbound : (FormalRV.QParam.ExprBounds.upperBound "j" (.var "m") c.width).isSome =
      true := by
    rw [hwidth]
    exact ShorCell.bounded_width "j" (.var "m") dim D R M (by decide)
  have hy : loopLayoutOK "j" (.lit 0) site sitePitch = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hj, ShorCellLayout.site_fresh "j" (by decide)]
  have result := CertifiedPacket.deriveLoop_conditions
    (ctx := ShorLocalCallees.context dim D R M) (sf := 51) (tf := 159)
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩) "j" (.lit 0) (.var "m")
    (count dim D R M) (child dim D R M off) sitePitch ShorCellLayout.footprint hy
    c hc hwidth hbound (certificateAt dim D R M cmap off site record hb hk hw hs hr hj)
    (by unfold certificateAt; exact (Option.some_get _).symm) env
  simpa only [ShorLocalCallees.context, nexpr_eval, Nat.sub_zero, Nat.zero_add,
    count, recordStep] using result

#verify_clean conditions_iff
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
