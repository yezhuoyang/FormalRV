import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellUnit

/-! Complete unit bounds for Shor's actual modular-multiplication statement at arbitrary
allocation entries. The scoped loop retains the MCP call and its actual trip expressions. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore ShorCellLayout
attribute [local irreducible] ShorCell.certificate certificateAt

theorem unit_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars []) (env : VarEnv) :
    (certificateAt dim D R M cmap off site record hb hk hw hs hr hj).packet.bounds env =
      Bounds.exact := by
  have hb' := inside_fresh "b" site (by decide) (by decide) hb
  have hk' := inside_fresh "k" site (by decide) (by decide) hk
  have hw' := inside_fresh "w" site (by decide) (by decide) hw
  have hs' := inside_fresh "s" site (by decide) (by decide) hs
  have hr' := inside_fresh "r" site (by decide) (by decide) hr
  let c := ShorCell.certificate dim D R M cmap off (insideSite site)
    (insideRecord dim D R M record) hb' hk' hw' hs' hr'
  trans Bounds.loop (fun k ↦ c.packet.bounds (("j", 0 + k) :: env))
    ((GExpr.var "m").eval env [] - 0)
  · refine CertifiedPacket.deriveLoop_bounds
      (ctx := ShorLocalCallees.context dim D R M) (sf := 51) (tf := 159)
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      false "j" (.lit 0) (.var "m") (count dim D R M) (child dim D R M off) sitePitch
      footprint ?_ c ?_ ?_ ?_
      (certificateAt dim D R M cmap off site record hb hk hw hs hr hj) ?_ env
    · simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hj, site_fresh "j" (by decide)]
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
    · unfold certificateAt
      exact (Option.some_get _).symm
  · apply Bounds.loop_exact
    intro k
    exact ShorCell.unit_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem preserves_suffix_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) (hj : "j" ∉ site.freeVars []) (env : VarEnv)
    {src : Circ} {target : QParamPPMAST}
    (suffix : CertifiedPacket.Certificate (ShorLocalCallees.context dim D R M) 52 160
      (certificateAt dim D R M cmap off site record hb hk hw hs hr hj).packet.after
      (certificateAt dim D R M cmap off site record hb hk hw hs hr hj).packet.records
      off src target) :
    (CertifiedPacket.seq
      (certificateAt dim D R M cmap off site record hb hk hw hs hr hj)
      suffix).packet.bounds env = suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds dim D R M cmap off site record hb hk hw hs hr hj env)

#verify_clean unit_bounds
#verify_clean preserves_suffix_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
