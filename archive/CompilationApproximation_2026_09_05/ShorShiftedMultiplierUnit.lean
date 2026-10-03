import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularUnit

/-! Both directions of the retained modular multiplier have unit bounds at arbitrary entries.
The actual loop certificate composes the modular-adder bounds without expanding its body. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore
open ShorShiftedMultiplierLayout

namespace ShorShiftedMultiplierLoop
attribute [local irreducible] ShorShiftedModularComposition.called certificateAt

theorem unit_bounds (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars [])
    (hy : loopLayoutOK "w" (.lit 0) site sitePitch = true)
    (hb : "b" ∉ (insideSite site).freeVars [])
    (hk : "k" ∉ (insideSite site).freeVars []) (env : VarEnv) :
    (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk).packet.bounds
      env = Bounds.exact := by
  let rin := insideRecord dim D R M record
  let c := ShorShiftedModularComposition.called value modulus dim D R M cmap
    off (insideSite site) rin hv hn hb hk
  trans Bounds.loop (fun k ↦ c.packet.bounds (("w", 0 + k) :: env))
    ((GExpr.var "bits").eval env [] - 0)
  · refine CertifiedPacket.deriveLoop_bounds
      (ctx := ShorLocalCallees.context dim D R M) (sf := 37) (tf := 146)
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      false "w" (.lit 0) (.var "bits") (count value modulus dim D R M hv hn)
      (child value modulus dim D R M off hv hn) sitePitch footprint hy c ?_ ?_ ?_
      (certificateAt value modulus dim D R M cmap off site record hv hn hy hb hk) ?_ env
    · change child value modulus dim D R M off hv hn
        ⟨insideSite site, []⟩ ⟨rin, cmap⟩ = some c
      unfold child
      simp only [dif_pos hb, dif_pos hk]
      rfl
    · exact ShorShiftedModularComposition.width_formula value modulus dim D R M cmap
        off (insideSite site) rin hv hn hb hk
    · change (FormalRV.QParam.ExprBounds.upperBound "w" (.var "bits") c.width).isSome = true
      rw [ShorShiftedModularComposition.width_formula]
      have h := ShorShiftedModularComposition.bounded_width dim D R M
      simpa only [ShorShiftedModularComposition.counted,
        ShorShiftedModularComposition.width_formula] using h
    · unfold certificateAt
      exact (Option.some_get _).symm
  · apply Bounds.loop_exact
    intro k
    exact ShorShiftedModularComposition.unit_bounds value modulus dim D R M cmap
      off (insideSite site) rin hv hn hb hk _

#verify_clean unit_bounds
end ShorShiftedMultiplierLoop

namespace ShorShiftedMultiplierCall
open ShorShiftedMultiplierSyntax
attribute [local irreducible] ShorShiftedMultiplierLoop.certificateAt

theorem unit_bounds (inverse : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) (env : VarEnv) :
    (called inverse dim D R M cmap off site record hb hk hw).packet.bounds env =
      Bounds.exact := by
  rw [called, CertifiedPacket.callWithEntryBodies_bounds]
  exact ShorShiftedMultiplierLoop.unit_bounds (value inverse) (.var "N") dim D R M cmap
    off site record (value_fresh inverse) (by decide) (loop_hygiene site hw)
    (inside_site_fresh "b" site (by decide) (by decide) hb)
    (inside_site_fresh "k" site (by decide) (by decide) hk) env

attribute [local irreducible] called

theorem preserves_suffix_bounds (inverse : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) (env : VarEnv)
    {src : Circ} {target : QParamPPMAST}
    (suffix : CertifiedPacket.Certificate (ShorLocalCallees.context dim D R M) 39 148
      (called inverse dim D R M cmap off site record hb hk hw).packet.after
      (called inverse dim D R M cmap off site record hb hk hw).packet.records off src target) :
    (CertifiedPacket.seq (called inverse dim D R M cmap off site record hb hk hw)
      suffix).packet.bounds env = suffix.packet.bounds env :=
  CertifiedPacket.seq_unit_prefix_bounds _ _ env
    (unit_bounds inverse dim D R M cmap off site record hb hk hw env)

#verify_clean unit_bounds
#verify_clean preserves_suffix_bounds
end ShorShiftedMultiplierCall
end FormalRV.Audit.CompilationApproximation_2026_09_05
