import FormalRV.Descent.Passes.P2b.P2b
import FormalRV.Descent.Passes.SynthWitness

/-!
# P2b in front of the chain's endpoint

`ground_endpoint_truncate` is a statement about a source unit the chain compiles.  After P2b that
unit is the control-eliminated one, so composing gives: an artifact pinned by `compileWithCtrl`
means the control-eliminated unit — its library with the `!ctl!` twins, its program with the
copies — at every parameter point where that unit is admitted.

The step from the control-eliminated unit back to the unit as written (`ctrl q: b`) is P2b's own
semantic contract.  It is not proved here and is not in `ctrlElim_iff`, which is syntactic.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2b

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Descent.CtrlGadget
open FormalRV.Descent.Passes

/-- **The endpoint, behind P2b.**  If `(P6 ∘ P5 ∘ P4 ∘ P3) ∘ P2b` of a unit is `(G, P)`, then
`G` and `P` are the printed forms of a compiled library and body of the control-eliminated unit
`u'`, and at every layout and parameter point where `u'` is closed, shift-free and admitted, the
artifact's channel is an observable capsule for the channel of `u'`'s program, within the
truncation budget. -/
theorem endpoint_after_ctrl {slots : SlotTable} {anc : GExpr} {u : SrcUnit}
    {G : List PPMGadget} {P : QParamPPMAST} (h : compileWithCtrl slots anc u = some (G, P)) :
    ∃ (u' : SrcUnit) (L : PPMGadgetEnv) (T : QParamPPMAST),
      CtrlElimUnit slots anc u u' ∧ G = printedLib L ∧ P = printed T ∧
      ∀ (ae : ArrEnv) (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (n : Nat),
        GadgetsOK u'.1 → rawShiftFree u'.2 = true → (∀ d ∈ u'.1, rawShiftFree d.body = true) →
        D ≤ ab → ab + Bmax ≤ mb → mb + Rmax ≤ ma → ma < dim →
        (∀ R, dict u'.2 = some R →
          AdmitL (AdmitCall u'.1 (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) →
        Endpoint u'.1 Synthesis.truncate (truncEps ae) L ae dim D Bmax Rmax ab mb ma env
        u'.2 T := by
  obtain ⟨u', hu, hG, hT⟩ := compileWithCtrl_spec h
  rw [compileGadgets_raw] at hG
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨T, hT', hTp⟩ := Option.map_eq_some_iff.mp hT
  refine ⟨u', L, T, hu, hLp.symm, hTp.symm, ?_⟩
  intro ae dim D Bmax Rmax ab mb ma env n hgs hsh hshl hD hA hR hM hadm
  exact ground_endpoint_truncate u'.1 L ae dim D Bmax Rmax ab mb ma env u'.2 T hgs
    (libCompiled_raw u'.1 L hL hshl) hT' hsh hD hA hR hM n hadm

#verify_clean endpoint_after_ctrl

end FormalRV.Descent.Passes.P2b
