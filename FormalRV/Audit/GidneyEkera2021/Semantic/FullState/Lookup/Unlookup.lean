import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupChain
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseup

/-!
# `ge2021Unlookup` lowered to its five calls

This module parses the `ge2021Unlookup` gadget of `GE2021.prog` (`newUNL`) and proves that its
parsed call is its five parsed calls in sequence (`unl_lower`). Two power products fill the bands
with the address halves' products, the phase-up clears the looked-up bits (whose parities the packed
table makes equal to the masked phases), and two releases clear the bands; each call is used only
through its row.
-/

set_option autoImplicit false

/-! ## `ge2021Unlookup` from its five calls' rows

Two power products fill the bands with the address halves' products; the phase-up clears the
looked-up bits, whose parities the packed table makes equal to the masked phases; two releases
clear the bands. Each call is used only through its row. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets upp_defines)
open FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newUNL from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "ge2021Unlookup"

/-- the parsed call is the five parsed calls in sequence -/
theorem unl_lower (dim W pb ps sl ss w ab pl ph tOff cb fuel : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (C1 C2 C3 C4 C5 : BaseCom dim)
    (h1 : (elabAt geGadgets aenv (fuel + 14) env (Circ.call "powerProduct"
      [GExpr.lit (w / 2), GExpr.lit ab, GExpr.lit pl] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some C1)
    (h2 : (elabAt geGadgets aenv (fuel + 13) env (Circ.call "powerProduct"
      [GExpr.lit (w - w / 2), GExpr.lit (ab + w / 2), GExpr.lit ph] MapExpr.idM)).toBaseCom aenv
        dim venv 0 = some C2)
    (h3 : (elabAt geGadgets aenv (fuel + 12) env (Circ.call "ge2021UnlookPhaseup"
      [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit (w / 2),
        GExpr.lit (w - w / 2), GExpr.lit pl, GExpr.lit ph, GExpr.lit tOff, GExpr.lit cb]
      MapExpr.idM)).toBaseCom aenv dim venv 0 = some C3)
    (h4 : (elabAt geGadgets aenv (fuel + 11) env (Circ.call "powerProductRelease"
      [GExpr.lit (w / 2), GExpr.lit ab, GExpr.lit pl, GExpr.lit (cb + W)]
      MapExpr.idM)).toBaseCom aenv dim venv 0 = some C4)
    (h5 : (elabAt geGadgets aenv (fuel + 11) env (Circ.call "powerProductRelease"
      [GExpr.lit (w - w / 2), GExpr.lit (ab + w / 2), GExpr.lit ph,
        GExpr.lit (cb + W + SharedGadgets.FullState.pprM (w / 2))] MapExpr.idM)).toBaseCom aenv dim
          venv 0 = some C5) :
    (elabAt geGadgets aenv (fuel + 16) env
      (Circ.call "ge2021Unlookup"
        [.lit W, .lit pb, .lit ps, .lit sl, .lit ss, .lit w, .lit ab,
          .lit pl, .lit ph, .lit tOff, .lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5)))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ :=
    FormalRV.Audit.GidneyEkera2021.ResourceProof.ge2021Unlookup_defines
  obtain ⟨dp, hpp, _, _⟩ := FormalRV.Audit.GidneyEkera2021.ResourceProof.powerProduct_defines
  obtain ⟨dr, hpr, _, _⟩ :=
    FormalRV.Audit.GidneyEkera2021.ResourceProof.powerProductRelease_defines
  obtain ⟨du, hup, _, _⟩ := upp_defines
  rw [← geGadgets_same] at hfind hpp hpr
  have hsub : d.body.substE (d.params.zip
      ([GExpr.lit W, .lit pb, .lit ps, .lit sl, .lit ss, .lit w, .lit ab,
        .lit pl, .lit ph, .lit tOff, .lit cb].map (fun e => GExpr.lit (e.eval env aenv)))) =
      FormalRV.Audit.GidneyEkera2021.ResourceProof.unlookBody (.lit W) (.lit pb) (.lit ps)
        (.lit sl) (.lit ss) (.lit w) (.lit ab) (.lit pl) (.lit ph) (.lit tOff) (.lit cb) := by
    rw [hparams, hbody]; rfl
  rw [show fuel + 16 = fuel + 15 + 1 from rfl,
    FormalRV.QParam.elab_call_idM geGadgets aenv (fuel + 15) env hfind _ rfl, hsub]
  unfold FormalRV.Audit.GidneyEkera2021.ResourceProof.unlookBody
  rw [show fuel + 15 = fuel + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
    show fuel + 14 = fuel + 13 + 1 from rfl, FormalRV.QParam.elab_seq,
    show fuel + 13 = fuel + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
    show fuel + 12 = fuel + 11 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_
      (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_)))
  · rw [call_lit_bridge hpp (fuel + 13) aenv env _ _ rfl]; exact h1
  · rw [call_lit_bridge hpp (fuel + 12) aenv env _ _ rfl]; exact h2
  · rw [call_lit_bridge hup (fuel + 11) aenv env _ _ rfl]; exact h3
  · rw [show fuel + 11 = fuel + 10 + 1 from rfl, call_lit_bridge hpr (fuel + 10) aenv env _ _ rfl]
    exact h4
  · rw [show fuel + 11 = fuel + 10 + 1 from rfl, call_lit_bridge hpr (fuel + 10) aenv env _ _ rfl]
    exact h5

#verify_clean unl_lower

end FormalRV.Audit.GidneyEkera2021.FullState
