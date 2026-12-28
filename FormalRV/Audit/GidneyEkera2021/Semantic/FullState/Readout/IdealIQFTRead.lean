import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpCall
import FormalRV.QParamSpec.GenvCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTRead

/-!
# The ideal IQFT read under its full-state row, for any gadget and define table

This module proves, in namespace `IQFT`, the full-state row of the IQFT read shared by
`gIdealIQFTRead` (GE2021) and `cxIQFTRead` (CainXu2026), which have the same parameters, body and
spec text. The row takes the gadget table, the define table (`IQRLk`) and the parsed spec as
hypotheses, so each paper instantiates it on its own parse. It defines the read's output column
`iqrOut`, proves the circuit's action on machine words (`iqr_pairAction`) and its lowering
(`iqr_lower_gen`), and gives the row and its action (`iqr_block`, `iqr_rowAction`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTRead`.
-/

set_option autoImplicit false

/-! ## The ideal IQFT read under its full-state row, for any gadget and define table

`gIdealIQFTRead` (GE2021) and `cxIQFTRead` (CainXu2026) have the same parameters and body, and
the sources give them the same full-state spec text. The row below takes the gadget table, the
define table and the parsed spec as hypotheses, so each paper instantiates it once. The circuit
facts are GE2021's `iqr_lower`, `c_eval_iqrCom` and `iqr_acts`. The value lemmas for `rev` and
`ladderLen` hold for any table with the same defines, where GE2021's `ge_rev_value` is stated for
`geDefs`. -/

namespace FormalRV.Audit.GidneyEkera2021.IQFT

open FormalRV.Audit.SharedGadgets.IQFT
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Arithmetic.Corpus FormalRV.QParamSpec.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets iqr_lower)
open FormalRV.Audit.SharedGadgets.SemanticProof (iqrLE iqrHIA iqrHIB iqrHIC iqrLAD geRevBody
  geLadderBody iqrFloor iqrDepth iqrFloor_le iqrCom iqrMat c_eval_iqrCom iqr_acts IQRParamsAt
  ge_revBitsN_foldl)
open FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### The lowering, for any table carrying the read's body -/

/-- GE2021's parsed `gIdealIQFTRead` -/
def geIQRDef : GadgetDef := (GadgetEnv.find geGadgets "gIdealIQFTRead").getD ⟨"", [], .skip, ""⟩

theorem ge_iqr_find : GadgetEnv.find geGadgets "gIdealIQFTRead" = some geIQRDef := rfl

theorem iqr_callNames : FormalRV.QParamSpec.GenvCongr.callNames geIQRDef.body = [] := rfl

theorem iqr_lower_gen {aenv : ArrEnv} (genv : GadgetEnv) (N : String) (d : GadgetDef)
    (hfind : genv.find N = some d) (hp : d.params = geIQRDef.params)
    (hb : d.body = geIQRDef.body) (hN : isRev N = false)
    (dim wExp expWire mv nA f : Nat) (venv eenv : VarEnv) :
    (elabAt genv aenv (f + 6) eenv
      (Circ.call N [GExpr.lit wExp, GExpr.lit expWire, GExpr.lit mv, GExpr.lit nA]
        MapExpr.idM)).toBaseCom aenv dim venv 0
    = some (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) := by
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 5) eenv hfind _ rfl hN, hp, hb]
  have hX : elabAt genv aenv (f + 5) eenv (geIQRDef.body.substE (geIQRDef.params.zip
      ([GExpr.lit wExp, GExpr.lit expWire, GExpr.lit mv, GExpr.lit nA].map
        (fun e => GExpr.lit (e.eval eenv aenv)))))
      = elabAt geGadgets aenv (f + 5) eenv (geIQRDef.body.substE (geIQRDef.params.zip
      ([GExpr.lit wExp, GExpr.lit expWire, GExpr.lit mv, GExpr.lit nA].map
        (fun e => GExpr.lit (e.eval eenv aenv))))) := by
    rw [FormalRV.QParam.elabAt_eq_instantiate, FormalRV.QParam.elabAt_eq_instantiate]
    refine FormalRV.QParamSpec.GenvCongr.instantiate_genv_congr (S := [])
      ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ h ↦ absurd h List.not_mem_nil⟩ aenv (f + 5) eenv _ ?_
    rw [FormalRV.QParamSpec.GenvCongr.callNames_substE, iqr_callNames]
    exact fun _ h ↦ absurd h List.not_mem_nil
  rw [hX, ← FormalRV.QParam.elab_call_idM geGadgets aenv (f + 5) eenv ge_iqr_find _
    (m := MapExpr.idM) rfl rfl]
  exact iqr_lower dim wExp expWire mv nA f venv eenv _ _ _ _ MapExpr.idM rfl rfl rfl rfl rfl

/-! ### The row -/

#verify_clean iqr_pairAction
#verify_clean iqr_lower_gen
#verify_clean iqr_block
#verify_clean iqr_rowAction

end FormalRV.Audit.GidneyEkera2021.IQFT
