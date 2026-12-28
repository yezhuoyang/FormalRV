import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.IdealIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Maj

/-!
# GE2021's `gIdealIQFTRead` row as an instance of the generic read row

This module parses the `gIdealIQFTRead` gadget of `GE2021.prog` (`newIQR`) and instantiates the
generic `IQFT` read row on it: everything about the circuit and the columns comes from `IQFT`.
The results are `iqr_parsedCall`, the parsed call under its full-state row, and `iqr_rowAction`.
-/

set_option autoImplicit false

/-! ## GE2021's `gIdealIQFTRead` row, an instance of the generic read row

The spec is the full-state text in GE2021's source. Everything about the circuit and the columns
comes from `IQFT`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (iqrCom iqrFloor iqrDepth IQRParamsAt)
open FormalRV.Audit.SharedGadgets.IQFT (IQRLk iqrQk iqrReq iqrOut)
open FormalRV.Audit.GidneyEkera2021.IQFT (geIQRDef ge_iqr_find)
open FormalRV.Audit.Shared.WordContract

qparmspec_def newIQR from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gIdealIQFTRead"

theorem ge_iqr_lk : IQRLk newDefs := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem newIQR_binders : newIQR.binders = [("α", none)] := rfl
theorem newIQR_assumes : newIQR.assumes = some { ket := fullKet (.var "z") } := rfl
theorem newIQR_ensures : newIQR.ensures = some { ket := iqrQk } := rfl
theorem newIQR_requires : newIQR.requires = iqrReq := rfl

/-- **`gIdealIQFTRead` under its full-state row.** -/
theorem iqr_parsedCall (F G dim w E m nA : Nat) (c : Ctx) (h : IQRParamsAt c w E m nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 6) env
        (Circ.call "gIdealIQFTRead" [GExpr.lit w, GExpr.lit E, GExpr.lit m, GExpr.lit nA]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newIQR newDefs (F + 4) c dim C :=
  ⟨_, IQFT.iqr_lower_gen geGadgets "gIdealIQFTRead" geIQRDef ge_iqr_find rfl rfl rfl dim w E
      m nA G venv env,
    IQFT.iqr_block ge_iqr_lk newIQR newIQR_binders newIQR_assumes newIQR_ensures
      newIQR_requires F dim w E m nA c h hd⟩

/-- the `gIdealIQFTRead` row's action, read from the row alone -/
theorem iqr_rowAction (F dim w E m nA : Nat) (c : Ctx) (h : IQRParamsAt c w E m nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hnA : 0 < nA) (hw : 0 < w)
    (hdim : E + (m + 1) * w ≤ dim) (C : BaseCom dim)
    (hrow : Block newIQR newDefs (F + 4) c dim C) :
    PairAction C id (iqrOut dim E m w nA) :=
  IQFT.iqr_rowAction ge_iqr_lk newIQR newIQR_binders newIQR_assumes newIQR_ensures
    newIQR_requires F dim w E m nA c h hd hnA hw hdim C hrow

#verify_clean iqr_parsedCall
#verify_clean iqr_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
