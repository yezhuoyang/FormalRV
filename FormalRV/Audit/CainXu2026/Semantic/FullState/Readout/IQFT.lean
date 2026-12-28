import FormalRV.Audit.CainXu2026.Semantic.FullState.Preparation.Coset
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTBitSpec
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.IdealIQFTRead

/-!
# Cain–Xu `cxIQFTRead` and `cxIQFT` rows

This module proves Cain–Xu's readout rows. `cxIQR_parsedCall` gives `cxIQFTRead` under its
full-state row as an instance of the generic read row (`cx_iqr_lk`, `cxIQRDef`). `cxIQFT_parsedCall`
proves `cxIQFT` from its `cxIQFTRead` rows, one per exponent bit, with the parsed spec's fields
(`sIQFT_binders`, `sIQFT_assumes`, `sIQFT_ensures`, `sIQFT_facts`) and the lowering `cxIQFT_lower`
to the per-bit inverse-QFT command.
-/

set_option autoImplicit false

/-! ## CainXu2026's `cxIQFTRead` row, an instance of the generic read row -/

namespace FormalRV.Audit.CainXu2026.IQFT

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.SemanticProof (iqrCom iqrFloor iqrDepth IQRParamsAt)
open FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def sIQR from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxIQFTRead"

theorem cx_iqr_lk : SharedGadgets.IQFT.IQRLk FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def cxIQRDef : GadgetDef :=
  (GadgetEnv.find FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets "cxIQFTRead").getD
    ⟨"", [], .skip, ""⟩

/-- **`cxIQFTRead` under its full-state row.** -/
theorem cxIQR_parsedCall (F G dim w E m nA : Nat) (c : Ctx) (h : IQRParamsAt c w E m nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (aenv : ArrEnv) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets aenv (G + 6) env
        (Circ.call "cxIQFTRead" [GExpr.lit w, GExpr.lit E, GExpr.lit m, GExpr.lit nA]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sIQR FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c dim C :=
  ⟨_, GidneyEkera2021.IQFT.iqr_lower_gen _ "cxIQFTRead" cxIQRDef rfl rfl rfl rfl dim w E m nA G venv
    env,
    SharedGadgets.IQFT.iqr_block cx_iqr_lk sIQR rfl rfl rfl rfl F dim w E m nA c h hd⟩

#verify_clean cxIQR_parsedCall

end FormalRV.Audit.CainXu2026.IQFT

/-! ## `cxIQFT` from its `cxIQFTRead` rows

`cxIQFT(wExp, expWire, nE, nA, …)` runs one `cxIQFTRead(1, expWire, p, nA)` per exponent bit
`p < nE`. Its ensures is GE2021's per-bit text (`IQFTBit`); the fold is `iqft_fold_of_facts` at
`w = 1`. -/

namespace FormalRV.Audit.CainXu2026.IQFT

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (IQRParamsAt)
open FormalRV.Audit.SharedGadgets.IQFTBit (IQFTParS iqftQkS iqfs_decode iqfs_amp iqfs_block)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def sIQFT from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxIQFT"

theorem sIQFT_binders : sIQFT.binders = [("α", none)] := rfl
theorem sIQFT_assumes : sIQFT.assumes = some { ket := fullKet (.var "z") } := rfl
theorem sIQFT_ensures : sIQFT.ensures = some { ket := iqftQkS } := rfl

theorem sIQFT_facts {fu : Nat} {cc : Ctx} {E nE nA dim : Nat} (h : IQFTParS cc E nE nA)
    (hd : cc.lookupVar "dim" = (dim : ℂ))
    (hr : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc sIQFT.requires) :
    0 < nA ∧ nA < nE ∧ nE - nA ≤ nA ∧ E + nE ≤ dim := by
  obtain ⟨c1, c2, c3, _, _, _, _, _, _, c10⟩ := hr
  exact iqfs_decode h hd c1 c2 c3 c10

def callIQFT (w E nE nA bits gSep L wMul nWM anz addrZ : Nat) : Circ :=
  Circ.call "cxIQFT" [GExpr.lit w, GExpr.lit E, GExpr.lit nE, GExpr.lit nA, GExpr.lit bits,
    GExpr.lit gSep, GExpr.lit L, GExpr.lit wMul, GExpr.lit nWM, GExpr.lit anz, GExpr.lit addrZ]
    MapExpr.idM

/-- **`cxIQFT` from its `cxIQFTRead` rows**, one per exponent bit. -/
theorem cxIQFT_parsedCall (F G dim w E nE nA bits gSep L wMul nWM anz addrZ : Nat) (c : Ctx)
    (h : IQFTParS c E nE nA) (hd : c.lookupVar "dim" = (dim : ℂ)) (aenv : ArrEnv)
    (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 8) env
        (callIQFT w E nE nA bits gSep L wMul nWM anz addrZ)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sIQFT FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c dim C := by
  let penv := fun p ↦ ("p", 0 + p) :: ("wExp", w) :: ("expWire", E) :: ("nE", nE)
    :: ("nA", nA) :: ("bits", bits) :: ("gSep", gSep) :: ("pieceLen", L) :: ("wMul", wMul)
    :: ("numWinMul", nWM) :: ("anzBase", anz) :: ("addrZone", addrZ) :: env
  let rc := fun p ↦ bindCtx c [("dim", dim), ("wExp", 1), ("expWire", E), ("m", 0 + p),
    ("nA", nA)]
  have hrc : ∀ p, IQRParamsAt (rc p) 1 E (0 + p) nA := fun p ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rc, bindCtx, Ctx.lookupVar]
  have hrd : ∀ p, (rc p).lookupVar "dim" = (dim : ℂ) := fun p ↦ by
    simp [rc, bindCtx, Ctx.lookupVar]
  have hcall := fun p ↦ cxIQR_parsedCall F G dim 1 E (0 + p) nA (rc p) (hrc p) (hrd p) aenv
    (penv p) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range nE).foldl (fun acc p ↦ Com.useq acc (Cm p)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt cxGadgets aenv (G + 8) env
          (callIQFT w E nE nA bits gSep L wMul nWM anz addrZ)
        = unrollAsc (fun p ↦ elabAt cxGadgets aenv (G + 6) (penv p)
            (Circ.call "cxIQFTRead" [GExpr.lit 1, GExpr.lit E, GExpr.lit (0 + p), GExpr.lit nA]
              MapExpr.idM)) (nE - 0) := rfl
    rw [hel, Nat.sub_zero]
    exact toBaseCom_unrollAsc aenv dim venv 0 _ Cm hlow nE
  · refine iqfs_block cx_iqr_lk sIQFT sIQFT_binders sIQFT_assumes sIQFT_ensures F dim E nE nA
      c h hd (fun a hr ↦ sIQFT_facts (iqfs_amp h a) hd hr) _
      (fun h1 h2 h3 h4 ↦ SharedGadgets.IQFT.iqft_fold_of_facts Cm Nat.one_pos (Nat.mod_one nA)
        (by rw [Nat.mul_one]; exact h2) (by rw [Nat.mul_one]; exact h3)
        (by rw [Nat.mul_one]; exact h4) (fun p hp ↦ ?_))
    have hr := SharedGadgets.IQFT.iqr_rowAction cx_iqr_lk sIQR rfl rfl rfl rfl F dim 1 E (0 + p) nA
        (rc p)
      (hrc p) (hrd p) h1 Nat.one_pos (by omega) (Cm p) (hrow p)
    rwa [Nat.zero_add] at hr

/-- the parsed `cxIQFT` call lowers to the per-bit inverse-QFT command; read `p` is
`cxIQFTRead`'s own lowering -/
theorem cxIQFT_lower (G dim w E nE nA bits gSep L wMul nWM anz addrZ : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) :
    (elabAt cxGadgets aenv (G + 8) env
      (callIQFT w E nE nA bits gSep L wMul nWM anz addrZ)).toBaseCom aenv dim venv 0 =
      some (FormalRV.Audit.SharedGadgets.SemanticProof.giqftCom dim 1 E nE nA) := by
  have hel : elabAt cxGadgets aenv (G + 8) env (callIQFT w E nE nA bits gSep L wMul nWM anz addrZ)
      = unrollAsc (fun p ↦ elabAt cxGadgets aenv (G + 6)
          (("p", 0 + p) :: ("wExp", w) :: ("expWire", E) :: ("nE", nE) :: ("nA", nA)
            :: ("bits", bits) :: ("gSep", gSep) :: ("pieceLen", L) :: ("wMul", wMul)
            :: ("numWinMul", nWM) :: ("anzBase", anz) :: ("addrZone", addrZ) :: env)
          (Circ.call "cxIQFTRead" [GExpr.lit 1, GExpr.lit E, GExpr.lit (0 + p), GExpr.lit nA]
            MapExpr.idM)) (nE - 0) := rfl
  rw [hel]
  simp only [Nat.sub_zero, Nat.zero_add]
  exact toBaseCom_unrollAsc aenv dim venv 0 _
    (fun p ↦ FormalRV.Audit.SharedGadgets.SemanticProof.iqrCom dim
      (E + FormalRV.Audit.SharedGadgets.SemanticProof.iqrFloor 1 p nA)
      (FormalRV.Audit.SharedGadgets.SemanticProof.iqrDepth 1 p nA) 1)
    (fun p ↦ GidneyEkera2021.IQFT.iqr_lower_gen _ "cxIQFTRead" cxIQRDef rfl rfl rfl rfl dim 1 E p nA
      G venv _) nE

#verify_clean cxIQFT_parsedCall
#verify_clean cxIQFT_lower

end FormalRV.Audit.CainXu2026.IQFT
