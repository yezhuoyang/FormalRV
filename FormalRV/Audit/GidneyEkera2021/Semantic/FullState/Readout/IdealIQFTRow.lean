import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTBitSpec
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.IdealIQFTReadRow

/-!
# GE2021's `gIdealIQFT` row from its read rows

This module parses the `gIdealIQFT` gadget of `GE2021.prog` (`newIQFT`) and proves its row from its
`gIdealIQFTRead` rows: `gIdealIQFT(expWire, nE, nA)` runs one `gIdealIQFTRead(1, expWire, p, nA)`
per exponent bit `p < nE`. The text layer is `IQFTBit` and the fold is `IQFT.iqft_fold_of_facts`
at `w = 1`; the results are `iqft_parsedCall`, `iqft_req` and `iqft_rowAction`.
-/

set_option autoImplicit false

/-! ## GE2021's `gIdealIQFT` row, from its `gIdealIQFTRead` rows

`gIdealIQFT(expWire, nE, nA)` runs one `gIdealIQFTRead(1, expWire, p, nA)` per exponent bit
`p < nE`. The text layer is `IQFTBit`; the fold is `IQFT.iqft_fold_of_facts` at `w = 1`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (IQRParamsAt)
open FormalRV.Audit.SharedGadgets.IQFT (iqftState iqft_fold_of_facts)
open FormalRV.Audit.SharedGadgets.IQFTBit (IQFTParS iqftQkS iqfs_decode iqfs_encode iqfs_amp
  iqfs_block iqfs_rowAct)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newIQFT from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gIdealIQFT"

theorem newIQFT_binders : newIQFT.binders = [("α", none)] := rfl
theorem newIQFT_assumes : newIQFT.assumes = some { ket := fullKet (.var "z") } := rfl
theorem newIQFT_ensures : newIQFT.ensures = some { ket := iqftQkS } := rfl

theorem newIQFT_facts {fu : Nat} {cc : Ctx} {E nE nA dim : Nat} (h : IQFTParS cc E nE nA)
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (hr : SProp'.holds newDefs fu cc newIQFT.requires) :
    0 < nA ∧ nA < nE ∧ nE - nA ≤ nA ∧ E + nE ≤ dim := by
  obtain ⟨c1, c2, c3, c4⟩ := hr
  exact iqfs_decode h hd c1 c2 c3 c4

/-- **`gIdealIQFT` from its `gIdealIQFTRead` rows**, one per exponent bit. -/
theorem iqft_parsedCall (F G dim E nE nA : Nat) (c : Ctx) (h : IQFTParS c E nE nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 8) env
        (Circ.call "gIdealIQFT" [GExpr.lit E, GExpr.lit nE, GExpr.lit nA]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newIQFT newDefs (F + 3) c dim C := by
  let penv := fun p ↦ ("p", 0 + p) :: ("expWire", E) :: ("nE", nE) :: ("nA", nA) :: env
  let rc := fun p ↦ bindCtx c [("dim", dim), ("wExp", 1), ("expWire", E), ("m", 0 + p),
    ("nA", nA)]
  have hrc : ∀ p, IQRParamsAt (rc p) 1 E (0 + p) nA := fun p ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rc, bindCtx, Ctx.lookupVar]
  have hrd : ∀ p, (rc p).lookupVar "dim" = (dim : ℂ) := fun p ↦ by
    simp [rc, bindCtx, Ctx.lookupVar]
  have hcall := fun p ↦ iqr_parsedCall F G dim 1 E (0 + p) nA (rc p) (hrc p) (hrd p) aenv
    (penv p) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range nE).foldl (fun acc p ↦ Com.useq acc (Cm p)) Com.cskip, ?_, ?_⟩
  · have hel : elabAt geGadgets aenv (G + 8) env
          (Circ.call "gIdealIQFT" [GExpr.lit E, GExpr.lit nE, GExpr.lit nA] MapExpr.idM)
        = unrollAsc (fun p ↦ elabAt geGadgets aenv (G + 6) (penv p)
            (Circ.call "gIdealIQFTRead" [GExpr.lit 1, GExpr.lit E, GExpr.lit (0 + p),
              GExpr.lit nA] MapExpr.idM)) (nE - 0) := rfl
    rw [hel, Nat.sub_zero]
    exact toBaseCom_unrollAsc aenv dim venv 0 _ Cm hlow nE
  · refine iqfs_block ge_iqr_lk newIQFT newIQFT_binders newIQFT_assumes newIQFT_ensures F dim E
      nE nA c h hd (fun a hr ↦ newIQFT_facts (iqfs_amp h a) hd hr) _
      (fun h1 h2 h3 h4 ↦ iqft_fold_of_facts Cm Nat.one_pos (Nat.mod_one nA)
        (by rw [Nat.mul_one]; exact h2) (by rw [Nat.mul_one]; exact h3)
        (by rw [Nat.mul_one]; exact h4) (fun p hp ↦ ?_))
    have hr := iqr_rowAction F dim 1 E (0 + p) nA (rc p) (hrc p) (hrd p) h1 Nat.one_pos
      (by omega) (Cm p) (hrow p)
    rwa [Nat.zero_add] at hr

/-- the requires, from the layout facts -/
theorem iqft_req (fu : Nat) (cc : Ctx) {E nE nA dim : Nat} (h : IQFTParS cc E nE nA)
    (hd : cc.lookupVar "dim" = (dim : ℂ)) (h1 : 0 < nA) (h2 : nA < nE) (h3 : nE - nA ≤ nA)
    (h4 : E + nE ≤ dim) :
    SProp'.holds newDefs fu cc newIQFT.requires :=
  iqfs_encode h hd h1 h2 h3 h4

/-- the `gIdealIQFT` row's pair action, read from the row alone -/
theorem iqft_rowAction (F dim E nE nA : Nat) (c : Ctx) (h : IQFTParS c E nE nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (h1 : 0 < nA) (h2 : nA < nE) (h3 : nE - nA ≤ nA)
    (h4 : E + nE ≤ dim) (C : BaseCom dim) (hrow : Block newIQFT newDefs (F + 3) c dim C) :
    PairAction C id (iqftState dim E 1 nA nE) :=
  iqfs_rowAct ge_iqr_lk newIQFT newIQFT_binders newIQFT_assumes newIQFT_ensures F dim E nE nA c
    h hd h2 (fun a ↦ iqft_req (F + 3) _ (iqfs_amp h a) hd h1 h2 h3 h4) C hrow

#verify_clean iqft_parsedCall
#verify_clean iqft_req
#verify_clean iqft_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
