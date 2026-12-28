import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.UmaChain

/-!
# Full-state row of `relocAdder` from its two chain rows

This module parses the `relocAdder` gadget of `GE2021.prog` and proves its row from its two callees'
rows only. `adder_parsedCall` uses each half through its parsed call theorem (`chain_parsedCall` for
the MAJ chain, `uchain_parsedCall` for the reverse UMA chain); the MAJ row's output word is the UMA
row's input word, so the rows compose as stated. `adder_rowAction` is the composite's action.
-/

set_option autoImplicit false

/-! ## `relocAdder` from its two callees' rows only -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newAdder from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "relocAdder"

theorem adder_binders : newAdder.binders = [("α", none)] := rfl
theorem adder_assumes : newAdder.assumes = some { ket := fullKet chainP } := rfl
theorem adder_ensures : newAdder.ensures = some { ket := fullKet addQ } := rfl
theorem adder_requires : newAdder.requires = newChain.requires := rfl

/-- **`relocAdder` from the two chain rows.** Each half is used only through its parsed call
theorem; the MAJ row's output word is the UMA row's input word, so the rows compose as stated. -/
theorem adder_parsedCall (F dim n accBase addBase : Nat) (c : Ctx)
    (hc : SharedGadgets.FullState.ChainCtx c dim n accBase addBase) (aenv : ArrEnv)
      (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newAdder newDefs (F + 8) c dim C := by
  obtain ⟨C₁, hlow₁, hrow₁⟩ := chain_parsedCall F dim n accBase addBase c hc aenv env venv
  obtain ⟨C₂, hlow₂, hrow₂⟩ := uchain_parsedCall F dim n accBase addBase c hc aenv env venv
  refine ⟨Com.useq C₁ C₂, ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 7) env
            (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt geGadgets aenv (F + 7) env
            (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM)) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hlow₁ hlow₂
  · apply block_of_pairAction newAdder newDefs (F + 8) dim c _ chainP addQ
      (fun z ↦ setRegN z (addBase + n) 1 0)
      (fun z ↦ addN n accBase addBase (setRegN z (addBase + n) 1 0))
      adder_binders adder_assumes adder_ensures hc.dim
    · intro g z
      exact chainP_value (F + 7) _ (hc.word g z) z (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
    · intro g z
      exact addQ_value F _ (hc.word g z) z (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
    · intro g hreq
      rw [adder_requires] at hreq
      have L := chain_layout _ _ (hc.amp g) hreq
      have hreqs : ∀ a, SProp'.holds newDefs (F + 8) (ampCtx c a) newChain.requires :=
        fun a ↦ chain_requires_of _ _ (hc.amp a) L
      have h₁ := pairAction_of_block newChain newDefs (F + 8) dim c C₁ chainP chainQ
        (fun z ↦ setRegN z (addBase + n) 1 0)
        (fun z ↦ chainN n accBase addBase (setRegN z (addBase + n) 1 0))
        chain_binders chain_assumes chain_ensures hc.dim
        (fun g z ↦ chainP_value (F + 7) _ (hc.word g z) z
          (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar]))
        (fun g z ↦ chainQ_value F _ (hc.word g z) z
          (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar]))
        hreqs hrow₁
      have h₂ := pairAction_of_block newUmaChain newDefs (F + 8) dim c C₂ chainQ addQ
        (fun z ↦ chainN n accBase addBase (setRegN z (addBase + n) 1 0))
        (fun z ↦ addN n accBase addBase (setRegN z (addBase + n) 1 0))
        uchain_binders uchain_assumes uchain_ensures hc.dim
        (fun g z ↦ chainQ_value F _ (hc.word g z) z
          (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar]))
        (fun g z ↦ addQ_value F _ (hc.word g z) z
          (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar]))
        (fun a ↦ by rw [uchain_requires]; exact hreqs a) hrow₂
      -- `(e :)` elaborates `e` before the stated type is used
      exact (PairAction.seq (inp₂ := fun z ↦ chainN n accBase addBase (setRegN z (addBase + n) 1 0))
        id h₁ h₂ (fun z hz ↦ hz) :)

/-- the `relocAdder` row's action, read from the row alone -/
theorem adder_rowAction (F dim n accBase addBase : Nat) (c : Ctx)
    (hc : SharedGadgets.FullState.ChainCtx c dim n accBase addBase) (L : Layout dim n accBase
      addBase) (C : BaseCom dim)
    (hrow : Block newAdder newDefs (F + 8) c dim C) :
    PairAction C (fun z ↦ setRegN z (addBase + n) 1 0)
      (fun z ↦ word dim (addN n accBase addBase (setRegN z (addBase + n) 1 0))) :=
  pairAction_of_block newAdder newDefs (F + 8) dim c C chainP addQ _ _ adder_binders
    adder_assumes adder_ensures hc.dim
    (fun g z ↦ chainP_value (F + 7) _ (hc.word g z) z (wordVar c g z))
    (fun g z ↦ addQ_value F _ (hc.word g z) z (wordVar c g z))
    (fun a ↦ by rw [adder_requires]; exact chain_requires_of _ _ (hc.amp a) L) hrow

#verify_clean adder_parsedCall
#verify_clean adder_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
