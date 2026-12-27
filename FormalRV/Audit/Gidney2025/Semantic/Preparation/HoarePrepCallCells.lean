import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepContracts

/-!
# Preparation source blocks at the caller's cells

This module instantiates the preparation source Blocks and retains the untouched caller cells:
`source_cells` consumes the source Block rather than assuming the local cell transformer, and `frame` shows
that the preparations change only the read rail, so all target, carry and record cells survive. Both
constant-addition wrappers use this interface for preparation and unpreparation.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

namespace FormalRV.Audit.Gidney2025.HoarePrepCallCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam FormalRV.Arithmetic
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.SeqBasisWriter
open HoarePrepContracts
open ResourceProof (gDefs)

def values (dim W d flag : Nat) : String → Nat := fun k ↦
  if k = "dim" then dim else if k = "W" then W else
  if k = "d" ∨ k = "p" then d else if k = "flag" then flag else 0

def flags (masked : Bool) (flag s : Nat) : List (Nat × Bool) :=
  if masked then [(flag, s.testBit 0)] else []

def amount (masked : Bool) (s d : Nat) : Nat := if masked then s*d else d

def prepGate (masked : Bool) (W d flag : Nat) : Gate :=
  if masked then prepareMaskedConstRead W d flag else prepareConstRead W d

/-- Consume the source Block rather than assuming the local cell transformer. -/
theorem source_cells (masked : Bool) (dim W d flag s x : Nat) (c : Ctx)
    (hs : s < 2) (hx : x < 2^W) (hW : 3*W ≤ dim)
    (hflag : masked = true → flag < dim ∧ ∀ i < W, flag ≠ 3*i) :
    CellStep dim (gateCom dim (prepGate masked W d flag))
      (flags masked flag s ++ readCells W x)
      (flags masked flag s ++ readCells W (xorNN W x (amount masked s d))) := by
  let v := values dim W d flag
  cases masked with
  | false =>
    let cc := (context c v).withVar "x" (x : ℂ)
    have hw : cc.lookupVar "W" = (W : ℂ) := by simp [cc, context, v, values, Ctx.withVar, Ctx.lookupVar]
    have hd : cc.lookupVar "d" = (d : ℂ) := by simp [cc, context, v, values, Ctx.withVar, Ctx.lookupVar]
    have hxx : cc.lookupVar "x" = (x : ℂ) := rfl
    have hc : Block constRow gDefs (W+1) (context c v) dim
        (gateCom dim (prepareConstRead W d)) := by
      simpa only [Nat.zero_add] using! const_block 0 c v
    change ∀ x : Nat, x < _ → _ at hc
    have hb := hc x (by
      rw [valN_toN (valN_pow gDefs (W+1) (context c v) _ _ 2 W
        (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (by simp [context, v, values, Ctx.lookupVar])))]
      exact hx)
    have hr : SProp'.holds gDefs (W+1) cc constRow.requires := by
      unfold constRow
      exact holds_le _ _ _ _ _ (3*W) dim
        (evalF_mul_nat _ _ _ _ _ 3 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw))
        (valN_var _ _ _ _ _ (by simp [cc, context, v, values, Ctx.withVar, Ctx.lookupVar])) hW
    have hh := cellStep_of_blockAt (pre := { ket := .w (.ketE (.var "x") readBand) })
      (post := { ket := .w (.ketE (xorValue (.var "d")) readBand) })
      (by rfl) (by rfl) rfl rfl rfl rfl (hb hr)
    change CellStep _ _ (writerCells gDefs (W+1) cc _) (writerCells gDefs (W+1) cc _) at hh
    have hvalue : SExpr.evalF gDefs (W+1) cc (xorValue (.var "d")) = (xorNN W x d : ℂ) := by
      simpa only [Nat.zero_add] using! AnfFold.bitXor_value_at x d W 0 cc _ _ _
        (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hxx) (valN_var _ _ _ _ _ hd)
    rw [read_cells _ cc W x _ hw (valN_var _ _ _ _ _ hxx),
      read_cells _ cc W (xorNN W x d) _ hw hvalue] at hh
    exact hh
  | true =>
    let cc := ((context c v).withVar "b" (s : ℂ)).withVar "x" (x : ℂ)
    have hw : cc.lookupVar "W" = (W : ℂ) := by simp [cc, context, v, values, Ctx.withVar, Ctx.lookupVar]
    have hp : cc.lookupVar "p" = (d : ℂ) := by simp [cc, context, v, values, Ctx.withVar, Ctx.lookupVar]
    have hf : cc.lookupVar "flag" = (flag : ℂ) := by simp [cc, context, v, values, Ctx.withVar, Ctx.lookupVar]
    have hs' : cc.lookupVar "b" = (s : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
    have hx' : cc.lookupVar "x" = (x : ℂ) := rfl
    have hc : Block maskedRow gDefs (W+1) (context c v) dim
        (gateCom dim (prepareMaskedConstRead W d flag)) := by
      simpa only [Nat.zero_add] using! masked_block 0 c v
    change ∀ b : Nat, b < _ → ∀ x : Nat, x < _ → _ at hc
    have hb := hc s (by rw [valN_toN (evalF_lit_any gDefs (W+1) (context c v) 2)]; exact hs) x
      (by
        rw [valN_toN (valN_pow gDefs (W+1) ((context c v).withVar "b" (s : ℂ)) _ _ 2 W
          (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _
            (by simp [context, v, values, Ctx.withVar, Ctx.lookupVar])))]
        exact hx)
    have hr : SProp'.holds gDefs (W+1) cc maskedRow.requires := by
      unfold maskedRow
      simp only [SProp'.holds, CmpOp.rel, evalF_mul_any, evalF_lit_any, evalF_var_any,
        context, Ctx.withVar, Ctx.lookupVar, cc, v, values, List.cons_append, List.nil_append,
        List.find?_cons, String.reduceBEq, Option.map_some, Option.getD_some,
        Int.cast_ofNat, Nat.cast_ofNat, three_mul_value, toI_natCast, toN_natCast]
      have hgeom : 3*W ≤ dim ∧ flag < dim ∧ ∀ i < W, flag ≠ 3*i :=
        ⟨hW, (hflag rfl).1, (hflag rfl).2⟩
      exact_mod_cast hgeom
    have hh := cellStep_of_blockAt
      (pre := { ket := .w (.tensor (.ketE (.var "b") flagBand) (.ketE (.var "x") readBand)) })
      (post := { ket := .w (.tensor (.ketE (.var "b") flagBand)
        (.ketE (xorValue (.mul (.var "b") (.var "p"))) readBand)) })
      (by rfl) (by rfl) rfl rfl rfl rfl (hb hr)
    change CellStep _ _ (writerCells gDefs (W+1) cc _) (writerCells gDefs (W+1) cc _) at hh
    have hfc : writerCells gDefs (W+1) cc (.ketE (.var "b") flagBand) =
        [(flag, s.testBit 0)] := cellsEq_ketE_one _ _ _ _ _ _ _
      (wires_one_q _ _ _ _ _ (valN_var _ _ _ _ _ hf)) (valN_toN (valN_var _ _ _ _ _ hs'))
    have hvalue : SExpr.evalF gDefs (W+1) cc (xorValue (.mul (.var "b") (.var "p"))) =
        (xorNN W x (s*d) : ℂ) := by
      simpa only [Nat.zero_add] using!
        AnfFold.bitXor_value_at x (s*d) W 0 cc _ _ _ (valN_var _ _ _ _ _ hw)
          (valN_var _ _ _ _ _ hx')
          (evalF_mul_nat _ _ _ _ _ s d (valN_var _ _ _ _ _ hs') (valN_var _ _ _ _ _ hp))
    rw [writerCells_tensor, writerCells_tensor, hfc,
      read_cells _ cc W x _ hw (valN_var _ _ _ _ _ hx'),
      read_cells _ cc W (xorNN W x (s*d)) _ hw hvalue] at hh
    exact hh

/-- Preparations change only the read rail, so all target, carry and record cells survive. -/
theorem frame (masked : Bool) (dim W d flag : Nat) (L : List (Nat × Bool))
    (hW : 3*W ≤ dim) (hflag : masked = true → flag < dim ∧ ∀ i < W, flag ≠ 3*i)
    (hL : ∀ p ∈ L, p.1 < dim) (hread : ∀ p ∈ L, ∀ i < W, p.1 ≠ 3*i) :
    CellStep dim (gateCom dim (prepGate masked W d flag)) L L := by
  have hc : IsPairChannel dim (gateCom dim (prepGate masked W d flag))
      (Gate.applyNat (prepGate masked W d flag)) := by
    cases masked with
    | false =>
      by_cases hz : W = 0
      · subst W; exact IsPairChannel.cskip dim
      · exact IsPairChannel.gateCom _ _ (prepareConstRead_wt_at dim W d (by omega) hW)
    | true =>
      exact IsPairChannel.gateCom _ _
        (prepareMaskedConstRead_wt_at dim W d flag (by have := (hflag rfl).1; omega) hW
          (hflag rfl).1 (hflag rfl).2)
  apply CellStep.ofMeet _ _ hc _ _ hL hL
  intro f hf
  rw [cellsInd_eq_one_iff] at hf ⊢
  intro p hp
  cases masked with
  | false =>
    change Gate.applyNat (prepareConstRead W d) f p.1 = p.2
    rw [prepareConstRead_preserves_outside W d f p.1 (hread p hp)]
    exact hf p hp
  | true =>
    change Gate.applyNat (prepareMaskedConstRead W d flag) f p.1 = p.2
    rw [prepareMaskedConstRead_preserves_outside W d flag f p.1 (hread p hp)]
    exact hf p hp

#verify_clean source_cells
#verify_clean frame

end FormalRV.Audit.Gidney2025.HoarePrepCallCells
