import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Maj
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.MajChain

/-!
# Full-state row of `relocMajChain` from the `cuccaroMAJ` contract

This module parses the `relocMajChain` gadget of `GE2021.prog` and proves its row using nothing
about MAJ but its parsed row: each trip's command comes from `maj_parsedCall` as an opaque command.
The ripple arithmetic is about the spec word functions (`majN`, `chainN`, the invariant `majInv`,
`chain_bits`), so it holds for any MAJ implementation that meets the same row. The parent's loop is
lowered to opaque calls in `chain_parsedCall`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.MajChain`.
-/

set_option autoImplicit false

/-! ## `relocMajChain` from the `cuccaroMAJ` contract only

The parent's proof obtains each trip's command from `maj_parsedCall` (an opaque `C` with the
parsed MAJ row), and nothing else about MAJ. The arithmetic below is about the spec functions
`majN`/`majSpec`; it would hold unchanged for any MAJ implementation meeting the same row. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs)
open FormalRV.Audit.SharedGadgets.SharedArithLeaves (MCtx)
open FormalRV.Audit.GidneyEkera2021.SharedArithLeaves (MGeom mReq)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (majSpec majA ctxOf3 ctxOf3_ctx
  majCell_geom ge_middle_value ge_bit_lookup ge_carry_lookup ge_middle_lookup)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.Audit.SharedGadgets.RelocWords (middleN carryB adder_carry_eq_carryB)
open FormalRV.Core.Boolean (majority)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

qparmspec_def newChain from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "relocMajChain"

def chainP : SExpr :=
  .app "setReg" [.var "z", (SExpr.var "addBase").add (.var "n"), .lit 1, .lit 0]
def chainQ : SExpr := .app "majChainWord" [.var "n", .var "accBase", .var "addBase", chainP]

theorem chain_binders : newChain.binders = [("α", none)] := rfl
theorem chain_assumes : newChain.assumes = some { ket := fullKet chainP } := rfl
theorem chain_ensures : newChain.ensures = some { ket := fullKet chainQ } := rfl
theorem chain_requires : newChain.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "n")).and
      ((SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "n")) (SExpr.var "addBase")).and
        (SProp'.cmp CmpOp.le (((SExpr.var "addBase").add (SExpr.var "n")).add (SExpr.lit 1))
          (SExpr.var "dim"))) := rfl

/-! ### The spec's word functions -/

def chainN (n accBase addBase z : Nat) : Nat :=
  setRegN (setRegN (setRegN z accBase n (Nat.xor (getRegN z accBase n) (getRegN z addBase n)))
      addBase n (middleN n (getRegN z accBase n) (getRegN z addBase n)))
    (addBase + n) 1 (bitN (getRegN z addBase n) 0)

/-! ### Values of the new source defines -/

def chainBody : SExpr :=
  SExpr.app "setReg"
    [SExpr.app "setReg"
      [SExpr.app "setReg"
        [.var "z", .var "accBase", .var "n",
          SExpr.xor (SExpr.app "getReg" [.var "z", .var "accBase", .var "n"])
            (SExpr.app "getReg" [.var "z", .var "addBase", .var "n"])],
        .var "addBase", .var "n",
        SExpr.app "geAdderMiddle"
          [.var "n", SExpr.app "getReg" [.var "z", .var "accBase", .var "n"],
            SExpr.app "getReg" [.var "z", .var "addBase", .var "n"]]],
      SExpr.add (.var "addBase") (.var "n"), .lit 1,
      SExpr.app "bit" [SExpr.app "getReg" [.var "z", .var "addBase", .var "n"], .lit 0]]

theorem new_setReg_lookup : newDefs.find? (fun p => p.1 == "setReg") =
    some ("setReg", { params := ["z", "base", "n", "v"], body := setRegBody }) := rfl

theorem new_getReg_lookup : newDefs.find? (fun p => p.1 == "getReg") =
    some ("getReg", { params := ["z", "base", "n"], body := getRegBody }) := rfl

theorem new_chain_lookup : newDefs.find? (fun p => p.1 == "majChainWord") =
    some ("majChainWord", { params := ["n", "accBase", "addBase", "z"], body := chainBody }) :=
  rfl

def adderNames : List String := ["geAdderMiddle", "geAdderCarry", "bit"]

theorem adder_agree : DefAgreeOn geDefs newDefs adderNames := by
  intro nm hnm
  simp only [adderNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl <;> rfl

theorem adder_closed : DefClosedOn geDefs adderNames := by
  intro nm hnm d hd x hx
  simp only [adderNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl
  · rw [ge_middle_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf,
      FormalRV.Audit.SharedGadgets.RelocWords.geAdderMiddleBody, adderNames]
  · rw [ge_carry_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf,
      FormalRV.Audit.SharedGadgets.RelocWords.geAdderCarryBody, adderNames]
  · rw [ge_bit_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf,
      FormalRV.Audit.SharedGadgets.QclaTreeWords.bitBody, adderNames]

/-- the carry-chain middle word, in the proposed table, by transfer from the canonical one -/
theorem middle_value (F : Nat) (c : Ctx) (Ne Xe Ye : SExpr) (n x y : Nat)
    (hN : SExpr.evalF newDefs (F + 2) c Ne = (n : ℂ))
    (hX : SExpr.evalF newDefs (F + 2) c Xe = (x : ℂ))
    (hY : SExpr.evalF newDefs (F + 2) c Ye = (y : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "geAdderMiddle" [Ne, Xe, Ye]) = (middleN n x y : ℂ) := by
  have hargs : [Ne, Xe, Ye].map (SExpr.evalF newDefs (F + 2) c) =
      [SExpr.lit n, SExpr.lit x, SExpr.lit y].map (SExpr.evalF newDefs (F + 2) c) := by
    simp only [List.map_cons, List.map_nil, hN, hX, hY, evalF_lit_any]
  rw [FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr newDefs (F + 2) c _ _ _ hargs,
    ← evalF_defEnv_congr geDefs newDefs adderNames adder_agree adder_closed (F + 3) _
      (by intro nm hnm
          simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf] at hnm
          simp [adderNames, hnm]) c]
  exact ge_middle_value F c _ _ _ n x y (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
    (evalF_lit_any _ _ _ _)

theorem _root_.FormalRV.Audit.SharedGadgets.FullState.ChainCtx.amp {c : Ctx} {dim n accBase addBase
    : Nat}
    (h : ChainCtx c dim n accBase addBase) (g : Nat → ℂ) :
    ChainCtx (ampCtx c g) dim n accBase addBase := ⟨h.dim, h.n, h.acc, h.add⟩

theorem chainP_value (F : Nat) (c : Ctx) {dim n accBase addBase : Nat}
    (h : ChainCtx c dim n accBase addBase) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 1) c chainP = (setRegN z (addBase + n) 1 0 : ℂ) :=
  setReg_value newDefs new_setReg_lookup F c _ _ _ _ z (addBase + n) 1 0 (valN_var _ _ _ _ _ hz)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.add) (valN_var _ _ _ _ _ h.n))
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)

theorem chainBody_value (F : Nat) (c' : Ctx) (n accBase addBase w : Nat)
    (hn : c'.lookupVar "n" = (n : ℂ)) (ha : c'.lookupVar "accBase" = (accBase : ℂ))
    (hd : c'.lookupVar "addBase" = (addBase : ℂ)) (hz : c'.lookupVar "z" = (w : ℂ)) :
    SExpr.evalF newDefs (F + 7) c' chainBody = (chainN n accBase addBase w : ℂ) := by
  have vn := fun fu ↦ valN_var newDefs fu c' _ _ hn
  have va := fun fu ↦ valN_var newDefs fu c' _ _ ha
  have vd := fun fu ↦ valN_var newDefs fu c' _ _ hd
  have vz := fun fu ↦ valN_var newDefs fu c' _ _ hz
  have gA := fun fu ↦ getReg_value newDefs new_getReg_lookup fu c' _ _ _ w accBase n
    (vz fu) (va fu) (vn fu)
  have gD := fun fu ↦ getReg_value newDefs new_getReg_lookup fu c' _ _ _ w addBase n
    (vz fu) (vd fu) (vn fu)
  have s1 := setReg_value newDefs new_setReg_lookup (F + 4) c' _ _ _ _ w accBase n _
    (vz _) (va _) (vn _) (valN_xor _ _ _ _ _ _ _ (gA (F + 3)) (gD (F + 3)))
  have s2 := setReg_value newDefs new_setReg_lookup (F + 5) c' _ _ _ _ _ addBase n _ s1
    (vd _) (vn _) (middle_value (F + 2) c' _ _ _ n _ _ (vn _) (gA (F + 3)) (gD (F + 3)))
  exact setReg_value newDefs new_setReg_lookup (F + 6) c' _ _ _ _ _ (addBase + n) 1 _ s2
    (evalF_add_nat _ _ _ _ _ _ _ (vd _) (vn _)) (evalF_lit_any _ _ _ _)
    (bit_value_gen newDefs new_bit_lookup (F + 5) c' _ _ _ 0 (gD (F + 4)) (evalF_lit_any _ _ _ _))

theorem chainQ_value (F : Nat) (c : Ctx) {dim n accBase addBase : Nat}
    (h : ChainCtx c dim n accBase addBase) (z : Nat) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 8) c chainQ =
      (chainN n accBase addBase (setRegN z (addBase + n) 1 0) : ℂ) := by
  rw [chainQ, evalF_app_any newDefs (F + 7) c "majChainWord" "majChainWord" _ _ new_chain_lookup]
  apply chainBody_value
  · simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.n]
  · simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.acc]
  · simp [Ctx.lookupVar, valN_var _ _ _ _ _ h.add]
  · simp [Ctx.lookupVar, chainP_value (F + 6) c h z hz]

theorem chain_layout (F : Nat) (cc : Ctx) {dim n accBase addBase : Nat}
    (h : ChainCtx cc dim n accBase addBase)
    (hr : SProp'.holds newDefs F cc newChain.requires) : Layout dim n accBase addBase := by
  rw [chain_requires] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.n) h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.acc)
      (valN_var _ _ _ _ _ h.n)) (valN_var _ _ _ _ _ h.add) h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ h.add) (valN_var _ _ _ _ _ h.n)) (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ h.dim) h3⟩

/-! ### The arithmetic of the spec functions -/

theorem majN_bits {dim : Nat} (w a b cin : Nat) (G : MGeom dim a b cin) :
    Nat.testBit (majN w a b cin) = majSpec a b cin (Nat.testBit w) :=
  funext fun q ↦ (maj_bits w a b cin G.ab G.ac G.bc q).symm

/-- the trip-`k` cell's word map -/
def majStep (n accBase addBase k w : Nat) : Nat :=
  majN w (majA n addBase k) (accBase + k) (addBase + k)

theorem fold_bits {dim n accBase addBase : Nat} (L : Layout dim n accBase addBase) (m : Nat)
    (hm : m ≤ n) (w : Nat) :
    Nat.testBit (foldWord (majStep n accBase addBase) m w) =
      (List.range m).foldl (fun g k ↦ majSpec (majA n addBase k) (accBase + k) (addBase + k) g)
        (Nat.testBit w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldWord_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← ih (by omega), majStep, majN_bits _ _ _ _ (majCell_geom L m (by omega))]

/-! ### The MAJ ripple on the spec map alone

`majInv … k f` is the state after `k` trips of the spec map `majSpec`: the accumulator below `k`
holds `x ⊕ y`, the addend band holds `carry(j+1) ⊕ y(j+1)` below the latest carry and the carry
`carry(k)` at `k-1`, the carry wire holds `y₀` after the first trip, and every other wire is
untouched. Only the spec map and the arithmetic carry recursion are used. -/

theorem carryB_zero (x y : Nat) : carryB 0 x y = false := by
  unfold carryB; simp [Nat.mod_one]

theorem majority_carry (x y k : Nat) :
    majority (carryB k x y) (x.testBit k) (y.testBit k) = carryB (k + 1) x y := by
  rw [← adder_carry_eq_carryB x y (k + 1), ← adder_carry_eq_carryB x y k]
  show _ = xor (xor (Nat.testBit x k && Nat.testBit y k)
      (Nat.testBit y k && FormalRV.Arithmetic.Adder.carry false k _ _))
    (Nat.testBit x k && FormalRV.Arithmetic.Adder.carry false k _ _)
  cases FormalRV.Arithmetic.Adder.carry false k (fun i => Nat.testBit x i)
    (fun i => Nat.testBit y i)
    <;> cases x.testBit k <;> cases y.testBit k <;> rfl

theorem majA_zero (n addBase : Nat) : majA n addBase 0 = addBase + n := by simp [majA]

theorem majA_pos (n addBase k : Nat) (hk : k ≠ 0) : majA n addBase k = addBase + (k - 1) := by
  simp [majA, hk]

def majInv (n accBase addBase x y k : Nat) (f : BasisFn) : BasisFn := fun q ↦
  if q = addBase + n then (if k = 0 then f q else y.testBit 0)
  else if accBase ≤ q ∧ q < accBase + n then
    (if q - accBase < k then xor (x.testBit (q - accBase)) (y.testBit (q - accBase)) else f q)
  else if addBase ≤ q ∧ q < addBase + n then
    (if q - addBase + 1 < k then xor (carryB (q - addBase + 1) x y) (y.testBit (q - addBase + 1))
     else if q - addBase + 1 = k then carryB k x y else f q)
  else f q

theorem majInv_zero (n accBase addBase x y : Nat) (f : BasisFn) :
    majInv n accBase addBase x y 0 f = f := by
  funext q
  unfold majInv
  split_ifs <;> first | rfl | (exfalso; omega)

theorem majInv_step {n accBase addBase x y k : Nat} (f : BasisFn) (hsep : accBase + n ≤ addBase)
    (hk : k < n) (hx : ∀ j, j < n → f (accBase + j) = x.testBit j)
    (hy : ∀ j, j < n → f (addBase + j) = y.testBit j) (hc : f (addBase + n) = false) :
    majSpec (majA n addBase k) (accBase + k) (addBase + k) (majInv n accBase addBase x y k f) =
      majInv n accBase addBase x y (k + 1) f := by
  have hA : majInv n accBase addBase x y k f (majA n addBase k) = carryB k x y := by
    by_cases h0 : k = 0
    · subst h0
      rw [majA_zero]
      unfold majInv
      rw [ite_eq_left rfl, ite_eq_left rfl, hc, carryB_zero]
    · rw [majA_pos n addBase k h0]
      unfold majInv
      rw [ite_eq_right (show ¬(addBase + (k - 1) = addBase + n) by omega),
        ite_eq_right (show ¬(accBase ≤ addBase + (k - 1) ∧ addBase + (k - 1) <
        accBase + n) by omega),
        ite_eq_left (show addBase ≤ addBase + (k - 1) ∧ addBase + (k - 1) < addBase + n by omega),
        ite_eq_right (show ¬(addBase + (k - 1) - addBase + 1 < k) by omega),
        ite_eq_left (show addBase + (k - 1) - addBase + 1 = k by omega)]
  have hB : majInv n accBase addBase x y k f (accBase + k) = x.testBit k := by
    unfold majInv
    rw [ite_eq_right (show ¬(accBase + k = addBase + n) by omega),
      ite_eq_left (show accBase ≤ accBase + k ∧ accBase + k < accBase + n by omega),
      ite_eq_right (show ¬(accBase + k - accBase < k) by omega), hx k hk]
  have hC : majInv n accBase addBase x y k f (addBase + k) = y.testBit k := by
    unfold majInv
    rw [ite_eq_right (show ¬(addBase + k = addBase + n) by omega),
      ite_eq_right (show ¬(accBase ≤ addBase + k ∧ addBase + k < accBase + n) by omega),
      ite_eq_left (show addBase ≤ addBase + k ∧ addBase + k < addBase + n by omega),
      ite_eq_right (show ¬(addBase + k - addBase + 1 < k) by omega),
      ite_eq_right (show ¬(addBase + k - addBase + 1 = k) by omega), hy k hk]
  funext q
  unfold majSpec
  by_cases qc : q = addBase + k
  · subst qc
    rw [FormalRV.Core.update_eq, hA, hB, hC, majority_carry]
    unfold majInv
    rw [ite_eq_right (show ¬(addBase + k = addBase + n) by omega),
      ite_eq_right (show ¬(accBase ≤ addBase + k ∧ addBase + k < accBase + n) by omega),
      ite_eq_left (show addBase ≤ addBase + k ∧ addBase + k < addBase + n by omega),
      ite_eq_right (show ¬(addBase + k - addBase + 1 < k + 1) by omega),
      ite_eq_left (show addBase + k - addBase + 1 = k + 1 by omega)]
  rw [FormalRV.Core.update_neq _ _ _ _ qc]
  by_cases qb : q = accBase + k
  · subst qb
    rw [FormalRV.Core.update_eq, hB, hC]
    unfold majInv
    rw [ite_eq_right (show ¬(accBase + k = addBase + n) by omega),
      ite_eq_left (show accBase ≤ accBase + k ∧ accBase + k < accBase + n by omega),
      ite_eq_left (show accBase + k - accBase < k + 1 by omega), Nat.add_sub_cancel_left]
  rw [FormalRV.Core.update_neq _ _ _ _ qb]
  by_cases qa : q = majA n addBase k
  · subst qa
    rw [FormalRV.Core.update_eq, hA, hC]
    by_cases h0 : k = 0
    · subst h0
      rw [majA_zero, carryB_zero]
      unfold majInv
      rw [ite_eq_left rfl, ite_eq_right (show ¬(0 + 1 = 0) by omega)]
      cases y.testBit 0 <;> rfl
    · rw [majA_pos n addBase k h0]
      unfold majInv
      rw [ite_eq_right (show ¬(addBase + (k - 1) = addBase + n) by omega),
        ite_eq_right (show ¬(accBase ≤ addBase + (k - 1) ∧ addBase + (k - 1) <
        accBase + n) by omega),
        ite_eq_left (show addBase ≤ addBase + (k - 1) ∧ addBase + (k - 1) < addBase + n by omega),
        ite_eq_left (show addBase + (k - 1) - addBase + 1 < k + 1 by omega),
        show addBase + (k - 1) - addBase + 1 = k by omega]
  rw [FormalRV.Core.update_neq _ _ _ _ qa]
  have qa' : q ≠ (if k = 0 then addBase + n else addBase + (k - 1)) := by
    by_cases h0 : k = 0
    · rw [ite_eq_left h0]; rw [h0, majA_zero] at qa; exact qa
    · rw [ite_eq_right h0]; rw [majA_pos n addBase k h0] at qa; exact qa
  unfold majInv
  split_ifs at qa' ⊢ <;> first | rfl | (exfalso; omega)

theorem majInv_fold {n accBase addBase x y : Nat} (f : BasisFn) (hsep : accBase + n ≤ addBase)
    (hx : ∀ j, j < n → f (accBase + j) = x.testBit j)
    (hy : ∀ j, j < n → f (addBase + j) = y.testBit j) (hc : f (addBase + n) = false)
    (m : Nat) (hm : m ≤ n) :
    (List.range m).foldl (fun g k ↦ majSpec (majA n addBase k) (accBase + k) (addBase + k) g) f
      = majInv n accBase addBase x y m f := by
  induction m with
  | zero => exact (majInv_zero n accBase addBase x y f).symm
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      majInv_step f hsep (by omega) hx hy hc]

/-- the bits of the chain's spec word -/
theorem chainN_bit {n accBase addBase : Nat} (hsep : accBase + n ≤ addBase) (w q : Nat) :
    (chainN n accBase addBase w).testBit q =
      if q = addBase + n then (getRegN w addBase n).testBit 0
      else if accBase ≤ q ∧ q < accBase + n then
        (Nat.xor (getRegN w accBase n) (getRegN w addBase n)).testBit (q - accBase)
      else if addBase ≤ q ∧ q < addBase + n then
        (middleN n (getRegN w accBase n) (getRegN w addBase n)).testBit (q - addBase)
      else w.testBit q := by
  unfold chainN
  rw [testBit_setRegN, testBit_setRegN, testBit_setRegN]
  by_cases h1 : q = addBase + n
  · subst h1
    rw [ite_eq_left (show addBase + n ≤ addBase + n ∧ addBase + n < addBase + n + 1 by omega),
      ite_eq_left rfl, Nat.sub_self]
    unfold bitN
    cases (getRegN w addBase n).testBit 0 <;> decide
  rw [ite_eq_right (show ¬(addBase + n ≤ q ∧ q < addBase + n + 1) by omega), ite_eq_right h1]
  by_cases h2 : accBase ≤ q ∧ q < accBase + n
  · rw [ite_eq_right (show ¬(addBase ≤ q ∧ q < addBase + n) by omega), ite_eq_left h2,
      ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]

/-- the bits after all `n` trips -/
theorem majInv_final {n accBase addBase : Nat} (hpos : 0 < n) (w q : Nat)
    (hy : getRegN w addBase n < 2 ^ n) :
    majInv n accBase addBase (getRegN w accBase n) (getRegN w addBase n) n (Nat.testBit w) q =
      if q = addBase + n then (getRegN w addBase n).testBit 0
      else if accBase ≤ q ∧ q < accBase + n then
        (Nat.xor (getRegN w accBase n) (getRegN w addBase n)).testBit (q - accBase)
      else if addBase ≤ q ∧ q < addBase + n then
        (middleN n (getRegN w accBase n) (getRegN w addBase n)).testBit (q - addBase)
      else w.testBit q := by
  unfold majInv
  by_cases h1 : q = addBase + n
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (show ¬(n = 0) by omega)]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : accBase ≤ q ∧ q < accBase + n
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (show q - accBase < n by omega)]
    exact (Nat.testBit_xor _ _ _).symm
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : addBase ≤ q ∧ q < addBase + n
  · rw [ite_eq_left h3, ite_eq_left h3, middleN, testBit_bitWord _ n _ (show q - addBase < n by omega)]
    by_cases h4 : q - addBase + 1 < n
    · rw [ite_eq_left h4]
    · have e : q - addBase + 1 = n := by omega
      rw [ite_eq_right h4, ite_eq_left e]
      simp only [e, Nat.testBit_lt_two_pow hy, Bool.xor_false]
  · rw [ite_eq_right h3, ite_eq_right h3]

theorem chain_bits {dim n accBase addBase : Nat} (L : Layout dim n accBase addBase) (w : Nat)
    (hc : w.testBit (addBase + n) = false) :
    foldWord (majStep n accBase addBase) n w = chainN n accBase addBase w := by
  have hy : getRegN w addBase n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hx' : ∀ j, j < n → Nat.testBit w (accBase + j) = (getRegN w accBase n).testBit j := by
    intro j hj; rw [testBit_getRegN, decide_eq_true hj, Bool.true_and]
  have hy' : ∀ j, j < n → Nat.testBit w (addBase + j) = (getRegN w addBase n).testBit j := by
    intro j hj; rw [testBit_getRegN, decide_eq_true hj, Bool.true_and]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [fold_bits L n le_rfl, majInv_fold _ L.sep hx' hy' hc n le_rfl,
    majInv_final L.positive w q hy, chainN_bit L.sep w q]

theorem majN_lt {dim a b cin w : Nat} (G : MGeom dim a b cin) (hw : w < 2 ^ dim) :
    majN w a b cin < 2 ^ dim := by
  apply lt_of_bits
  intro q hq
  rw [← maj_bits w a b cin G.ab G.ac G.bc q, majSpec]
  have := G.ha; have := G.hb; have := G.hc
  rw [FormalRV.Core.update_neq _ _ _ _ (by omega),
    FormalRV.Core.update_neq _ _ _ _ (by omega),
    FormalRV.Core.update_neq _ _ _ _ (by omega)]
  exact Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) hq))

/-! ### The parent's own loop, lowered to opaque calls -/

/-- a three-argument call elaborates as the call at its literal arguments -/
theorem call3_args (g : String) (hg : ∃ d, GadgetEnv.find geGadgets g = some d)
    (hr : isRev g = false) (F : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr)
    (a b cin : Nat) (h : args.map (fun e ↦ GExpr.eval env aenv e) = [a, b, cin]) :
    elabAt geGadgets aenv (F + 1) env (Circ.call g args MapExpr.idM) =
      elabAt geGadgets aenv (F + 1) env
        (Circ.call g [GExpr.lit a, GExpr.lit b, GExpr.lit cin] MapExpr.idM) := by
  obtain ⟨d, hd⟩ := hg
  rw [FormalRV.QParam.elab_call_idM (h := hd) (hm := rfl) (hr := hr),
    FormalRV.QParam.elab_call_idM (h := hd) (hm := rfl) (hr := hr)]
  have e1 : args.map (fun e ↦ GExpr.lit (GExpr.eval env aenv e)) =
      [GExpr.lit a, GExpr.lit b, GExpr.lit cin] := by
    have := congrArg (List.map GExpr.lit) h
    simpa [List.map_map, Function.comp_def] using this
  rw [e1]
  rfl

theorem chain_cell_elab (F n accBase addBase k : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt geGadgets aenv (F + 5) (("k", 0 + k) :: env)
      (Circ.ite (GPred.isZero (GExpr.var "k"))
        (Circ.call "cuccaroMAJ"
          [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)
        (Circ.call "cuccaroMAJ"
          [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
            GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
            GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM)) =
      elabAt geGadgets aenv (F + 4) (("k", 0 + k) :: env)
        (Circ.call "cuccaroMAJ" [GExpr.lit (majA n addBase k), GExpr.lit (accBase + k),
          GExpr.lit (addBase + k)] MapExpr.idM) := by
  rw [FormalRV.QParam.elab_ite]
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left (by rfl)]
    exact call3_args "cuccaroMAJ" ⟨_, rfl⟩ rfl (F + 3) aenv _ _ _ _ _
      (by simp [nexpr_eval, majA])
  · rw [ite_eq_right (by simp [GPred.eval, nexpr_eval, hk])]
    exact call3_args "cuccaroMAJ" ⟨_, rfl⟩ rfl (F + 3) aenv _ _ _ _ _
      (by simp [nexpr_eval, majA, hk]; omega)

/-- **`relocMajChain` from the MAJ row.** The only fact about each trip's command is the one
`maj_parsedCall` states: it is the lowering of the MAJ call, and it meets the MAJ row. -/
theorem chain_parsedCall (F dim n accBase addBase : Nat) (c : Ctx)
    (hc : ChainCtx c dim n accBase addBase) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newChain newDefs (F + 8) c dim C := by
  have hcall := fun k ↦ maj_parsedCall F F dim (majA n addBase k) (accBase + k) (addBase + k)
    (ctxOf3 c dim (majA n addBase k) (accBase + k) (addBase + k))
    (ctxOf3_ctx _ _ _ _ _) aenv (("k", 0 + k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range n).foldl (fun acc k ↦ Com.useq acc (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM) =
        unrollAsc (fun k ↦ elabAt geGadgets aenv (F + 5) (("k", 0 + k) :: env)
          (Circ.ite (GPred.isZero (GExpr.var "k"))
            (Circ.call "cuccaroMAJ"
              [GExpr.add (GExpr.lit addBase) (GExpr.lit n), GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM)
            (Circ.call "cuccaroMAJ"
              [GExpr.sub (GExpr.add (GExpr.lit addBase) (GExpr.var "k")) (GExpr.lit 1),
                GExpr.add (GExpr.lit accBase) (GExpr.var "k"),
                GExpr.add (GExpr.lit addBase) (GExpr.var "k")] MapExpr.idM))) (n - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro k
    rw [chain_cell_elab]
    exact hlow k
  · apply block_of_pairAction newChain newDefs (F + 8) dim c _ chainP chainQ
      (fun z ↦ setRegN z (addBase + n) 1 0)
      (fun z ↦ chainN n accBase addBase (setRegN z (addBase + n) 1 0))
      chain_binders chain_assumes chain_ensures hc.dim
    · intro g z
      exact chainP_value (F + 7) _ (hc.word g z) z (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
    · intro g z
      exact chainQ_value F _ (hc.word g z) z (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
    · intro g hreq
      have L := chain_layout _ _ (hc.amp g) hreq
      have cells : ∀ k, k < n → PairAction (Cm k) id
          (fun z ↦ word dim (majStep n accBase addBase k z)) := by
        intro k hk
        have G := majCell_geom L k hk
        have hk3 := ctxOf3_ctx c dim (majA n addBase k) (accBase + k) (addBase + k)
        refine pairAction_of_block newMaj newDefs (F + 6) dim _ (Cm k) (.var "z") majE id
          (fun z ↦ majN z (majA n addBase k) (accBase + k) (addBase + k))
          maj_binders maj_assumes maj_ensures hk3.dim ?_ ?_ ?_ (hrow k)
        · intro g' z
          exact valN_var _ _ _ _ _ (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
        · intro g' z
          have h := mctx_word _ hk3 g' z
          exact majE_value F _ z _ _ _ (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
            h.a h.b h.cin
        · intro g'
          have h := hk3.amps g'
          rw [maj_requires]
          exact ⟨holds_ne _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.a) (valN_var _ _ _ _ _ h.b) G.ab,
            holds_ne _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.a) (valN_var _ _ _ _ _ h.cin) G.ac,
            holds_ne _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.b) (valN_var _ _ _ _ _ h.cin) G.bc,
            holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.a) (valN_var _ _ _ _ _ h.dim) G.ha,
            holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.b) (valN_var _ _ _ _ _ h.dim) G.hb,
            holds_lt _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cin) (valN_var _ _ _ _ _ h.dim) G.hc⟩
      have hloop := PairAction.range Cm (majStep n accBase addBase) n cells
        (fun k z hk hz ↦ majN_lt (majCell_geom L k hk) hz)
      have hpre := hloop.pre (fun z ↦ setRegN z (addBase + n) 1 0)
        (fun z hz ↦ setRegN_lt hz (by have := L.fits; omega))
      have hcz : ∀ z, (setRegN z (addBase + n) 1 0).testBit (addBase + n) = false := by
        intro z; rw [testBit_setRegN, ite_eq_left (by omega)]; simp
      intro z z' hz hz'
      rw [hpre z z' hz hz']
      simp only [chain_bits L _ (hcz z), chain_bits L _ (hcz z')]

#verify_clean chain_bits
#verify_clean chain_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
