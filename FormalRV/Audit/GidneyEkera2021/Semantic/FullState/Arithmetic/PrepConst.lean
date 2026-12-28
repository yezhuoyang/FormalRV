import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RelocAdder
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.PrepConst

/-!
# Full-state rows of the constant-prep leaves `cPrepConst` and `cPrepMasked`

This module parses the `cPrepConst` and `cPrepMasked` gadgets of `GE2021.prog` and proves their
full-state rows from their own gates. `cPrepConst` xors a constant into a register (`cp_fold_eq`,
`cpc_pairAction`); `cPrepMasked` xors it under a control bit (`cm_fold_eq`, `cpm_pairAction`). Each
exports its parsed call and its row's action: `cpc_parsedCall`, `cpc_rowAction`, `cpm_parsedCall`
and `cpm_rowAction`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.PrepConst`.
-/

set_option autoImplicit false

/-! ## The constant-prep leaves under full-state rows

`cPrepConst` xors a constant into a register; `cPrepMasked` xors it under a control bit. Both are
leaves: their proofs read their own gates. Each exports its parsed call and its row's action. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets cPrepConst_lower cPrepMasked_lower)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newCPC from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cPrepConst"

qparmspec_def newCPM from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cPrepMasked"

theorem new_xorReg_lookup : newDefs.find? (fun p => p.1 == "xorReg") =
    some ("xorReg", { params := ["z", "base", "n", "v"], body := xorRegBody }) := rfl

/-! ### `cPrepConst` -/

def cpcE : SExpr := .app "xorReg" [.var "z", .var "addBase", .var "n", .var "cst"]

theorem cpc_binders : newCPC.binders = [("α", none)] := rfl
theorem cpc_assumes : newCPC.assumes = some { ket := fullKet (.var "z") } := rfl
theorem cpc_ensures : newCPC.ensures = some { ket := fullKet cpcE } := rfl
theorem cpc_requires : newCPC.requires =
    SProp'.cmp CmpOp.le ((SExpr.var "addBase").add (SExpr.var "n")) (SExpr.var "dim") := rfl

/-- trip `k` of the prep loop, as a word map -/
def cpStep (addBase cst k w : Nat) : Nat :=
  if Nat.testBit cst k then w ^^^ 2 ^ (addBase + k) else w

theorem cpStep_at (addBase cst k w : Nat) :
    (cpStep addBase cst k w).testBit (addBase + k) =
      xor (w.testBit (addBase + k)) (cst.testBit k) := by
  unfold cpStep
  cases h : cst.testBit k
  · simp
  · simp

theorem cpStep_off {addBase cst k w q : Nat} (hq : q ≠ addBase + k) :
    (cpStep addBase cst k w).testBit q = w.testBit q := by
  unfold cpStep
  by_cases h : cst.testBit k = true
  · rw [ite_eq_left h, testBit_flip, decide_eq_false (Ne.symm hq), Bool.xor_false]
  · rw [ite_eq_right h]

theorem cp_fold_bits (addBase cst z : Nat) : ∀ m q,
    (foldWord (cpStep addBase cst) m z).testBit q =
      if addBase ≤ q ∧ q < addBase + m then xor (z.testBit q) (cst.testBit (q - addBase))
      else z.testBit q := by
  intro m
  induction m with
  | zero => intro q; rw [ite_eq_right (show ¬(addBase ≤ q ∧ q < addBase + 0) by omega)]; rfl
  | succ m ih =>
    intro q
    rw [foldWord_succ]
    by_cases hq : q = addBase + m
    · subst hq
      rw [cpStep_at, ih (addBase + m),
        ite_eq_right (show ¬(addBase ≤ addBase + m ∧ addBase + m < addBase + m) by omega),
        ite_eq_left (show addBase ≤ addBase + m ∧ addBase + m < addBase + (m + 1) by omega),
        Nat.add_sub_cancel_left]
    · rw [cpStep_off hq, ih q]
      by_cases hin : addBase ≤ q ∧ q < addBase + m
      · rw [ite_eq_left hin, ite_eq_left (show addBase ≤ q ∧ q < addBase + (m + 1) by omega)]
      · rw [ite_eq_right hin, ite_eq_right (show ¬(addBase ≤ q ∧ q < addBase + (m + 1)) by omega)]

theorem cp_fold_eq (addBase cst n z : Nat) :
    foldWord (cpStep addBase cst) n z = xorRegN z addBase n cst :=
  Nat.eq_of_testBit_eq fun q ↦ by rw [cp_fold_bits, testBit_xorRegN]

noncomputable def cpCell (dim addBase cst k : Nat) : BaseCom dim :=
  if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k)) else Com.cskip

def cpGate (addBase cst k : Nat) : Gate :=
  if Nat.testBit cst k then Gate.X (addBase + k) else Gate.I

theorem cpCell_gate (dim addBase cst k : Nat) :
    cpCell dim addBase cst k = gateCom dim (cpGate addBase cst k) := by
  unfold cpCell cpGate; cases Nat.testBit cst k <;> rfl

theorem cp_gate_bits (addBase cst k z q : Nat) :
    Gate.applyNat (cpGate addBase cst k) (Nat.testBit z) q =
      (cpStep addBase cst k z).testBit q := by
  unfold cpGate cpStep
  cases h : Nat.testBit cst k
  · rfl
  · show update (Nat.testBit z) (addBase + k) (!Nat.testBit z (addBase + k)) q =
      (z ^^^ 2 ^ (addBase + k)).testBit q
    rw [testBit_flip]
    by_cases hq : q = addBase + k
    · subst hq
      rw [FormalRV.Core.update_eq, decide_eq_true rfl]
      cases z.testBit (addBase + k) <;> rfl
    · rw [FormalRV.Core.update_neq _ _ _ _ hq, decide_eq_false (Ne.symm hq), Bool.xor_false]

noncomputable def cpCom (dim addBase cst n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k ↦ Com.useq acc (cpCell dim addBase cst k)) Com.cskip

theorem cpc_pairAction (dim addBase cst n : Nat) (hfit : addBase + n ≤ dim) :
    PairAction (cpCom dim addBase cst n) id (fun z ↦ word dim (xorRegN z addBase n cst)) := by
  have hloop := PairAction.range (cpCell dim addBase cst) (cpStep addBase cst) n
    (fun k hk ↦ by
      rw [cpCell_gate]
      refine gate_pairAction dim _ ?_ _ (fun z q _ ↦ cp_gate_bits addBase cst k z q)
      unfold cpGate
      split
      · show addBase + k < dim; omega
      · show 0 < dim; omega)
    (fun k z hk hz ↦ by
      unfold cpStep
      split
      · exact xor_pow_lt hz (by omega)
      · exact hz)
  exact hloop.congr (fun z _ ↦ by rw [cp_fold_eq])

theorem cpc_P (F : Nat) (c : Ctx) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs F ((ampCtx c g).withVar "z" (z : ℂ)) (.var "z") = ((id z : Nat) : ℂ) :=
  valN_var _ _ _ _ _ (wordVar c g z)

theorem cpc_Q (F : Nat) (c : Ctx) {dim addBase cst n : Nat}
    (hc : Binds c (cpcBinds dim addBase cst n)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) cpcE =
      (xorRegN z addBase n cst : ℂ) := by
  have h := hc.word (by simp) g z
  exact xorReg_value newDefs new_xorReg_lookup new_setReg_lookup new_getReg_lookup F _ _ _ _ _
    z addBase n cst (valN_var _ _ _ _ _ (wordVar c g z))
    (valN_var _ _ _ _ _ (h.get "addBase" addBase)) (valN_var _ _ _ _ _ (h.get "n" n))
    (valN_var _ _ _ _ _ (h.get "cst" cst))

theorem cpc_req (F : Nat) (c : Ctx) {dim addBase cst n : Nat}
    (hc : Binds c (cpcBinds dim addBase cst n)) (hfit : addBase + n ≤ dim) :
    SProp'.holds newDefs F c newCPC.requires := by
  rw [cpc_requires]
  exact holds_le _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "addBase" addBase))
      (valN_var _ _ _ _ _ (hc.get "n" n))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) hfit

/-- The new full-state `cPrepConst` row, from the leaf's own gates. -/
theorem cpc_block (F dim addBase cst n : Nat) (c : Ctx)
    (hc : Binds c (cpcBinds dim addBase cst n)) :
    Block newCPC newDefs (F + 3) c dim (cpCom dim addBase cst n) := by
  apply block_of_pairAction newCPC newDefs (F + 3) dim c _ (.var "z") cpcE id
    (fun z ↦ xorRegN z addBase n cst) cpc_binders cpc_assumes cpc_ensures (hc.get "dim" dim)
    (cpc_P _ c) (cpc_Q F c hc)
  intro g hreq
  rw [cpc_requires] at hreq
  exact cpc_pairAction dim addBase cst n (le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ((hc.amp g).get "addBase" addBase))
      (valN_var _ _ _ _ _ ((hc.amp g).get "n" n)))
    (valN_var _ _ _ _ _ ((hc.amp g).get "dim" dim)) hreq)

/-- The parsed `cPrepConst` call meets its full-state row. -/
theorem cpc_parsedCall (F G dim addBase cst n : Nat) (c : Ctx)
    (hc : Binds c (cpcBinds dim addBase cst n)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCPC newDefs (F + 3) c dim C :=
  ⟨_, cPrepConst_lower dim addBase cst n G env venv, cpc_block F dim addBase cst n c hc⟩

/-- the `cPrepConst` row's action, read from the row alone -/
theorem cpc_rowAction (F dim addBase cst n : Nat) (c : Ctx)
    (hc : Binds c (cpcBinds dim addBase cst n)) (hfit : addBase + n ≤ dim) (C : BaseCom dim)
    (hrow : Block newCPC newDefs (F + 3) c dim C) :
    PairAction C id (fun z ↦ word dim (xorRegN z addBase n cst)) :=
  pairAction_of_block newCPC newDefs (F + 3) dim c C (.var "z") cpcE id _ cpc_binders
    cpc_assumes cpc_ensures (hc.get "dim" dim) (cpc_P _ c) (cpc_Q F c hc)
    (fun g ↦ cpc_req _ _ (hc.amp g) hfit) hrow

/-! ### `cPrepMasked` -/

def cpmE : SExpr :=
  .app "xorReg" [.var "z", .var "addBase", .var "n",
    SExpr.mul (.app "bit" [.var "z", .var "ctrlIdx"]) (.var "cst")]

theorem cpm_binders : newCPM.binders = [("α", none)] := rfl
theorem cpm_assumes : newCPM.assumes = some { ket := fullKet (.var "z") } := rfl
theorem cpm_ensures : newCPM.ensures = some { ket := fullKet cpmE } := rfl
theorem cpm_requires : newCPM.requires =
    (SProp'.cmp CmpOp.lt (SExpr.var "ctrlIdx") (SExpr.var "dim")).and
      ((SProp'.cmp CmpOp.le ((SExpr.var "addBase").add (SExpr.var "n")) (SExpr.var "dim")).and
        ((SProp'.cmp CmpOp.lt (SExpr.var "ctrlIdx") (SExpr.var "addBase")).or
          (SProp'.cmp CmpOp.le ((SExpr.var "addBase").add (SExpr.var "n"))
            (SExpr.var "ctrlIdx")))) := rfl

/-- trip `k` of the masked prep loop, as a word map -/
def cmStep (ctrl addBase cst k w : Nat) : Nat :=
  if Nat.testBit cst k then (if w.testBit ctrl then w ^^^ 2 ^ (addBase + k) else w) else w

theorem cmStep_at (ctrl addBase cst k w : Nat) :
    (cmStep ctrl addBase cst k w).testBit (addBase + k) =
      xor (w.testBit (addBase + k)) (cst.testBit k && w.testBit ctrl) := by
  unfold cmStep
  cases h1 : cst.testBit k <;> cases h2 : w.testBit ctrl <;> simp

theorem cmStep_off {ctrl addBase cst k w q : Nat} (hq : q ≠ addBase + k) :
    (cmStep ctrl addBase cst k w).testBit q = w.testBit q := by
  unfold cmStep
  split_ifs
  · rw [testBit_flip, decide_eq_false (Ne.symm hq), Bool.xor_false]
  · rfl
  · rfl

theorem cm_fold_bits {ctrl addBase n : Nat} (hctrl : ctrl < addBase ∨ addBase + n ≤ ctrl)
    (cst z : Nat) : ∀ m, m ≤ n → ∀ q,
    (foldWord (cmStep ctrl addBase cst) m z).testBit q =
      if addBase ≤ q ∧ q < addBase + m then
        xor (z.testBit q) (cst.testBit (q - addBase) && z.testBit ctrl)
      else z.testBit q := by
  intro m
  induction m with
  | zero =>
    intro _ q; rw [ite_eq_right (show ¬(addBase ≤ q ∧ q < addBase + 0) by omega)]; rfl
  | succ m ih =>
    intro hm q
    rw [foldWord_succ]
    have hc : (foldWord (cmStep ctrl addBase cst) m z).testBit ctrl = z.testBit ctrl := by
      rw [ih (by omega) ctrl, ite_eq_right (show ¬(addBase ≤ ctrl ∧ ctrl < addBase + m) by omega)]
    by_cases hq : q = addBase + m
    · subst hq
      rw [cmStep_at, hc, ih (by omega) (addBase + m),
        ite_eq_right (show ¬(addBase ≤ addBase + m ∧ addBase + m < addBase + m) by omega),
        ite_eq_left (show addBase ≤ addBase + m ∧ addBase + m < addBase + (m + 1) by omega),
        Nat.add_sub_cancel_left]
    · rw [cmStep_off hq, ih (by omega) q]
      by_cases hin : addBase ≤ q ∧ q < addBase + m
      · rw [ite_eq_left hin, ite_eq_left (show addBase ≤ q ∧ q < addBase + (m + 1) by omega)]
      · rw [ite_eq_right hin, ite_eq_right (show ¬(addBase ≤ q ∧ q < addBase + (m + 1)) by omega)]

theorem cm_fold_eq {ctrl addBase n : Nat} (hctrl : ctrl < addBase ∨ addBase + n ≤ ctrl)
    (cst z : Nat) :
    foldWord (cmStep ctrl addBase cst) n z = xorRegN z addBase n (bitN z ctrl * cst) :=
  Nat.eq_of_testBit_eq fun q ↦ by
    rw [cm_fold_bits hctrl cst z n le_rfl, testBit_xorRegN, bitN_mul_bit]

noncomputable def cmCell (dim ctrl addBase cst k : Nat) : BaseCom dim :=
  if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrl (addBase + k)) else Com.cskip

def cmGate (ctrl addBase cst k : Nat) : Gate :=
  if Nat.testBit cst k then Gate.CX ctrl (addBase + k) else Gate.I

theorem cmCell_gate (dim ctrl addBase cst k : Nat) :
    cmCell dim ctrl addBase cst k = gateCom dim (cmGate ctrl addBase cst k) := by
  unfold cmCell cmGate; cases Nat.testBit cst k <;> rfl

theorem cm_gate_bits (ctrl addBase cst k z q : Nat) :
    Gate.applyNat (cmGate ctrl addBase cst k) (Nat.testBit z) q =
      (cmStep ctrl addBase cst k z).testBit q := by
  unfold cmGate cmStep
  cases h : Nat.testBit cst k
  · rfl
  · show update (Nat.testBit z) (addBase + k)
        (xor (Nat.testBit z (addBase + k)) (Nat.testBit z ctrl)) q =
      (if z.testBit ctrl = true then z ^^^ 2 ^ (addBase + k) else z).testBit q
    by_cases hq : q = addBase + k
    · subst hq
      rw [FormalRV.Core.update_eq]
      cases hc : z.testBit ctrl <;> simp
    · rw [FormalRV.Core.update_neq _ _ _ _ hq]
      cases hc : z.testBit ctrl <;> simp [Ne.symm hq]

noncomputable def cmCom (dim ctrl addBase cst n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k ↦ Com.useq acc (cmCell dim ctrl addBase cst k)) Com.cskip

theorem cpm_pairAction (dim ctrl addBase cst n : Nat) (hc : ctrl < dim) (hfit : addBase + n ≤ dim)
    (hctrl : ctrl < addBase ∨ addBase + n ≤ ctrl) :
    PairAction (cmCom dim ctrl addBase cst n) id
      (fun z ↦ word dim (xorRegN z addBase n (bitN z ctrl * cst))) := by
  have hloop := PairAction.range (cmCell dim ctrl addBase cst) (cmStep ctrl addBase cst) n
    (fun k hk ↦ by
      rw [cmCell_gate]
      refine gate_pairAction dim _ ?_ _ (fun z q _ ↦ cm_gate_bits ctrl addBase cst k z q)
      unfold cmGate
      split
      · exact ⟨hc, by omega, by omega⟩
      · show 0 < dim; omega)
    (fun k z hk hz ↦ by
      unfold cmStep
      split_ifs
      · exact xor_pow_lt hz (by omega)
      · exact hz
      · exact hz)
  exact hloop.congr (fun z _ ↦ by rw [cm_fold_eq hctrl])

theorem cpm_Q (F : Nat) (c : Ctx) {dim ctrl addBase cst n : Nat}
    (hc : Binds c (cpmBinds dim ctrl addBase cst n)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) cpmE =
      (xorRegN z addBase n (bitN z ctrl * cst) : ℂ) := by
  have h := hc.word (by simp) g z
  have vz := fun fu ↦ valN_var newDefs fu _ _ _ (wordVar c g z)
  exact xorReg_value newDefs new_xorReg_lookup new_setReg_lookup new_getReg_lookup F _ _ _ _ _
    z addBase n _ (vz _)
    (valN_var _ _ _ _ _ (h.get "addBase" addBase)) (valN_var _ _ _ _ _ (h.get "n" n))
    (evalF_mul_nat _ _ _ _ _ _ _
      (bit_value_gen newDefs new_bit_lookup (F + 1) _ _ _ z ctrl (vz _)
        (valN_var _ _ _ _ _ (h.get "ctrlIdx" ctrl)))
      (valN_var _ _ _ _ _ (h.get "cst" cst)))

structure CpmGeom (dim ctrl addBase n : Nat) : Prop where
  hctrl : ctrl < dim
  fit : addBase + n ≤ dim
  apart : ctrl < addBase ∨ addBase + n ≤ ctrl

theorem cpm_req (F : Nat) (c : Ctx) {dim ctrl addBase cst n : Nat}
    (hc : Binds c (cpmBinds dim ctrl addBase cst n)) (G : CpmGeom dim ctrl addBase n) :
    SProp'.holds newDefs F c newCPM.requires := by
  rw [cpm_requires]
  have vc := valN_var newDefs F c _ _ (hc.get "ctrlIdx" ctrl)
  have vd := valN_var newDefs F c _ _ (hc.get "dim" dim)
  have va := valN_var newDefs F c _ _ (hc.get "addBase" addBase)
  have vn := valN_var newDefs F c _ _ (hc.get "n" n)
  refine ⟨holds_lt _ _ _ _ _ _ _ vc vd G.hctrl,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vn) vd G.fit, ?_⟩
  rcases G.apart with h | h
  · exact Or.inl (holds_lt _ _ _ _ _ _ _ vc va h)
  · exact Or.inr (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vn) vc h)

theorem cpm_geom (F : Nat) (c : Ctx) {dim ctrl addBase cst n : Nat}
    (hc : Binds c (cpmBinds dim ctrl addBase cst n))
    (hr : SProp'.holds newDefs F c newCPM.requires) : CpmGeom dim ctrl addBase n := by
  rw [cpm_requires] at hr
  have vc := valN_var newDefs F c _ _ (hc.get "ctrlIdx" ctrl)
  have vd := valN_var newDefs F c _ _ (hc.get "dim" dim)
  have va := valN_var newDefs F c _ _ (hc.get "addBase" addBase)
  have vn := valN_var newDefs F c _ _ (hc.get "n" n)
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨lt_of_holds _ _ _ _ _ _ _ vc vd h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vn) vd h2, ?_⟩
  rcases h3 with h | h
  · exact Or.inl (lt_of_holds _ _ _ _ _ _ _ vc va h)
  · exact Or.inr (le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vn) vc h)

/-- The new full-state `cPrepMasked` row, from the leaf's own gates. -/
theorem cpm_block (F dim ctrl addBase cst n : Nat) (c : Ctx)
    (hc : Binds c (cpmBinds dim ctrl addBase cst n)) :
    Block newCPM newDefs (F + 3) c dim (cmCom dim ctrl addBase cst n) := by
  apply block_of_pairAction newCPM newDefs (F + 3) dim c _ (.var "z") cpmE id
    (fun z ↦ xorRegN z addBase n (bitN z ctrl * cst)) cpm_binders cpm_assumes cpm_ensures
    (hc.get "dim" dim) (cpc_P _ c) (cpm_Q F c hc)
  intro g hreq
  have G := cpm_geom _ _ (hc.amp g) hreq
  exact cpm_pairAction dim ctrl addBase cst n G.hctrl G.fit G.apart

/-- The parsed `cPrepMasked` call meets its full-state row. -/
theorem cpm_parsedCall (F G dim ctrl addBase cst n : Nat) (c : Ctx)
    (hc : Binds c (cpmBinds dim ctrl addBase cst n)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cPrepMasked" [GExpr.lit ctrl, GExpr.lit addBase, GExpr.lit cst,
          GExpr.lit n] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCPM newDefs (F + 3) c dim C :=
  ⟨_, cPrepMasked_lower dim ctrl addBase cst n G env venv, cpm_block F dim ctrl addBase cst n c hc⟩

/-- the `cPrepMasked` row's action, read from the row alone -/
theorem cpm_rowAction (F dim ctrl addBase cst n : Nat) (c : Ctx)
    (hc : Binds c (cpmBinds dim ctrl addBase cst n)) (G : CpmGeom dim ctrl addBase n)
    (C : BaseCom dim) (hrow : Block newCPM newDefs (F + 3) c dim C) :
    PairAction C id (fun z ↦ word dim (xorRegN z addBase n (bitN z ctrl * cst))) :=
  pairAction_of_block newCPM newDefs (F + 3) dim c C (.var "z") cpmE id _ cpm_binders
    cpm_assumes cpm_ensures (hc.get "dim" dim) (cpc_P _ c) (cpm_Q F c hc)
    (fun g ↦ cpm_req _ _ (hc.amp g) G) hrow

#verify_clean cpc_parsedCall
#verify_clean cpc_rowAction
#verify_clean cpm_parsedCall
#verify_clean cpm_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
