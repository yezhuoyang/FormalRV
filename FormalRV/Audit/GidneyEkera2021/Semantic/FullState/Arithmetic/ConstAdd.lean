import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.PrepConst

/-!
# Full-state rows of `addConstInto` and `ctrlAddConst`

This module parses the `addConstInto` and `ctrlAddConst` gadgets of `GE2021.prog` and proves their
full-state rows from their callees' rows only. Both gadgets prepare a constant, add it and unprepare it;
each callee enters through its parsed call theorem and its row's action, and the composite is register
arithmetic on the spec words (`prep_add_unprep`, using `const_add_word`). The exported results are
`aci_parsedCall`, `aci_rowAction`, `cac_parsedCall` and `cac_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `addConstInto` and `ctrlAddConst` from their callees' rows only

Both are prep, add, unprep. Each callee is used through its parsed call theorem and its row's
action; the composite is `const_add_word`, register arithmetic on the spec words. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open GEWordContract

qparmspec_def newACI from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "addConstInto"

qparmspec_def newCAC from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "ctrlAddConst"

theorem new_addConst_lookup : newDefs.find? (fun p => p.1 == "addConstWord") =
    some ("addConstWord", { params := ["bits", "cst", "accBase", "z"], body := addConstBody }) :=
  rfl

/-- the input word with the work band and carry cleared: `setReg(z, addBase, bits + 1, 0)` -/
def zeroP : SExpr :=
  .app "setReg" [.var "z", .var "addBase", (SExpr.var "bits").add (.lit 1), .lit 0]

def aciQ : SExpr := .app "addConstWord" [.var "bits", .var "cst", .var "accBase", zeroP]

def cacQ : SExpr :=
  .app "addConstWord"
    [.var "bits", SExpr.mul (.app "bit" [.var "z", .var "ctrlIdx"]) (.var "cst"),
      .var "accBase", zeroP]

theorem aci_binders : newACI.binders = [("α", none)] := rfl
theorem aci_assumes : newACI.assumes = some { ket := fullKet zeroP } := rfl
theorem aci_ensures : newACI.ensures = some { ket := fullKet aciQ } := rfl
theorem aci_requires : newACI.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "bits")).and
      ((SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "bits"))
          (SExpr.var "addBase")).and
        (SProp'.cmp CmpOp.le (((SExpr.var "addBase").add (SExpr.var "bits")).add (SExpr.lit 1))
          (SExpr.var "dim"))) := rfl

theorem cac_binders : newCAC.binders = [("α", none)] := rfl
theorem cac_assumes : newCAC.assumes = some { ket := fullKet zeroP } := rfl
theorem cac_ensures : newCAC.ensures = some { ket := fullKet cacQ } := rfl
theorem cac_requires : newCAC.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "bits")).and
      ((SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "bits"))
          (SExpr.var "addBase")).and
        ((SProp'.cmp CmpOp.le (((SExpr.var "addBase").add (SExpr.var "bits")).add (SExpr.lit 1))
            (SExpr.var "dim")).and
          ((SProp'.cmp CmpOp.lt (SExpr.var "ctrlIdx") (SExpr.var "dim")).and
            (((SProp'.cmp CmpOp.lt (SExpr.var "ctrlIdx") (SExpr.var "accBase")).or
                (SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "bits"))
                  (SExpr.var "ctrlIdx"))).and
              ((SProp'.cmp CmpOp.lt (SExpr.var "ctrlIdx") (SExpr.var "addBase")).or
                (SProp'.cmp CmpOp.le
                  (((SExpr.var "addBase").add (SExpr.var "bits")).add (SExpr.lit 1))
                  (SExpr.var "ctrlIdx"))))))) := rfl

abbrev aciBinds (dim bits cst acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("accBase", acc), ("addBase", add)]

abbrev cacBinds (dim bits cst ctrl acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("ctrlIdx", ctrl), ("accBase", acc),
    ("addBase", add)]

theorem zeroP_value (F : Nat) (c : Ctx) {z bits add : Nat} (hz : c.lookupVar "z" = (z : ℂ))
    (hb : c.lookupVar "bits" = (bits : ℂ)) (ha : c.lookupVar "addBase" = (add : ℂ)) :
    SExpr.evalF newDefs (F + 1) c zeroP = (setRegN z add (bits + 1) 0 : ℂ) :=
  setReg_value newDefs new_setReg_lookup F c _ _ _ _ z add (bits + 1) 0 (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ ha) (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _)

/-! ### The composite, as register arithmetic over the callees' rows -/

theorem work_clear {bits add : Nat} (z : Nat) :
    getRegN (setRegN z add (bits + 1) 0) add bits = 0 ∧
      getRegN (setRegN z add (bits + 1) 0) (add + bits) 1 = 0 :=
  ⟨getRegN_setRegN_zero_sub ⟨le_rfl, by omega⟩, getRegN_setRegN_zero_sub ⟨by omega, by omega⟩⟩

theorem xor_carry_clean {bits add : Nat} (z v : Nat) :
    setRegN (xorRegN (setRegN z add (bits + 1) 0) add bits v) (add + bits) 1 0 =
      xorRegN (setRegN z add (bits + 1) 0) add bits v :=
  setRegN_eq_self (by
    unfold xorRegN
    rw [getRegN_setRegN_off (Or.inr le_rfl), (work_clear z).2]
    rfl)

/-- prep (`xorRegN … mw`), add (the `relocAdder` row), unprep (`xorRegN … mw`) is a constant
add of `mw` into the accumulator, when the unprep reads the same mask as the prep. -/
theorem prep_add_unprep {dim bits acc add : Nat} (L : Layout dim bits acc add) (mw : Nat → Nat)
    {C₁ C₂ C₃ : BaseCom dim}
    (p1 : PairAction C₁ id (fun z ↦ word dim (xorRegN z add bits (mw z))))
    (p2 : PairAction C₂ (fun z ↦ setRegN z (add + bits) 1 0)
      (fun z ↦ word dim (addN bits acc add (setRegN z (add + bits) 1 0))))
    (p3 : PairAction C₃ id (fun z ↦ word dim (xorRegN z add bits (mw z))))
    (hm : ∀ z, mw (addN bits acc add (setRegN (xorRegN (setRegN z add (bits + 1) 0) add bits
        (mw (setRegN z add (bits + 1) 0))) (add + bits) 1 0)) = mw (setRegN z add (bits + 1) 0)) :
    PairAction (Com.useq C₁ (Com.useq C₂ C₃)) (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits (mw (setRegN z add (bits + 1) 0)) acc
        (setRegN z add (bits + 1) 0))) := by
  have hsep := L.sep; have hfit := L.fits
  have h1 := (p1.pre (fun z ↦ setRegN z add (bits + 1) 0)
    (fun z hz ↦ setRegN_lt hz (by omega))).congr
    (out' := fun z ↦ word dim (setRegN (xorRegN (setRegN z add (bits + 1) 0) add bits
      (mw (setRegN z add (bits + 1) 0))) (add + bits) 1 0))
    (fun z _ ↦ by simp only [xor_carry_clean])
  have h23 := PairAction.seq (inp₂ := id)
    (fun z ↦ addN bits acc add (setRegN z (add + bits) 1 0)) p2 p3
    (fun z hz ↦ by unfold addN; exact setRegN_lt (setRegN_lt hz (by omega)) (by omega))
  have h := PairAction.seq (inp₂ := fun z ↦ setRegN z (add + bits) 1 0)
    (fun z ↦ xorRegN (setRegN z add (bits + 1) 0) add bits (mw (setRegN z add (bits + 1) 0)))
    h1 h23 (fun z hz ↦ by unfold xorRegN; exact setRegN_lt (setRegN_lt hz (by omega)) (by omega))
  refine h.congr (fun z _ ↦ ?_)
  simp only [hm z, const_add_word hsep _ _ (work_clear z).1 (work_clear z).2]

/-! ### `addConstInto` -/

theorem aci_P (F : Nat) (c : Ctx) {dim bits cst acc add : Nat}
    (hc : Binds c (aciBinds dim bits cst acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) zeroP =
      (setRegN z add (bits + 1) 0 : ℂ) := by
  have h := hc.word (by simp) g z
  exact zeroP_value (F + 2) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add)

theorem aci_Q (F : Nat) (c : Ctx) {dim bits cst acc add : Nat}
    (hc : Binds c (aciBinds dim bits cst acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) aciQ =
      (addConstN bits cst acc (setRegN z add (bits + 1) 0) : ℂ) := by
  have h := hc.word (by simp) g z
  exact addConst_value newDefs new_addConst_lookup new_setReg_lookup new_getReg_lookup F _
    _ _ _ _ bits cst acc _ (valN_var _ _ _ _ _ (h.get "bits" bits))
    (valN_var _ _ _ _ _ (h.get "cst" cst)) (valN_var _ _ _ _ _ (h.get "accBase" acc))
    (zeroP_value (F + 1) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add))

theorem aci_layout (F : Nat) (c : Ctx) {dim bits cst acc add : Nat}
    (hc : Binds c (aciBinds dim bits cst acc add))
    (hr : SProp'.holds newDefs F c newACI.requires) : Layout dim bits acc add := by
  rw [aci_requires] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm h3⟩

theorem chainCtx_bind (c : Ctx) (dim n acc add : Nat) :
    ChainCtx (bindCtx c [("dim", dim), ("n", n), ("accBase", acc), ("addBase", add)])
      dim n acc add := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [bindCtx, Ctx.lookupVar]

/-- **`addConstInto` FROM ITS THREE CALLS' ROWS.** -/
theorem aci_parsedCall (F dim bits cst acc add : Nat) (c : Ctx)
    (hc : Binds c (aciBinds dim bits cst acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 12) env
        (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newACI newDefs (F + 3) c dim C := by
  have hb : Binds (bindCtx c (cpcBinds dim add cst bits)) (cpcBinds dim add cst bits) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := cpc_parsedCall F (F + 6) dim add cst bits _ hb aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := adder_parsedCall F dim bits acc add _ (chainCtx_bind c dim bits acc add)
    aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := cpc_parsedCall F (F + 5) dim add cst bits _ hb aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 12) env
        (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit acc, GExpr.lit add]
          MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 10) env
            (Circ.call "cPrepConst" [GExpr.lit add, GExpr.lit cst, GExpr.lit bits] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 9) env
              (Circ.call "relocAdder" [GExpr.lit bits, GExpr.lit acc, GExpr.lit add]
                MapExpr.idM))
            (elabAt geGadgets aenv (F + 9) env
              (Circ.call "cPrepConst" [GExpr.lit add, GExpr.lit cst, GExpr.lit bits]
                MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairAction newACI newDefs (F + 3) dim c _ zeroP aciQ
      (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ addConstN bits cst acc (setRegN z add (bits + 1) 0))
      aci_binders aci_assumes aci_ensures (hc.get "dim" dim) (aci_P F c hc) (aci_Q F c hc)
    intro g hreq
    have L := aci_layout _ _ (hc.amp g) hreq
    have hfit := L.fits
    exact prep_add_unprep L (fun _ ↦ cst)
      (cpc_rowAction F dim add cst bits _ hb (by omega) C₁ hr₁)
      (adder_rowAction F dim bits acc add _ (chainCtx_bind c dim bits acc add) L C₂ hr₂)
      (cpc_rowAction F dim add cst bits _ hb (by omega) C₃ hr₃) (fun _ ↦ rfl)

/-! ### `ctrlAddConst` -/

structure CacGeom (dim bits ctrl acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hctrl : ctrl < dim
  hacc : ctrl < acc ∨ acc + bits ≤ ctrl
  hadd : ctrl < add ∨ add + bits + 1 ≤ ctrl

theorem cac_geom (F : Nat) (c : Ctx) {dim bits cst ctrl acc add : Nat}
    (hc : Binds c (cacBinds dim bits cst ctrl acc add))
    (hr : SProp'.holds newDefs F c newCAC.requires) : CacGeom dim bits ctrl acc add := by
  rw [cac_requires] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  have vc := valN_var newDefs F c _ _ (hc.get "ctrlIdx" ctrl)
  have vtop := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb) (evalF_lit_any newDefs F c 1)
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h1,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h2,
      le_of_holds _ _ _ _ _ _ _ vtop vm h3⟩, lt_of_holds _ _ _ _ _ _ _ vc vm h4, ?_, ?_⟩
  · rcases h5 with h | h
    · exact Or.inl (lt_of_holds _ _ _ _ _ _ _ vc va h)
    · exact Or.inr (le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vc h)
  · rcases h6 with h | h
    · exact Or.inl (lt_of_holds _ _ _ _ _ _ _ vc vd h)
    · exact Or.inr (le_of_holds _ _ _ _ _ _ _ vtop vc h)

theorem cac_Q (F : Nat) (c : Ctx) {dim bits cst ctrl acc add : Nat}
    (hc : Binds c (cacBinds dim bits cst ctrl acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) cacQ =
      (addConstN bits (bitN z ctrl * cst) acc (setRegN z add (bits + 1) 0) : ℂ) := by
  have h := hc.word (by simp) g z
  have vz := fun fu ↦ valN_var newDefs fu _ _ _ (wordVar c g z)
  exact addConst_value newDefs new_addConst_lookup new_setReg_lookup new_getReg_lookup F _
    _ _ _ _ bits _ acc _ (valN_var _ _ _ _ _ (h.get "bits" bits))
    (evalF_mul_nat _ _ _ _ _ _ _
      (bit_value_gen newDefs new_bit_lookup (F + 1) _ _ _ z ctrl (vz _)
        (valN_var _ _ _ _ _ (h.get "ctrlIdx" ctrl)))
      (valN_var _ _ _ _ _ (h.get "cst" cst)))
    (valN_var _ _ _ _ _ (h.get "accBase" acc))
    (zeroP_value (F + 1) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add))

theorem cac_P (F : Nat) (c : Ctx) {dim bits cst ctrl acc add : Nat}
    (hc : Binds c (cacBinds dim bits cst ctrl acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) zeroP =
      (setRegN z add (bits + 1) 0 : ℂ) := by
  have h := hc.word (by simp) g z
  exact zeroP_value (F + 2) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add)

theorem cac_req (F : Nat) (c : Ctx) {dim bits cst ctrl acc add : Nat}
    (hc : Binds c (cacBinds dim bits cst ctrl acc add)) (G : CacGeom dim bits ctrl acc add) :
    SProp'.holds newDefs F c newCAC.requires := by
  rw [cac_requires]
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  have vc := valN_var newDefs F c _ _ (hc.get "ctrlIdx" ctrl)
  have vtop := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb) (evalF_lit_any newDefs F c 1)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb G.L.positive,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.L.sep,
    holds_le _ _ _ _ _ _ _ vtop vm G.L.fits, holds_lt _ _ _ _ _ _ _ vc vm G.hctrl, ?_, ?_⟩
  · rcases G.hacc with h | h
    · exact Or.inl (holds_lt _ _ _ _ _ _ _ vc va h)
    · exact Or.inr (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vc h)
  · rcases G.hadd with h | h
    · exact Or.inl (holds_lt _ _ _ _ _ _ _ vc vd h)
    · exact Or.inr (holds_le _ _ _ _ _ _ _ vtop vc h)

/-- **`ctrlAddConst` FROM ITS THREE CALLS' ROWS.** -/
theorem cac_parsedCall (F dim bits cst ctrl acc add : Nat) (c : Ctx)
    (hc : Binds c (cacBinds dim bits cst ctrl acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 12) env
        (Circ.call "ctrlAddConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit ctrl,
          GExpr.lit acc, GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCAC newDefs (F + 3) c dim C := by
  have hb : Binds (bindCtx c (cpmBinds dim ctrl add cst bits))
      (cpmBinds dim ctrl add cst bits) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := cpm_parsedCall F (F + 6) dim ctrl add cst bits _ hb aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := adder_parsedCall F dim bits acc add _ (chainCtx_bind c dim bits acc add)
    aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := cpm_parsedCall F (F + 5) dim ctrl add cst bits _ hb aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 12) env
        (Circ.call "ctrlAddConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit ctrl,
          GExpr.lit acc, GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 10) env
            (Circ.call "cPrepMasked" [GExpr.lit ctrl, GExpr.lit add, GExpr.lit cst,
              GExpr.lit bits] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 9) env
              (Circ.call "relocAdder" [GExpr.lit bits, GExpr.lit acc, GExpr.lit add]
                MapExpr.idM))
            (elabAt geGadgets aenv (F + 9) env
              (Circ.call "cPrepMasked" [GExpr.lit ctrl, GExpr.lit add, GExpr.lit cst,
                GExpr.lit bits] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairAction newCAC newDefs (F + 3) dim c _ zeroP cacQ
      (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ addConstN bits (bitN z ctrl * cst) acc (setRegN z add (bits + 1) 0))
      cac_binders cac_assumes cac_ensures (hc.get "dim" dim)
      (cac_P F c hc) (cac_Q F c hc)
    intro g hreq
    have G := cac_geom _ _ (hc.amp g) hreq
    have L := G.L
    have hfit := L.fits
    have hsep := L.sep
    have GM : CpmGeom dim ctrl add bits :=
      ⟨G.hctrl, by omega, by rcases G.hadd with h | h <;> omega⟩
    have hA := G.hacc
    have hD := G.hadd
    have pa := prep_add_unprep L (fun w ↦ bitN w ctrl * cst)
      (cpm_rowAction F dim ctrl add cst bits _ hb GM C₁ hr₁)
      (adder_rowAction F dim bits acc add _ (chainCtx_bind c dim bits acc add) L C₂ hr₂)
      (cpm_rowAction F dim ctrl add cst bits _ hb GM C₃ hr₃)
      (fun z ↦ by
        simp only [addN, xorRegN]
        rw [bitN_setRegN_off (by omega : ctrl < acc ∨ acc + bits ≤ ctrl),
          bitN_setRegN_off (by omega : ctrl < add + bits ∨ add + bits + 1 ≤ ctrl),
          bitN_setRegN_off (by omega : ctrl < add ∨ add + bits ≤ ctrl)])
    refine pa.congr (fun z _ ↦ ?_)
    simp only [bitN_setRegN_off (by omega : ctrl < add ∨ add + (bits + 1) ≤ ctrl)]

/-- the `addConstInto` row's action, read from the row alone -/
theorem aci_req (F : Nat) (c : Ctx) {dim bits cst acc add : Nat}
    (hc : Binds c (aciBinds dim bits cst acc add)) (L : Layout dim bits acc add) :
    SProp'.holds newDefs F c newACI.requires := by
  rw [aci_requires]
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb L.positive,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm L.fits⟩

theorem aci_rowAction (F dim bits cst acc add : Nat) (c : Ctx)
    (hc : Binds c (aciBinds dim bits cst acc add)) (L : Layout dim bits acc add)
    (C : BaseCom dim) (hrow : Block newACI newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits cst acc (setRegN z add (bits + 1) 0))) :=
  pairAction_of_block newACI newDefs (F + 3) dim c C zeroP aciQ _ _ aci_binders aci_assumes
    aci_ensures (hc.get "dim" dim) (aci_P F c hc) (aci_Q F c hc)
    (fun g ↦ aci_req _ _ (hc.amp g) L) hrow

/-- the `ctrlAddConst` row's action, read from the row alone -/
theorem cac_rowAction (F dim bits cst ctrl acc add : Nat) (c : Ctx)
    (hc : Binds c (cacBinds dim bits cst ctrl acc add)) (G : CacGeom dim bits ctrl acc add)
    (C : BaseCom dim) (hrow : Block newCAC newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits (bitN z ctrl * cst) acc (setRegN z add (bits + 1) 0))) :=
  pairAction_of_block newCAC newDefs (F + 3) dim c C zeroP cacQ _ _ cac_binders cac_assumes
    cac_ensures (hc.get "dim" dim) (cac_P F c hc) (cac_Q F c hc)
    (fun g ↦ cac_req _ _ (hc.amp g) G) hrow

#verify_clean aci_parsedCall
#verify_clean aci_rowAction
#verify_clean cac_rowAction
#verify_clean cac_parsedCall

end GEFullStatePilot
