import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.HoldCtrl

/-!
# Full-state row of `mulInPlaceConst` from its callees' rows

This module parses the `mulInPlaceConst` gadget of `GE2021.prog` and proves its row from its three
callees' rows: a multiply-accumulate by `cst` into the cleared accumulator, the swap, and a
multiply-accumulate by `-cstInv`, composed through `mul_inplace_tail` at `low = bits`. The program
never calls this gadget; its row (`mip_parsedCall`, `mip_rowAction`) is proved all the same.
-/

set_option autoImplicit false

/-! ## `mulInPlaceConst` from its three callees' rows only

`x = getReg(z, regBase, bits)`. The multiply-accumulate by `cst` writes `cst·x` into the cleared
accumulator, the swap exchanges the two registers, and the multiply-accumulate by `-cstInv`
clears the accumulator again: `mul_inplace_tail`, shared with `mulFromLowConst`, at `low = bits`.
The program never calls this gadget; its row is proved all the same. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def newMIP from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "mulInPlaceConst"

/-- at `low = bits` the prepared word is the word with accumulator and work band cleared -/
theorem mulPrep_full (bits reg acc add z : Nat) :
    mulPrepN bits bits reg acc add z = setRegN (setRegN z acc bits 0) add (bits + 1) 0 := by
  unfold mulPrepN
  rw [setRegN_eq_self (Nat.mod_eq_of_lt (getRegN_lt z reg bits)).symm]

def mipP : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "accBase", .var "bits", .lit 0], .var "addBase",
    (SExpr.var "bits").add (.lit 1), .lit 0]

def mipQ : SExpr :=
  .app "setReg" [mipP, .var "regBase", .var "bits",
    SExpr.mul (.var "cst") (.app "getReg" [.var "z", .var "regBase", .var "bits"])]

theorem mip_binders : newMIP.binders = [("α", none)] := rfl
theorem mip_assumes : newMIP.assumes = some { ket := fullKet mipP } := rfl
theorem mip_ensures : newMIP.ensures = some { ket := fullKet mipQ } := rfl

abbrev mipBinds (dim bits cst cstInv reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("cstInv", cstInv), ("regBase", reg),
    ("accBase", acc), ("addBase", add)]

theorem mipP_value (F : Nat) (c : Ctx) {dim bits cst cstInv reg acc add : Nat}
    (hc : Binds c (mipBinds dim bits cst cstInv reg acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 2) ((ampCtx c g).withVar "z" (z : ℂ)) mipP =
      (setRegN (setRegN z acc bits 0) add (bits + 1) 0 : ℂ) := by
  have h := hc.word (by simp) g z
  have v := fun (s : String) (x : Nat) (hs : ((ampCtx c g).withVar "z" (z : ℂ)).lookupVar s =
    (x : ℂ)) (fu : Nat) ↦ valN_var newDefs fu _ s x hs
  exact setReg_value newDefs new_setReg_lookup (F + 1) _ _ _ _ _ _ add (bits + 1) 0
    (setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z acc bits 0 (v _ _ (wordVar c g z) _)
      (v _ _ (h.get "accBase" acc) _) (v _ _ (h.get "bits" bits) _) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "addBase" add) _)
    (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "bits" bits) _) (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _)

theorem mipQ_value (F : Nat) (c : Ctx) {dim bits cst cstInv reg acc add : Nat}
    (hc : Binds c (mipBinds dim bits cst cstInv reg acc add)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 3) ((ampCtx c g).withVar "z" (z : ℂ)) mipQ =
      (setRegN (setRegN (setRegN z acc bits 0) add (bits + 1) 0) reg bits
        (cst * getRegN z reg bits) : ℂ) := by
  have h := hc.word (by simp) g z
  have v := fun (s : String) (x : Nat) (hs : ((ampCtx c g).withVar "z" (z : ℂ)).lookupVar s =
    (x : ℂ)) (fu : Nat) ↦ valN_var newDefs fu _ s x hs
  exact setReg_value newDefs new_setReg_lookup (F + 2) _ _ _ _ _ _ reg bits _
    (mipP_value F c hc g z) (v _ _ (h.get "regBase" reg) _) (v _ _ (h.get "bits" bits) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ (h.get "cst" cst) _)
      (getReg_value newDefs new_getReg_lookup (F + 1) _ _ _ _ z reg bits
        (v _ _ (wordVar c g z) _) (v _ _ (h.get "regBase" reg) _) (v _ _ (h.get "bits" bits) _)))

structure MipGeom (dim bits cst cstInv reg acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hinv : cst * cstInv % 2 ^ bits = 1
  hci : cstInv < 2 ^ bits
  hcst : cst < 2 ^ bits
  hra : reg + bits ≤ acc

theorem mip_geom (F : Nat) (c : Ctx) {dim bits cst cstInv reg acc add : Nat}
    (hc : Binds c (mipBinds dim bits cst cstInv reg acc add))
    (hr : SProp'.holds newDefs F c newMIP.requires) :
    MipGeom dim bits cst cstInv reg acc add := by
  obtain ⟨h1, h4, h5, h6, h7, h8, h9⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cst" cst)
  have vi := v _ _ (hc.get "cstInv" cstInv)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  exact ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h1,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h8,
      le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
        (evalF_lit_any _ _ _ _)) vm h9⟩,
    eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vc vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) h4,
    lt_of_holds _ _ _ _ _ _ _ vi vM h5,
    lt_of_holds _ _ _ _ _ _ _ vc vM h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va h7⟩

theorem mip_req (F : Nat) (c : Ctx) {dim bits cst cstInv reg acc add : Nat}
    (hc : Binds c (mipBinds dim bits cst cstInv reg acc add))
    (G : MipGeom dim bits cst cstInv reg acc add) :
    SProp'.holds newDefs F c newMIP.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vb := v _ _ (hc.get "bits" bits)
  have vc := v _ _ (hc.get "cst" cst)
  have vi := v _ _ (hc.get "cstInv" cstInv)
  have vr := v _ _ (hc.get "regBase" reg)
  have va := v _ _ (hc.get "accBase" acc)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  have vM := valN_pow newDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _) vb
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb G.L.positive,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vc vi) vM
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) G.hinv,
    holds_lt _ _ _ _ _ _ _ vi vM G.hci,
    holds_lt _ _ _ _ _ _ _ vc vM G.hcst,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vb) va G.hra,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm G.L.fits⟩

/-- **`mulInPlaceConst` from its three calls' rows.** -/
theorem mip_parsedCall (F dim bits cst cstInv reg acc add : Nat) (c : Ctx)
    (hc : Binds c (mipBinds dim bits cst cstInv reg acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 17) env
        (Circ.call "mulInPlaceConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit cstInv,
          GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some C
      ∧ Block newMIP newDefs (F + 3) c dim C := by
  have h1 : Binds (bindCtx c (macBinds dim bits cst reg acc add))
      (macBinds dim bits cst reg acc add) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase"
      dim bits 1 reg 1 acc)) (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase"
      dim bits 1 reg 1 acc) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h3 : Binds (bindCtx c (macBinds dim bits ((2 ^ bits - cstInv) % 2 ^ bits) reg acc add))
      (macBinds dim bits ((2 ^ bits - cstInv) % 2 ^ bits) reg acc add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := mac_parsedCall (F + 1) dim bits cst reg acc add _ h1 aenv env venv
  obtain ⟨C₂, hl₂, hr₂⟩ := sw_parsedCall (F + 8) dim bits reg 1 acc 1 _ h2 aenv env venv
  obtain ⟨C₃, hl₃, hr₃⟩ := mac_parsedCall F dim bits ((2 ^ bits - cstInv) % 2 ^ bits) reg acc add
    _ h3 aenv env venv
  refine ⟨Com.useq C₁ (Com.useq C₂ C₃), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 17) env
        (Circ.call "mulInPlaceConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit cstInv,
          GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 15) env
            (Circ.call "mulAccConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit reg,
              GExpr.lit acc, GExpr.lit add] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 14) env
              (Circ.call "accYSwapG" [GExpr.lit bits, GExpr.lit reg, GExpr.lit 1,
                GExpr.lit acc, GExpr.lit 1] MapExpr.idM))
            (elabAt geGadgets aenv (F + 14) env
              (Circ.call "mulAccConst"
                [GExpr.lit bits, GExpr.lit ((2 ^ bits - cstInv) % 2 ^ bits),
                 GExpr.lit reg, GExpr.lit acc, GExpr.lit add] MapExpr.idM))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂ hl₃)
  · apply block_of_pairAction newMIP newDefs (F + 3) dim c _ mipP mipQ
      (fun z ↦ setRegN (setRegN z acc bits 0) add (bits + 1) 0)
      (fun z ↦ setRegN (setRegN (setRegN z acc bits 0) add (bits + 1) 0) reg bits
        (cst * getRegN z reg bits))
      mip_binders mip_assumes mip_ensures (hc.get "dim" dim)
      (fun g z ↦ by
        have := mipP_value (F + 1) c hc g z
        rwa [show F + 1 + 2 = F + 3 by omega] at this)
      (mipQ_value F c hc)
    intro g hreq
    have G := mip_geom _ _ (hc.amp g) hreq
    have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra
    have SG : StridedGeom dim bits reg 1 acc 1 :=
      ⟨Nat.one_pos, Nat.one_pos, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    have p1 := mac_rowAction (F + 1) dim bits cst reg acc add _ h1 ⟨G.L, hra⟩ C₁ hr₁
    have p2 := sw_rowAction (F + 8) dim bits reg 1 acc 1 _ h2 SG C₂ hr₂
    have p3 := mac_rowAction F dim bits _ reg acc add _ h3 ⟨G.L, hra⟩ C₃ hr₃
    have q1 := (p1.precomp (fun z ↦ setRegN z acc bits 0)
      (fun z hz ↦ setRegN_lt hz (by omega))).congr
      (out' := fun z ↦ word dim (addConstN bits (cst * getRegN z reg bits) acc
        (mulPrepN bits bits reg acc add z))) (fun z _ ↦ by
          rw [getRegN_setRegN_off (show reg + bits ≤ acc ∨ acc + bits ≤ reg by omega),
            mulPrep_full])
    have q := mul_inplace_tail G.L hra le_rfl G.hinv G.hci C₁ C₂ C₃
      (q1.congr_inp (fun z _ ↦ (mulPrep_full bits reg acc add z).symm)) p2 p3
    refine (q.congr_inp (fun z _ ↦ mulPrep_full bits reg acc add z)).congr (fun z _ ↦ ?_)
    rw [mulPrep_full]

/-- the `mulInPlaceConst` row's action, read from the row alone -/
theorem mip_rowAction (F dim bits cst cstInv reg acc add : Nat) (c : Ctx)
    (hc : Binds c (mipBinds dim bits cst cstInv reg acc add))
    (G : MipGeom dim bits cst cstInv reg acc add)
    (C : BaseCom dim) (hrow : Block newMIP newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN (setRegN z acc bits 0) add (bits + 1) 0)
      (fun z ↦ word dim (setRegN (setRegN (setRegN z acc bits 0) add (bits + 1) 0) reg bits
        (cst * getRegN z reg bits))) :=
  pairAction_of_block newMIP newDefs (F + 3) dim c C mipP mipQ _ _ mip_binders mip_assumes
    mip_ensures (hc.get "dim" dim)
    (fun g z ↦ by
      have := mipP_value (F + 1) c hc g z
      rwa [show F + 1 + 2 = F + 3 by omega] at this)
    (mipQ_value F c hc) (fun g ↦ mip_req _ _ (hc.amp g) G) hrow

#verify_clean mulPrep_full
#verify_clean mip_parsedCall
#verify_clean mip_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
