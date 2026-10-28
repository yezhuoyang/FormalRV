import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Coset

/-!
# Full-state row of the `copyWindowTo` leaf

This module parses the `copyWindowTo` gadget of `GE2021.prog` and proves its full-state row from its own
gates: the leaf's `CX` trips copy window `j` of the exponent register onto the address register
(`cw_fold_eq`, `cw_pairAction`). The row keeps the source's recursive `copyWindow` define, whose value is
the canonical table's (`cw_transfer`). The results are `cw_block`, `cw_parsedCall` and `cw_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The `copyWindowTo` leaf under its full-state row

The leaf's `CX` trips copy window `j` of the exponent register onto the address register. Its row
keeps the source's recursive `copyWindow` define; the proposed table has the same text for the
five names it reaches, so its value is the canonical table's. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr)
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs copyWindowN
  testBit_copyWindowN_at testBit_copyWindowN_off ge_copySrc_value ge_copyTgt_value
  ge_copyWindow_value ge_copySrc_lookup ge_copyTgt_lookup ge_xorBitAt_lookup
  ge_copyWindow_lookup)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (ge_bit_lookup)
open GEWordContract

qparmspec_def newCW from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "copyWindowTo"

/-! ### The define values, from the canonical table -/

def cwNames : List String := ["copyWindow", "xorBitAt", "bit", "copySrc", "copyTgt"]

theorem cw_agree : DefAgreeOn geDefs newDefs cwNames := by
  intro nm hnm
  simp only [cwNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cw_closed : DefClosedOn geDefs cwNames := by
  intro nm hnm d hd x hx
  simp only [cwNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl
  · rw [ge_copyWindow_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, cwNames]
  · rw [ge_xorBitAt_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, cwNames]
  · rw [ge_bit_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
      FormalRV.Audit.CainXu2026.QclaTreeWords.bitBody, cwNames]
  · rw [ge_copySrc_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, cwNames]
  · rw [ge_copyTgt_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, cwNames]

theorem cw_transfer (F : Nat) (cc : Ctx) (e : SExpr)
    (he : ∀ nm ∈ FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf e, nm ∈ cwNames) :
    SExpr.evalF newDefs F cc e = SExpr.evalF geDefs F cc e :=
  (evalF_defEnv_congr geDefs newDefs cwNames cw_agree cw_closed F e he cc).symm

theorem cw_value (F : Nat) (cc : Ctx) {z w yBase j addrBase : Nat}
    (hz : cc.lookupVar "z" = (z : ℂ)) (hw : cc.lookupVar "w" = (w : ℂ))
    (hy : cc.lookupVar "yBase" = (yBase : ℂ)) (hj : cc.lookupVar "j" = (j : ℂ))
    (ha : cc.lookupVar "addrBase" = (addrBase : ℂ)) :
    SExpr.evalF newDefs (F + 2 * w + 2) cc
      (.app "copyWindow" [.var "w", .var "z", .var "w", .var "yBase", .var "j", .var "addrBase"]) =
      (copyWindowN z w yBase j addrBase w : ℂ) := by
  rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
    cwNames])]
  exact ge_copyWindow_value z w yBase j addrBase w F cc _ _ _ _ _ _ (valN_var _ _ _ _ _ hw)
    (fun _ ↦ valN_var _ _ _ _ _ hz) (fun _ ↦ valN_var _ _ _ _ _ hw)
    (fun _ ↦ valN_var _ _ _ _ _ hy) (fun _ ↦ valN_var _ _ _ _ _ hj)
    (fun _ ↦ valN_var _ _ _ _ _ ha)

/-! ### The leaf's word arithmetic -/

theorem cw_fold_eq {w yBase j addrBase : Nat}
    (hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j * w + i ≠ addrBase + i2) (z : Nat) :
    foldWord (ccStep (yBase + j * w) 1 addrBase 1) w z = copyWindowN z w yBase j addrBase w := by
  rw [cc_fold_eq Nat.one_pos (fun i i2 hi hi2 h ↦ hdisj i hi i2 hi2 (by simpa using h)),
    getRegSN_one, xorRegSN_one]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_xorRegN]
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i, q = addrBase + i := ⟨q - addrBase, by omega⟩
    rw [testBit_copyWindowN_at z w yBase j addrBase w i (by omega), Nat.add_sub_cancel_left,
      testBit_getRegN, decide_eq_true (show i < w by omega), Bool.true_and]
  · rw [testBit_copyWindowN_off z w yBase j addrBase w q (fun i hi he ↦ h ⟨by omega, by omega⟩)]

noncomputable def cwCom (dim w yBase j addrBase : Nat) : BaseCom dim :=
  (List.range w).foldl (fun acc i ↦ Com.useq acc
    (Com.embedU (BaseUCom.CNOT (yBase + j * w + i) (addrBase + i)))) Com.cskip

/-- the parsed `copyWindowTo` call, at any array environment -/
theorem cw_lower (dim w yBase j addrBase F : Nat) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 3) env
      (Circ.call "copyWindowTo" [GExpr.lit w, GExpr.lit yBase, GExpr.lit j, GExpr.lit addrBase]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some (cwCom dim w yBase j addrBase) := by
  show (unrollAsc (fun i ↦ Circ.CX (GExpr.lit (yBase + j * w + (0 + i)))
      (GExpr.lit (addrBase + (0 + i)))) (w - 0)).toBaseCom aenv dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc aenv dim venv 0 _ _ ?_ w
  intro i
  show some (Com.embedU (BaseUCom.CNOT (0 + (yBase + j * w + (0 + i)))
    (0 + (addrBase + (0 + i))))) = _
  simp only [Nat.zero_add]

structure CWGeom (dim w yBase j addrBase : Nat) : Prop where
  hw : 0 < w
  hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j * w + i ≠ addrBase + i2
  hsrc : yBase + j * w + w ≤ dim
  htgt : addrBase + w ≤ dim

theorem cw_pairAction {dim w yBase j addrBase : Nat} (G : CWGeom dim w yBase j addrBase) :
    PairAction (cwCom dim w yBase j addrBase) id
      (fun z ↦ word dim (copyWindowN z w yBase j addrBase w)) := by
  have hloop := PairAction.range
    (fun i ↦ gateCom dim (Gate.CX (yBase + j * w + i) (addrBase + i)))
    (ccStep (yBase + j * w) 1 addrBase 1) w
    (fun i hi ↦ gate_pairAction dim (Gate.CX (yBase + j * w + i) (addrBase + i))
      ⟨by have := G.hsrc; omega, by have := G.htgt; omega, G.hdisj i hi i hi⟩ _
      (fun z q _ ↦ by simp only [cx_gate_bits, ccStep, Nat.one_mul]))
    (fun i z hi hz ↦ by
      unfold ccStep
      split
      · exact xor_pow_lt hz (by have := G.htgt; omega)
      · exact hz)
  exact hloop.congr (fun z _ ↦ by rw [cw_fold_eq G.hdisj])

/-! ### The row -/

def cwE : SExpr :=
  .app "copyWindow" [.var "w", .var "z", .var "w", .var "yBase", .var "j", .var "addrBase"]

theorem cw_binders : newCW.binders = [("α", none)] := rfl
theorem cw_assumes : newCW.assumes = some { ket := fullKet (.var "z") } := rfl
theorem cw_ensures : newCW.ensures = some { ket := fullKet cwE } := rfl

abbrev cwBinds (dim w yBase j addrBase : Nat) : List (String × Nat) :=
  [("dim", dim), ("w", w), ("yBase", yBase), ("j", j), ("addrBase", addrBase)]

theorem cw_Q (F : Nat) (c : Ctx) {dim w yBase j addrBase : Nat}
    (hc : Binds c (cwBinds dim w yBase j addrBase)) (g : Nat → ℂ) (z : Nat) :
    SExpr.evalF newDefs (F + 2 * w + 2) ((ampCtx c g).withVar "z" (z : ℂ)) cwE =
      (copyWindowN z w yBase j addrBase w : ℂ) := by
  have h := hc.word (by simp) g z
  exact cw_value F _ (wordVar c g z) (h.get "w" w) (h.get "yBase" yBase) (h.get "j" j)
    (h.get "addrBase" addrBase)

theorem cw_geom (F : Nat) (c : Ctx) {dim w yBase j addrBase : Nat}
    (hc : Binds c (cwBinds dim w yBase j addrBase))
    (hr : SProp'.holds newDefs (F + 1) c newCW.requires) : CWGeom dim w yBase j addrBase := by
  obtain ⟨h1, hdisj, hsrc, htgt⟩ := hr
  have vw := valN_var newDefs (F + 1) c _ _ (hc.get "w" w)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vw h1, fun i hi i2 hi2 ↦ ?_, ?_, ?_⟩
  · have hci := hc.bind "i" (by simp) (i : ℂ)
    have e := hdisj i (by rw [valN_toN vw]; exact hi) i2
      (by rw [valN_toN (valN_var _ _ _ _ _ (hci.get "w" w))]; exact hi2)
    have hcj := hci.bind "i2" (by simp) (i2 : ℂ)
    have hcji : ((c.withVar "i" (i : ℂ)).withVar "i2" (i2 : ℂ)).lookupVar "i" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    refine ne_of_holds _ _ _ _ _ (yBase + j * w + i) (addrBase + i2) ?_ ?_ e
    · rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
        cwNames])]
      exact ge_copySrc_value F _ _ _ _ _ w yBase j i (valN_var _ _ _ _ _ (hcj.get "w" w))
        (valN_var _ _ _ _ _ (hcj.get "yBase" yBase)) (valN_var _ _ _ _ _ (hcj.get "j" j))
        (valN_var _ _ _ _ _ hcji)
    · rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
        cwNames])]
      exact ge_copyTgt_value F _ _ _ addrBase i2 (valN_var _ _ _ _ _ (hcj.get "addrBase" addrBase))
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · refine le_of_holds _ _ _ _ _ (yBase + j * w + w) dim ?_
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) hsrc
    rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
      cwNames])]
    exact ge_copySrc_value F _ _ _ _ _ w yBase j w (valN_var _ _ _ _ _ (hc.get "w" w))
      (valN_var _ _ _ _ _ (hc.get "yBase" yBase)) (valN_var _ _ _ _ _ (hc.get "j" j))
      (valN_var _ _ _ _ _ (hc.get "w" w))
  · refine le_of_holds _ _ _ _ _ (addrBase + w) dim ?_
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) htgt
    rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
      cwNames])]
    exact ge_copyTgt_value F _ _ _ addrBase w (valN_var _ _ _ _ _ (hc.get "addrBase" addrBase))
      (valN_var _ _ _ _ _ (hc.get "w" w))

theorem cw_req (F : Nat) (c : Ctx) {dim w yBase j addrBase : Nat}
    (hc : Binds c (cwBinds dim w yBase j addrBase)) (G : CWGeom dim w yBase j addrBase) :
    SProp'.holds newDefs (F + 1) c newCW.requires := by
  have vw := valN_var newDefs (F + 1) c _ _ (hc.get "w" w)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vw G.hw, fun i hi i2 hi2 ↦ ?_, ?_, ?_⟩
  · rw [valN_toN vw] at hi
    have hci := hc.bind "i" (by simp) (i : ℂ)
    rw [valN_toN (valN_var _ _ _ _ _ (hci.get "w" w))] at hi2
    have hcj := hci.bind "i2" (by simp) (i2 : ℂ)
    have hcji : ((c.withVar "i" (i : ℂ)).withVar "i2" (i2 : ℂ)).lookupVar "i" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    refine holds_ne _ _ _ _ _ (yBase + j * w + i) (addrBase + i2) ?_ ?_ (G.hdisj i hi i2 hi2)
    · rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
        cwNames])]
      exact ge_copySrc_value F _ _ _ _ _ w yBase j i (valN_var _ _ _ _ _ (hcj.get "w" w))
        (valN_var _ _ _ _ _ (hcj.get "yBase" yBase)) (valN_var _ _ _ _ _ (hcj.get "j" j))
        (valN_var _ _ _ _ _ hcji)
    · rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
        cwNames])]
      exact ge_copyTgt_value F _ _ _ addrBase i2 (valN_var _ _ _ _ _ (hcj.get "addrBase" addrBase))
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · refine holds_le _ _ _ _ _ (yBase + j * w + w) dim ?_
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.hsrc
    rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
      cwNames])]
    exact ge_copySrc_value F _ _ _ _ _ w yBase j w (valN_var _ _ _ _ _ (hc.get "w" w))
      (valN_var _ _ _ _ _ (hc.get "yBase" yBase)) (valN_var _ _ _ _ _ (hc.get "j" j))
      (valN_var _ _ _ _ _ (hc.get "w" w))
  · refine holds_le _ _ _ _ _ (addrBase + w) dim ?_
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) G.htgt
    rw [cw_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf,
      cwNames])]
    exact ge_copyTgt_value F _ _ _ addrBase w (valN_var _ _ _ _ _ (hc.get "addrBase" addrBase))
      (valN_var _ _ _ _ _ (hc.get "w" w))

/-- The new full-state `copyWindowTo` row, from the leaf's own gates. -/
theorem cw_block (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hc : Binds c (cwBinds dim w yBase j addrBase)) :
    Block newCW newDefs (F + 2 * w + 2) c dim (cwCom dim w yBase j addrBase) := by
  apply block_of_pairAction newCW newDefs (F + 2 * w + 2) dim c _ (.var "z") cwE id
    (fun z ↦ copyWindowN z w yBase j addrBase w) cw_binders cw_assumes cw_ensures
    (hc.get "dim" dim) (cpc_P _ c) (cw_Q F c hc)
  intro g hreq
  exact cw_pairAction (cw_geom (F + 2 * w + 1) _ (hc.amp g) hreq)

/-- The parsed `copyWindowTo` call meets its full-state row. -/
theorem cw_parsedCall (F G dim w yBase j addrBase : Nat) (c : Ctx)
    (hc : Binds c (cwBinds dim w yBase j addrBase)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 3) env
        (Circ.call "copyWindowTo" [GExpr.lit w, GExpr.lit yBase, GExpr.lit j,
          GExpr.lit addrBase] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newCW newDefs (F + 2 * w + 2) c dim C :=
  ⟨_, cw_lower dim w yBase j addrBase G aenv env venv, cw_block F dim w yBase j addrBase c hc⟩

/-- the `copyWindowTo` row's action, read from the row alone -/
theorem cw_rowAction (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hc : Binds c (cwBinds dim w yBase j addrBase)) (G : CWGeom dim w yBase j addrBase)
    (C : BaseCom dim) (hrow : Block newCW newDefs (F + 2 * w + 2) c dim C) :
    PairAction C id (fun z ↦ word dim (copyWindowN z w yBase j addrBase w)) :=
  pairAction_of_block newCW newDefs (F + 2 * w + 2) dim c C (.var "z") cwE id _ cw_binders
    cw_assumes cw_ensures (hc.get "dim" dim) (cpc_P _ c) (cw_Q F c hc)
    (fun g ↦ cw_req (F + 2 * w + 1) _ (hc.amp g) G) hrow

#verify_clean cw_parsedCall
#verify_clean cw_rowAction

end GEFullStatePilot
