import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.ConstAdd

/-!
# Full-state rows of `mulAccConst` and `mulAccConstLow`

This module parses the `mulAccConst` and `mulAccConstLow` gadgets of `GE2021.prog` and proves their rows
from the `ctrlAddConst` row only. Trip `i` adds `bit(x, i) * (cst * 2^i mod 2^bits)` into the
accumulator through one `ctrlAddConst` call; the loop is `PairAction.rangeOn` over that call's row, and
the arithmetic is `mac_fold` over the spec words. The exported results are `mac_parsedCall`,
`mac_rowAction`, `macl_parsedCall` and `macl_rowAction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `mulAccConst` and `mulAccConstLow` from the `ctrlAddConst` row only

Trip `i` adds `bit(x, i) * (cst * 2^i mod 2^bits)` into the accumulator through one `ctrlAddConst`
call. The loop is `PairAction.rangeOn` over the call's row (it admits only words with the work
band clear); the arithmetic is `mac_fold`, over the spec words. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.CainXu2026.RelocMajRow (Layout)
open GEWordContract

qparmspec_def newMAC from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "mulAccConst"

qparmspec_def newMACL from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "mulAccConstLow"

/-! ### The loop, as word arithmetic -/

/-- trip `k` of the multiply-accumulate loop, as a word map -/
def macStep (bits cst src acc k w : Nat) : Nat :=
  addConstN bits (bitN w (src + k) * (cst * 2 ^ k % 2 ^ bits)) acc w

theorem mac_mod (cst g b k M : Nat) :
    (cst * g + b * (cst * 2 ^ k % M)) % M = (cst * (g + b * 2 ^ k)) % M := by
  have h : (cst * g + b * (cst * 2 ^ k % M)) % M = (cst * g + b * (cst * 2 ^ k)) % M :=
    ((Nat.mod_modEq (cst * 2 ^ k) M).mul_left b).add_left (cst * g)
  rw [h]
  congr 1
  ring

theorem mac_fold {bits cst src acc : Nat} (hsrc : src + bits ≤ acc) (w : Nat) :
    ∀ k, k ≤ bits → foldWord (macStep bits cst src acc) k w =
      addConstN bits (cst * getRegN w src k) acc w := by
  intro k
  induction k with
  | zero => intro _; rw [getRegN_zero, Nat.mul_zero, addConstN_zero]; rfl
  | succ k ih =>
    intro hk
    rw [foldWord_succ, ih (by omega), macStep,
      bitN_addConstN_off (by omega : src + k < acc ∨ acc + bits ≤ src + k), addConstN_addConstN]
    apply addConstN_congr
    rw [getRegN_succ]
    exact mac_mod _ _ _ _ _

/-- `low` trips of `ctrlAddConst` rows add `cst * (x mod 2^low)` into the accumulator. -/
theorem mac_loop {dim bits cst src acc add : Nat} (L : Layout dim bits acc add)
    (hsrc : src + bits ≤ acc) (low : Nat) (hlow : low ≤ bits) (Cm : Nat → BaseCom dim)
    (hcells : ∀ k, k < low → PairAction (Cm k) (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits (bitN z (src + k) * (cst * 2 ^ k % 2 ^ bits)) acc
        (setRegN z add (bits + 1) 0)))) :
    PairAction ((List.range low).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
      (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits (cst * getRegN z src low) acc
        (setRegN z add (bits + 1) 0))) := by
  have hsep := L.sep; have hfit := L.fits
  have hloop := PairAction.rangeOn Cm (macStep bits cst src acc)
    (fun z ↦ setRegN z add (bits + 1) 0) low
    (fun k hk ↦ (hcells k hk).congr (fun z _ ↦ by
      simp only [macStep,
        bitN_setRegN_off (show src + k < add ∨ add + (bits + 1) ≤ src + k by omega)]))
    (fun z hz ↦ setRegN_lt hz (by omega))
    (fun z ↦ setRegN_setRegN_same _ _ _ _ _)
    (fun k z _ hz ↦ by unfold macStep addConstN; exact setRegN_lt hz (by omega))
    (fun k w _ hw ↦ by
      beta_reduce at hw ⊢
      unfold macStep addConstN
      rw [setRegN_comm (Or.inl (show acc + bits ≤ add by omega)), hw])
  refine hloop.congr (fun z _ ↦ ?_)
  beta_reduce
  rw [mac_fold hsrc _ low hlow,
    getRegN_setRegN_off (show src + low ≤ add ∨ add + (bits + 1) ≤ src by omega)]

/-! ### The two rows -/

def macQ : SExpr :=
  .app "addConstWord"
    [.var "bits", SExpr.mul (.var "cst") (.app "getReg" [.var "z", .var "srcBase", .var "bits"]),
      .var "accBase", zeroP]

def maclQ : SExpr :=
  .app "addConstWord"
    [.var "bits", SExpr.mul (.var "cst") (.app "getReg" [.var "z", .var "srcBase", .var "low"]),
      .var "accBase", zeroP]

theorem mac_binders : newMAC.binders = [("α", none)] := rfl
theorem mac_assumes : newMAC.assumes = some { ket := fullKet zeroP } := rfl
theorem mac_ensures : newMAC.ensures = some { ket := fullKet macQ } := rfl
theorem mac_requires : newMAC.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "bits")).and
      ((SProp'.cmp CmpOp.le ((SExpr.var "srcBase").add (SExpr.var "bits"))
          (SExpr.var "accBase")).and
        ((SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "bits"))
            (SExpr.var "addBase")).and
          (SProp'.cmp CmpOp.le (((SExpr.var "addBase").add (SExpr.var "bits")).add (SExpr.lit 1))
            (SExpr.var "dim")))) := rfl

theorem macl_binders : newMACL.binders = [("α", none)] := rfl
theorem macl_assumes : newMACL.assumes = some { ket := fullKet zeroP } := rfl
theorem macl_ensures : newMACL.ensures = some { ket := fullKet maclQ } := rfl
theorem macl_requires : newMACL.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "bits")).and
      ((SProp'.cmp CmpOp.le (SExpr.var "low") (SExpr.var "bits")).and
        ((SProp'.cmp CmpOp.le ((SExpr.var "srcBase").add (SExpr.var "bits"))
            (SExpr.var "accBase")).and
          ((SProp'.cmp CmpOp.le ((SExpr.var "accBase").add (SExpr.var "bits"))
              (SExpr.var "addBase")).and
            (SProp'.cmp CmpOp.le
              (((SExpr.var "addBase").add (SExpr.var "bits")).add (SExpr.lit 1))
              (SExpr.var "dim"))))) := rfl

abbrev macBinds (dim bits cst src acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cst", cst), ("srcBase", src), ("accBase", acc),
    ("addBase", add)]

abbrev maclBinds (dim bits low cst src acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("low", low), ("cst", cst), ("srcBase", src),
    ("accBase", acc), ("addBase", add)]

/-- the value of `addConstWord(bits, cst*getReg(z, srcBase, w), accBase, zeroP)` -/
theorem macQ_value (F : Nat) (c : Ctx) {bits cst src acc add len z : Nat} (We : SExpr)
    (hz : c.lookupVar "z" = (z : ℂ)) (hb : c.lookupVar "bits" = (bits : ℂ))
    (hc : c.lookupVar "cst" = (cst : ℂ)) (hs : c.lookupVar "srcBase" = (src : ℂ))
    (ha : c.lookupVar "accBase" = (acc : ℂ)) (hd : c.lookupVar "addBase" = (add : ℂ))
    (hw : ∀ fu, SExpr.evalF newDefs fu c We = (len : ℂ)) :
    SExpr.evalF newDefs (F + 3) c
      (.app "addConstWord"
        [.var "bits", SExpr.mul (.var "cst") (.app "getReg" [.var "z", .var "srcBase", We]),
          .var "accBase", zeroP]) =
      (addConstN bits (cst * getRegN z src len) acc (setRegN z add (bits + 1) 0) : ℂ) :=
  addConst_value newDefs new_addConst_lookup new_setReg_lookup new_getReg_lookup F _
    _ _ _ _ bits _ acc _ (valN_var _ _ _ _ _ hb)
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc)
      (getReg_value newDefs new_getReg_lookup (F + 1) _ _ _ _ z src len
        (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ hs) (hw _)))
    (valN_var _ _ _ _ _ ha) (zeroP_value (F + 1) _ hz hb hd)

structure MacGeom (dim bits src acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hsrc : src + bits ≤ acc

theorem mac_geom (F : Nat) (c : Ctx) {dim bits cst src acc add : Nat}
    (hc : Binds c (macBinds dim bits cst src acc add))
    (hr : SProp'.holds newDefs F c newMAC.requires) : MacGeom dim bits src acc add := by
  rw [mac_requires] at hr
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have vs := valN_var newDefs F c _ _ (hc.get "srcBase" src)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  exact ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm h4⟩,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vs vb) va h2⟩

theorem mac_req (F : Nat) (c : Ctx) {dim bits cst src acc add : Nat}
    (hc : Binds c (macBinds dim bits cst src acc add)) (G : MacGeom dim bits src acc add) :
    SProp'.holds newDefs F c newMAC.requires := by
  rw [mac_requires]
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have vs := valN_var newDefs F c _ _ (hc.get "srcBase" src)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb G.L.positive,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vs vb) va G.hsrc,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm G.L.fits⟩

structure MaclGeom (dim bits low src acc add : Nat) : Prop where
  G : MacGeom dim bits src acc add
  hlow : low ≤ bits

theorem macl_geom (F : Nat) (c : Ctx) {dim bits low cst src acc add : Nat}
    (hc : Binds c (maclBinds dim bits low cst src acc add))
    (hr : SProp'.holds newDefs F c newMACL.requires) : MaclGeom dim bits low src acc add := by
  rw [macl_requires] at hr
  obtain ⟨h1, h0, h2, h3, h4⟩ := hr
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have vl := valN_var newDefs F c _ _ (hc.get "low" low)
  have vs := valN_var newDefs F c _ _ (hc.get "srcBase" src)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  exact ⟨⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm h4⟩,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vs vb) va h2⟩,
    le_of_holds _ _ _ _ _ _ _ vl vb h0⟩

theorem macl_req (F : Nat) (c : Ctx) {dim bits low cst src acc add : Nat}
    (hc : Binds c (maclBinds dim bits low cst src acc add))
    (G : MaclGeom dim bits low src acc add) :
    SProp'.holds newDefs F c newMACL.requires := by
  rw [macl_requires]
  have vb := valN_var newDefs F c _ _ (hc.get "bits" bits)
  have vl := valN_var newDefs F c _ _ (hc.get "low" low)
  have vs := valN_var newDefs F c _ _ (hc.get "srcBase" src)
  have va := valN_var newDefs F c _ _ (hc.get "accBase" acc)
  have vd := valN_var newDefs F c _ _ (hc.get "addBase" add)
  have vm := valN_var newDefs F c _ _ (hc.get "dim" dim)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vb G.G.L.positive,
    holds_le _ _ _ _ _ _ _ vl vb G.hlow,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vs vb) va G.G.hsrc,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vb) vd G.G.L.sep,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vb)
      (evalF_lit_any _ _ _ _)) vm G.G.L.fits⟩

/-- the trip-`k` call of both loops, from the `ctrlAddConst` row -/
theorem mac_cells (F dim bits cst src acc add : Nat) (c : Ctx) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ Cm : Nat → BaseCom dim,
      (∀ k, (elabAt geGadgets aenv (F + 12) (("i", k) :: env)
        (Circ.call "ctrlAddConst" [GExpr.lit bits, GExpr.lit (cst * 2 ^ k % 2 ^ bits),
          GExpr.lit (src + k), GExpr.lit acc, GExpr.lit add] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some (Cm k))
      ∧ ∀ low, MacGeom dim bits src acc add → low ≤ bits → ∀ k, k < low →
        PairAction (Cm k) (fun z ↦ setRegN z add (bits + 1) 0)
          (fun z ↦ word dim (addConstN bits (bitN z (src + k) * (cst * 2 ^ k % 2 ^ bits)) acc
            (setRegN z add (bits + 1) 0))) := by
  have hbk : ∀ k, Binds (bindCtx c (cacBinds dim bits (cst * 2 ^ k % 2 ^ bits) (src + k) acc add))
      (cacBinds dim bits (cst * 2 ^ k % 2 ^ bits) (src + k) acc add) := fun k ↦ by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun k ↦ cac_parsedCall F dim bits (cst * 2 ^ k % 2 ^ bits) (src + k) acc add _
    (hbk k) aenv (("i", k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨Cm, hlow, fun low G hl k hk ↦ ?_⟩
  have hs := G.hsrc; have hsep := G.L.sep; have hfit := G.L.fits
  exact cac_rowAction F dim bits _ (src + k) acc add _ (hbk k)
    ⟨G.L, by omega, by omega, by omega⟩ (Cm k) (hrow k)

/-- the parent's loop over `ctrlAddConst` calls, lowered to the opaque calls -/
theorem mac_unroll (F bits cst src acc add : Nat) (aenv : ArrEnv) (env : VarEnv)
    (dim : Nat) (venv : List (String × Nat)) (Cm : Nat → BaseCom dim) (low : Nat)
    (hlow : ∀ k, (elabAt geGadgets aenv (F + 12) (("i", k) :: env)
      (Circ.call "ctrlAddConst" [GExpr.lit bits, GExpr.lit (cst * 2 ^ k % 2 ^ bits),
        GExpr.lit (src + k), GExpr.lit acc, GExpr.lit add] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some (Cm k)) :
    (unrollAsc (fun i ↦ elabAt geGadgets aenv (F + 12) (("i", 0 + i) :: env)
      (Circ.call "ctrlAddConst"
        [GExpr.lit bits,
         GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
           (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
         GExpr.add (GExpr.lit src) (GExpr.var "i"), GExpr.lit acc, GExpr.lit add] MapExpr.idM))
      low).toBaseCom aenv dim venv 0 =
      some ((List.range low).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip) := by
  apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
  intro k
  have hb : elabAt geGadgets aenv (F + 12) (("i", 0 + k) :: env)
      (Circ.call "ctrlAddConst"
        [GExpr.lit bits,
         GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
           (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
         GExpr.add (GExpr.lit src) (GExpr.var "i"), GExpr.lit acc, GExpr.lit add] MapExpr.idM) =
      elabAt geGadgets aenv (F + 12) (("i", 0 + k) :: env)
        (Circ.call "ctrlAddConst"
          [GExpr.lit bits, GExpr.lit ((cst * 2 ^ (0 + k)) % 2 ^ bits),
           GExpr.lit (src + (0 + k)), GExpr.lit acc, GExpr.lit add] MapExpr.idM) := rfl
  rw [hb]
  simp only [Nat.zero_add]
  exact hlow k

/-- **`mulAccConst` FROM THE `ctrlAddConst` ROW.** -/
theorem mac_parsedCall (F dim bits cst src acc add : Nat) (c : Ctx)
    (hc : Binds c (macBinds dim bits cst src acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 14) env
        (Circ.call "mulAccConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit src, GExpr.lit acc,
          GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newMAC newDefs (F + 3) c dim C := by
  obtain ⟨Cm, hlow, hact⟩ := mac_cells F dim bits cst src acc add c aenv env venv
  refine ⟨(List.range bits).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 14) env
        (Circ.call "mulAccConst" [GExpr.lit bits, GExpr.lit cst, GExpr.lit src, GExpr.lit acc,
          GExpr.lit add] MapExpr.idM) =
        unrollAsc (fun i ↦ elabAt geGadgets aenv (F + 12) (("i", 0 + i) :: env)
          (Circ.call "ctrlAddConst"
            [GExpr.lit bits,
             GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
               (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
             GExpr.add (GExpr.lit src) (GExpr.var "i"), GExpr.lit acc, GExpr.lit add]
            MapExpr.idM)) (bits - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    exact mac_unroll F bits cst src acc add aenv env dim venv Cm bits hlow
  · apply block_of_pairAction newMAC newDefs (F + 3) dim c _ zeroP macQ
      (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ addConstN bits (cst * getRegN z src bits) acc (setRegN z add (bits + 1) 0))
      mac_binders mac_assumes mac_ensures (hc.get "dim" dim)
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        exact zeroP_value (F + 2) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add))
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        exact macQ_value F _ _ (wordVar c g z) (h.get "bits" bits) (h.get "cst" cst)
          (h.get "srcBase" src) (h.get "accBase" acc) (h.get "addBase" add)
          (fun _ ↦ valN_var _ _ _ _ _ (h.get "bits" bits)))
    intro g hreq
    have G := mac_geom _ _ (hc.amp g) hreq
    exact mac_loop G.L G.hsrc bits le_rfl Cm (hact bits G le_rfl)

/-- the `mulAccConst` row's action, read from the row alone -/
theorem mac_rowAction (F dim bits cst src acc add : Nat) (c : Ctx)
    (hc : Binds c (macBinds dim bits cst src acc add)) (G : MacGeom dim bits src acc add)
    (C : BaseCom dim) (hrow : Block newMAC newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits (cst * getRegN z src bits) acc
        (setRegN z add (bits + 1) 0))) :=
  pairAction_of_block newMAC newDefs (F + 3) dim c C zeroP macQ _ _ mac_binders mac_assumes
    mac_ensures (hc.get "dim" dim)
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      exact zeroP_value (F + 2) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add))
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      exact macQ_value F _ _ (wordVar c g z) (h.get "bits" bits) (h.get "cst" cst)
        (h.get "srcBase" src) (h.get "accBase" acc) (h.get "addBase" add)
        (fun _ ↦ valN_var _ _ _ _ _ (h.get "bits" bits)))
    (fun g ↦ mac_req _ _ (hc.amp g) G) hrow

/-- **`mulAccConstLow` FROM THE `ctrlAddConst` ROW.** -/
theorem macl_parsedCall (F dim bits low cst src acc add : Nat) (c : Ctx)
    (hc : Binds c (maclBinds dim bits low cst src acc add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 14) env
        (Circ.call "mulAccConstLow" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst, GExpr.lit src,
          GExpr.lit acc, GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newMACL newDefs (F + 3) c dim C := by
  obtain ⟨Cm, hlow, hact⟩ := mac_cells F dim bits cst src acc add c aenv env venv
  refine ⟨(List.range low).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 14) env
        (Circ.call "mulAccConstLow" [GExpr.lit bits, GExpr.lit low, GExpr.lit cst, GExpr.lit src,
          GExpr.lit acc, GExpr.lit add] MapExpr.idM) =
        unrollAsc (fun i ↦ elabAt geGadgets aenv (F + 12) (("i", 0 + i) :: env)
          (Circ.call "ctrlAddConst"
            [GExpr.lit bits,
             GExpr.mod (GExpr.mul (GExpr.lit cst) (GExpr.pow (GExpr.lit 2) (GExpr.var "i")))
               (GExpr.pow (GExpr.lit 2) (GExpr.lit bits)),
             GExpr.add (GExpr.lit src) (GExpr.var "i"), GExpr.lit acc, GExpr.lit add]
            MapExpr.idM)) (low - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    exact mac_unroll F bits cst src acc add aenv env dim venv Cm low hlow
  · apply block_of_pairAction newMACL newDefs (F + 3) dim c _ zeroP maclQ
      (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ addConstN bits (cst * getRegN z src low) acc (setRegN z add (bits + 1) 0))
      macl_binders macl_assumes macl_ensures (hc.get "dim" dim)
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        exact zeroP_value (F + 2) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add))
      (fun g z ↦ by
        have h := hc.word (by simp) g z
        exact macQ_value F _ _ (wordVar c g z) (h.get "bits" bits) (h.get "cst" cst)
          (h.get "srcBase" src) (h.get "accBase" acc) (h.get "addBase" add)
          (fun _ ↦ valN_var _ _ _ _ _ (h.get "low" low)))
    intro g hreq
    have G := macl_geom _ _ (hc.amp g) hreq
    exact mac_loop G.G.L G.G.hsrc low G.hlow Cm (hact low G.G G.hlow)

/-- the `mulAccConstLow` row's action, read from the row alone -/
theorem macl_rowAction (F dim bits low cst src acc add : Nat) (c : Ctx)
    (hc : Binds c (maclBinds dim bits low cst src acc add))
    (G : MaclGeom dim bits low src acc add) (C : BaseCom dim)
    (hrow : Block newMACL newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z add (bits + 1) 0)
      (fun z ↦ word dim (addConstN bits (cst * getRegN z src low) acc
        (setRegN z add (bits + 1) 0))) :=
  pairAction_of_block newMACL newDefs (F + 3) dim c C zeroP maclQ _ _ macl_binders macl_assumes
    macl_ensures (hc.get "dim" dim)
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      exact zeroP_value (F + 2) _ (wordVar c g z) (h.get "bits" bits) (h.get "addBase" add))
    (fun g z ↦ by
      have h := hc.word (by simp) g z
      exact macQ_value F _ _ (wordVar c g z) (h.get "bits" bits) (h.get "cst" cst)
        (h.get "srcBase" src) (h.get "accBase" acc) (h.get "addBase" add)
        (fun _ ↦ valN_var _ _ _ _ _ (h.get "low" low)))
    (fun g ↦ macl_req _ _ (hc.amp g) G) hrow

#verify_clean mac_parsedCall
#verify_clean mac_rowAction
#verify_clean macl_parsedCall
#verify_clean macl_rowAction

end GEFullStatePilot
