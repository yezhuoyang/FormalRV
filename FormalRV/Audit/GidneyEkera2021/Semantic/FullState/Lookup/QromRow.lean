import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.QromStep
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport

/-!
# The parsed row of `unaryQROMSegCoh` at every depth

This module parses the `unaryQROMSegCoh` gadget of `GE2021.prog` (`newUQ`) and proves its row at every
depth by recursion on `d`. The parsed call at depth `d + 1` lowers to one level around the two parsed
calls at depth `d` (`uqCom`, `uq_lower`), so its row follows from theirs by `uq_step`; the `d = 0` call
lowers to the table leaf (`uqLeaf_lower`). The row's words read the control through its parameter name,
and the main results are `uq_blockB`, `uq_rowAction` and `uq_parsedCall`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `unaryQROMSegCoh`: the parsed row, and the recursion on `d`

The parsed call at depth `d + 1` elaborates to one level around the two parsed calls at depth
`d`; its row follows from theirs by `uq_step`. The `d = 0` call elaborates to the table leaf. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geSegB geSegB_is_the_call_body
  geSegB_succ_elab geSegB_zero_elab)
open FormalRV.Examples.Lookup.SegCohLowering (segLeaf segLeafCell arrAt eval_idx
  segElabStep_toBaseCom toBaseCom_CX)
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg)
open GEWordContract
open Matrix

qparmspec_def newUQ from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "unaryQROMSegCoh"

/-! #### The leaf's lowering, at any table -/

theorem uqLeafCell_elab (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv)
    (aenv : ArrEnv) (f k t : Nat) (ht : arrAt aenv "T" (tOff + base) = t) :
    elabAt geGadgets aenv (f + 2) (("j", 0 + k) :: env)
        (segLeafCell W posB posS segL segS ctl base tOff) =
      if t.testBit (W - 1 - k) then
        Circ.CX (.lit ctl) (.lit (posWireN posB posS segL segS (W - 1 - k)))
      else Circ.skip := by
  have hbit : GExpr.eval (("j", 0 + k) :: env) aenv
      (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j")) = W - 1 - k := by
    show W - 1 - (0 + k) = W - 1 - k
    omega
  have hrow : GExpr.eval (("j", 0 + k) :: env) aenv
      (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base))) = t := by
    rw [eval_idx]; exact ht
  have hp : GPred.eval (("j", 0 + k) :: env) aenv
      (GPred.testBit (.idx "T" ((GExpr.lit tOff).add (.lit base)))
        (((GExpr.lit W).sub (.lit 1)).sub (.var "j"))) = t.testBit (W - 1 - k) := by
    show Nat.testBit (GExpr.eval (("j", 0 + k) :: env) aenv
      (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base))))
      (GExpr.eval (("j", 0 + k) :: env) aenv
        (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j"))) = _
    rw [hrow, hbit]
  cases hb : t.testBit (W - 1 - k)
  · rw [segLeafCell, FormalRV.QParam.elab_ite_false _ _ _ _ (hp.trans hb),
      FormalRV.QParam.elab_skip]
    rfl
  · rw [segLeafCell, FormalRV.QParam.elab_ite_true _ _ _ _ (hp.trans hb), FormalRV.QParam.elab_CX]
    show Circ.CX _ _ = Circ.CX _ _
    congr 1
    show GExpr.lit ((posB + segS * ((W - 1 - (0 + k)) / segL)) + posS * ((W - 1 - (0 + k)) % segL))
      = GExpr.lit (posWireN posB posS segL segS (W - 1 - k))
    rw [Nat.zero_add]
    rfl

theorem uqLeaf_lower (dim W posB posS segL segS ctl base tOff f : Nat) (env venv : VarEnv)
    (aenv : ArrEnv) (t : Nat) (ht : arrAt aenv "T" (tOff + base) = t) :
    (elabAt geGadgets aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff)).toBaseCom
      aenv dim venv 0 =
      some ((List.range W).foldl
        (fun acc k ↦ Com.useq acc (leafCell dim W posB posS segL segS ctl t k)) Com.cskip) := by
  rw [segLeaf, FormalRV.QParam.elab_forRange]
  show (unrollAsc (fun k ↦ elabAt geGadgets aenv (f + 2) (("j", 0 + k) :: env)
    (segLeafCell W posB posS segL segS ctl base tOff)) (W - 0)).toBaseCom aenv dim venv 0 = _
  rw [Nat.sub_zero, FormalRV.QParam.unrollAsc_congr W
    (fun k _ ↦ uqLeafCell_elab W posB posS segL segS ctl base tOff env aenv f k t ht)]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun k ↦ by
    unfold leafCell
    cases hb : t.testBit (W - 1 - k)
    · rfl
    · exact toBaseCom_CX aenv dim venv _ _) W

/-! #### The parsed row, at the control's parameter name

The row's words read the control through its parameter name `ctrlN` (`"ctrl"` here); a unit
that declares the same block under another name uses the same lemmas at its name. -/

def uqPreE : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "ancBase", .var "d", .lit 0], .var "cb",
    ((SExpr.lit 2).pow (.var "d")).sub (.lit 1), .lit 0]

/-- the output word, the control read through `ctrlN` -/
def uqQEc (ctrlN : String) : SExpr :=
  .app "posXor" [.var "W", .app "setReg" [.var "z", .var "ancBase", .var "d", .lit 0],
    .var "posBase", .var "posStride", .var "segLen", .var "segStride",
    (SExpr.app "bit" [.var "z", .var ctrlN]).mul (.idx "T" (((SExpr.var "tOff").add
      (.var "base")).add (.app "getReg" [.var "z", .var "addrBase", .var "d"])))]

def uqQE : SExpr := uqQEc "ctrl"

def uqHI : SExpr := ((SExpr.var "cb").add ((SExpr.lit 2).pow (.var "d"))).sub (.lit 1)

def uqPosW (m : String) : SExpr :=
  .app "posWire" [.var "posBase", .var "posStride", .var "segLen", .var "segStride", .var m]

/-- the parsed `requires`, the control read through `ctrlN` -/
def uqReqE (ctrlN : String) : SProp' :=
  (SProp'.cmp .lt (.lit 0) (.var "W")).and ((SProp'.cmp .lt (.lit 0) (.var "segLen")).and
  ((SProp'.cmp .lt (.lit 0) (.var "posStride")).and
  ((SProp'.cmp .le ((SExpr.var "addrBase").add (.var "d")) (.var "ancBase")).and
  ((SProp'.cmp .le ((SExpr.var "ancBase").add (.var "d")) (.var ctrlN)).and
  ((SProp'.cmp .lt (.var ctrlN) (.var "cb")).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "n" (.var "W")
    ((SProp'.cmp .ne (.var "m") (.var "n")).imp (SProp'.cmp .ne (uqPosW "m") (uqPosW "n"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "j" (.var "d")
    (SProp'.cmp .ne (uqPosW "m") ((SExpr.var "addrBase").add (.var "j"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.allLt "j" (.var "d")
    (SProp'.cmp .ne (uqPosW "m") ((SExpr.var "ancBase").add (.var "j"))))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.cmp .ne (uqPosW "m") (.var ctrlN))).and
  ((SProp'.allLt "m" (.var "W") (SProp'.cmp .lt (uqPosW "m") (.var "cb"))).and
  (SProp'.cmp .le uqHI (.var "dim"))))))))))))

theorem uq_binders : newUQ.binders = [("α", none)] := rfl
theorem uq_assumes : newUQ.assumes = some { ket := fullKet uqPreE } := rfl
theorem uq_ensures : newUQ.ensures = some { ket := gapKet (.var "cb") uqHI uqQE } := rfl
theorem uq_requires : newUQ.requires = uqReqE "ctrl" := rfl

abbrev uqBindsN (ctrlN : String) (dim d W ab anc pb ps sl ss ctl base tOff cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("d", d), ("W", W), ("addrBase", ab), ("ancBase", anc), ("posBase", pb),
    ("posStride", ps), ("segLen", sl), ("segStride", ss), (ctrlN, ctl), ("base", base),
    ("tOff", tOff), ("cb", cb)]

abbrev uqBinds (dim d W ab anc pb ps sl ss ctl base tOff cb : Nat) : List (String × Nat) :=
  uqBindsN "ctrl" dim d W ab anc pb ps sl ss ctl base tOff cb

/-- the control's name is none of the row's other names or binders -/
def UQName (ctrlN : String) : Prop :=
  ctrlN ∉ ["dim", "d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen",
    "segStride", "base", "tOff", "cb", "m", "n", "j", "z"]

theorem uqName_ctrl : UQName "ctrl" := by
  unfold UQName; decide

/-- a key-distinct binding list, bound in front of a context, is read back -/
theorem find_bindVars {p : String × Nat} : ∀ (xs : List (String × Nat)),
    (xs.map Prod.fst).Nodup → p ∈ xs → ∀ (rest : List (String × ℂ)),
    ((xs.map (fun q ↦ (q.1, (q.2 : ℂ))) ++ rest).find? (fun q ↦ q.1 == p.1)).map (·.2) =
      some (p.2 : ℂ)
  | [], _, hp, _ => absurd hp (List.not_mem_nil)
  | x :: xs, hnd, hp, rest => by
    rw [List.map_cons, List.cons_append, List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp
    · have hx : x.1 ≠ p.1 := fun h ↦
        (List.nodup_cons.mp hnd).1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hp')
      have hb : (x.1 == p.1) = false := by simp [hx]
      simp only [hb]
      exact find_bindVars xs (List.nodup_cons.mp hnd).2 hp' rest

theorem binds_bindCtx (c : Ctx) (xs : List (String × Nat)) (hnd : (xs.map Prod.fst).Nodup) :
    Binds (bindCtx c xs) xs := by
  intro p hp
  show (((xs.map (fun q ↦ (q.1, (q.2 : ℂ))) ++ c.vars).find? (fun q ↦ q.1 == p.1)).map
    (·.2)).getD 0 = _
  rw [find_bindVars xs hnd hp c.vars]
  rfl

theorem uqBindsN_nodup {ctrlN : String} (hN : UQName ctrlN)
    (dim d W ab anc pb ps sl ss ctl base tOff cb : Nat) :
    ((uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb).map Prod.fst).Nodup := by
  unfold UQName at hN
  simp only [uqBindsN, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, List.nodup_nil, or_false] at hN ⊢
  simp only [eq_comm (b := ctrlN)] at hN ⊢
  simp_all (config := { decide := true })


theorem uqPreE_value (F : Nat) (cc : Ctx) {ctrlN : String}
    {dim d W ab anc pb ps sl ss ctl base tOff cb z : Nat}
    (h : Binds cc (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 2) cc uqPreE = (uqPreN anc cb d z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  exact setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ _ cb (2 ^ d - 1) 0
    (setReg_value newDefs new_setReg_lookup F cc _ _ _ _ z anc d 0 (v _ _ hz _)
      (v _ _ (h.get "ancBase" anc) _) (v _ _ (h.get "d" d) _) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "cb" cb) _)
    (valN_sub _ _ _ _ _ (2 ^ d) 1 (valN_pow _ _ _ _ _ 2 d (evalF_lit_any _ _ _ _)
      (v _ _ (h.get "d" d) _)) (evalF_lit_any _ _ _ _) Nat.one_le_two_pow)
    (evalF_lit_any _ _ _ _)

theorem uqQE_value (F : Nat) (cc : Ctx) {ctrlN : String}
    {dim d W ab anc pb ps sl ss ctl base tOff cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hsl : 0 < sl) :
    SExpr.evalF newDefs (F + 2 * W + 2) cc (uqQEc ctrlN) =
      (uqQN W pb ps sl ss ab anc ctl base tOff d T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hT : SExpr.evalF newDefs (F + 2 * W + 1) cc (.idx "T" (((SExpr.var "tOff").add
      (.var "base")).add (.app "getReg" [.var "z", .var "addrBase", .var "d"]))) =
      ((T (tOff + base + getRegN z ab d) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (v _ _ (h.get "tOff" tOff) _) (v _ _ (h.get "base" base) _))
      (getReg_value newDefs new_getReg_lookup (F + 2 * W) cc _ _ _ z ab d (v _ _ hz _)
        (v _ _ (h.get "addrBase" ab) _) (v _ _ (h.get "d" d) _)))]
    exact harrT _
  exact posXor_value pb ps sl ss _ _ hsl W F cc _ _ _ _ _ _ _ (v _ _ (h.get "W" W) _)
    (setReg_value newDefs new_setReg_lookup (F + 2 * W) cc _ _ _ _ z anc d 0 (v _ _ hz _)
      (v _ _ (h.get "ancBase" anc) _) (v _ _ (h.get "d" d) _) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _)
    (evalF_mul_nat _ _ _ _ _ _ _ (bit_value_gen newDefs new_bit_lookup (F + 2 * W) cc _ _ z ctl
      (v _ _ hz _) (v _ _ (h.get ctrlN ctl) _)) hT)

theorem uqHI_value (fu : Nat) (cc : Ctx) {ctrlN : String}
    {dim d W ab anc pb ps sl ss ctl base tOff cb : Nat}
    (h : Binds cc (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb)) :
    SExpr.evalF newDefs fu cc uqHI = ((cb + 2 ^ d - 1 : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (cb + 2 ^ d) 1 (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (h.get "cb" cb)) (valN_pow _ _ _ _ _ 2 d (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (h.get "d" d))))
    (evalF_lit_any _ _ _ _) (by have := Nat.one_le_two_pow (n := d); omega)

/-! #### The requires, both ways -/

theorem uq_geomN (F : Nat) (c : Ctx) {ctrlN : String}
    {dim d W ab anc pb ps sl ss ctl base tOff cb : Nat}
    (hc : Binds c (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb))
    (hN : UQName ctrlN) (hr : SProp'.holds newDefs (F + 1) c (uqReqE ctrlN)) :
    UQGeom dim W pb ps sl ss d ab anc ctl cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hsl := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) h2
  have hW : toN (SExpr.evalF newDefs (F + 1) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF newDefs (F + 1) c' (uqPosW m) = (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN F c' _ _ _ _ _ pb ps sl ss i hsl (v _ _ _ (hc'.get "posBase" pb) _)
      (v _ _ _ (hc'.get "posStride" ps) _) (v _ _ _ (hc'.get "segLen" sl) _)
      (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String),
      Binds c' (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) →
      s ∈ ["m", "n", "j"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) := by
    intro c' s hc' hs x
    refine hc'.bind s (fun p hp he ↦ ?_) x
    simp only [uqBindsN, List.mem_cons, List.not_mem_nil, or_false] at hp hs
    unfold UQName at hN
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl <;> simp_all
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h1, hsl,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "d" d) _)) (v _ _ _ (hc.get "ancBase" anc) _) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ancBase" anc) _)
      (v _ _ _ (hc.get "d" d) _)) (v _ _ _ (hc.get ctrlN ctl) _) h5,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get ctrlN ctl) _) (v _ _ _ (hc.get "cb" cb) _) h6,
    ?_, ?_, ?_, ?_, ?_,
    le_of_holds _ _ _ _ _ _ _ (uqHI_value _ c hc) (v _ _ _ (hc.get "dim" dim) _) h12⟩
  · intro i j hi hj hij
    have hcm := hb _ "m" hc (by simp) (i : ℂ)
    have hcn := hb _ "n" hcm (by simp) (j : ℂ)
    have hm : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "m" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "n" = (j : ℂ) := lookupVar_withVar_shadows _ _ _
    have h := h7 i (by rw [hW]; exact hi) j
      (by rw [valN_toN (v _ _ _ (hcm.get "W" W) _)]; exact hj)
      (holds_ne _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" i hcn hm) (pw _ "n" j hcn hn) h
  · intro m hm j hj
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    have hcj := hb _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h8 m (by rw [hW]; exact hm) j (by rw [valN_toN (v _ _ _ (hcm.get "d" d) _)]; exact hj)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm j hj
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    have hcj := hb _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h9 m (by rw [hW]; exact hm) j (by rw [valN_toN (v _ _ _ (hcm.get "d" d) _)]; exact hj)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "ancBase" anc) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get ctrlN ctl) _) (h10 m (by rw [hW]; exact hm))
  · intro m hm
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (h11 m (by rw [hW]; exact hm))

theorem uq_reqN (F : Nat) (c : Ctx) {ctrlN : String}
    {dim d W ab anc pb ps sl ss ctl base tOff cb : Nat}
    (hc : Binds c (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb))
    (hN : UQName ctrlN) (G : UQGeom dim W pb ps sl ss d ab anc ctl cb) :
    SProp'.holds newDefs (F + 1) c (uqReqE ctrlN) := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hW : toN (SExpr.evalF newDefs (F + 1) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF newDefs (F + 1) c' (uqPosW m) = (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN F c' _ _ _ _ _ pb ps sl ss i G.hsl (v _ _ _ (hc'.get "posBase" pb) _)
      (v _ _ _ (hc'.get "posStride" ps) _) (v _ _ _ (hc'.get "segLen" sl) _)
      (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String),
      Binds c' (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) →
      s ∈ ["m", "n", "j"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) := by
    intro c' s hc' hs x
    refine hc'.bind s (fun p hp he ↦ ?_) x
    simp only [uqBindsN, List.mem_cons, List.not_mem_nil, or_false] at hp hs
    unfold UQName at hN
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl <;> simp_all
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) G.hsl,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) G.hps,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "d" d) _)) (v _ _ _ (hc.get "ancBase" anc) _) G.hab,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ancBase" anc) _)
      (v _ _ _ (hc.get "d" d) _)) (v _ _ _ (hc.get ctrlN ctl) _) G.hac,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get ctrlN ctl) _) (v _ _ _ (hc.get "cb" cb) _) G.hcc,
    ?_, ?_, ?_, ?_, ?_,
    holds_le _ _ _ _ _ _ _ (uqHI_value _ c hc) (v _ _ _ (hc.get "dim" dim) _) G.hcbd⟩
  · intro i hi j hj hij
    rw [hW] at hi
    have hcm := hb _ "m" hc (by simp) (i : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "W" W) _)] at hj
    have hcn := hb _ "n" hcm (by simp) (j : ℂ)
    have hm : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "m" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "m" (i : ℂ)).withVar "n" (j : ℂ)).lookupVar "n" = (j : ℂ) := lookupVar_withVar_shadows _ _ _
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" i hcn hm) (pw _ "n" j hcn hn)
      (G.hinj i j hi hj (ne_of_holds _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij))
  · intro m hm j hj
    rw [hW] at hm
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "d" d) _)] at hj
    have hcj := hb _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))
      (G.hadr m hm j hj)
  · intro m hm j hj
    rw [hW] at hm
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "d" d) _)] at hj
    have hcj := hb _ "j" hcm (by simp) (j : ℂ)
    have hmv : ((c.withVar "m" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "m" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "ancBase" anc) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))
      (G.hanc m hm j hj)
  · intro m hm
    rw [hW] at hm
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get ctrlN ctl) _) (G.hctl m hm)
  · intro m hm
    rw [hW] at hm
    have hcm := hb _ "m" hc (by simp) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "m" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (G.hcb m hm)

theorem uq_geom (F : Nat) (c : Ctx) {dim d W ab anc pb ps sl ss ctl base tOff cb : Nat}
    (hc : Binds c (uqBinds dim d W ab anc pb ps sl ss ctl base tOff cb))
    (hr : SProp'.holds newDefs (F + 1) c newUQ.requires) :
    UQGeom dim W pb ps sl ss d ab anc ctl cb :=
  uq_geomN F c hc uqName_ctrl hr

theorem uq_req (F : Nat) (c : Ctx) {dim d W ab anc pb ps sl ss ctl base tOff cb : Nat}
    (hc : Binds c (uqBinds dim d W ab anc pb ps sl ss ctl base tOff cb))
    (G : UQGeom dim W pb ps sl ss d ab anc ctl cb) :
    SProp'.holds newDefs (F + 1) c newUQ.requires :=
  uq_reqN F c hc uqName_ctrl G

/-! #### The row's action, and the recursion, for any block with this row -/

/-- a spec block whose row is `unaryQROMSegCoh`'s, the control read through `ctrlN` -/
structure UQBlock (b : SpecBlock) (ctrlN : String) : Prop where
  hbind : b.binders = [("α", none)]
  hA : b.assumes = some { ket := fullKet uqPreE }
  hE : b.ensures = some { ket := gapKet (.var "cb") uqHI (uqQEc ctrlN) }
  hR : b.requires = uqReqE ctrlN
  hN : UQName ctrlN

theorem uq_block : UQBlock newUQ "ctrl" :=
  ⟨uq_binders, uq_assumes, uq_ensures, uq_requires, uqName_ctrl⟩

/-- the row's marginal action, read from the row alone -/
theorem uq_rowActionB {b : SpecBlock} {ctrlN : String} (B : UQBlock b ctrlN)
    (F dim d W ab anc pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : UQGeom dim W pb ps sl ss d ab anc ctl cb)
    (hreq : ∀ g, SProp'.holds newDefs (F + 2 * W + 2) (ampCtx c g) b.requires)
    (C : BaseCom dim) (hrow : Block b newDefs (F + 2 * W + 2) c dim C) :
    MargAction C (uqPreN anc cb d) (restWires dim (gapWires dim cb (cb + 2 ^ d - 1)))
      (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc ctl base tOff d T z) cb
        (cb + 2 ^ d - 1 - cb) 0) := by
  have hx := fun g z ↦ hc.word (by simp; exact fun h ↦ B.hN (by simp [h])) g z
  exact margAction_of_gapBlock b newDefs (F + 2 * W + 2) dim c C uqPreE (.var "cb") uqHI
    (uqQEc ctrlN) (uqPreN anc cb d) (uqQN W pb ps sl ss ab anc ctl base tOff d T) cb
    (cb + 2 ^ d - 1) B.hbind B.hA B.hE (hc.get "dim" dim)
    (by have := Nat.one_le_two_pow (n := d); omega) G.hcbd
    (fun g _ z ↦ uqPreE_value (F + 2 * W) _ (hx g z) (wordVar c g z))
    (fun g _ z ↦ uqQE_value F _ (hx g z) harrT (wordVar c g z) G.hsl)
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ uqHI_value _ _ (hx g z))
    hreq hrow

theorem uq_rowAction (F dim d W ab anc pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (uqBinds dim d W ab anc pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : UQGeom dim W pb ps sl ss d ab anc ctl cb)
    (hreq : ∀ g, SProp'.holds newDefs (F + 2 * W + 2) (ampCtx c g) newUQ.requires)
    (C : BaseCom dim) (hrow : Block newUQ newDefs (F + 2 * W + 2) c dim C) :
    MargAction C (uqPreN anc cb d) (restWires dim (gapWires dim cb (cb + 2 ^ d - 1)))
      (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc ctl base tOff d T z) cb
        (cb + 2 ^ d - 1 - cb) 0) :=
  uq_rowActionB uq_block F dim d W ab anc pb ps sl ss ctl base tOff cb T c hc harrT G hreq C hrow

/-- the lowered command at depth `d`: one level around the two depth-`d` commands -/
noncomputable def uqCom (dim W pb ps sl ss tOff : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → BaseCom dim
  | 0, _, _, ctl, base, _ =>
    (List.range W).foldl (fun acc k ↦ Com.useq acc (leafCell dim W pb ps sl ss ctl (T (tOff + base))
      k)) Com.cskip
  | d + 1, ab, anc, ctl, base, cb =>
    Com.useq (Com.embedU (BaseUCom.CCX ctl (ab + d) (anc + d)))
      (Com.useq (uqCom dim W pb ps sl ss tOff T d ab anc (anc + d) (base + 2 ^ d) cb)
        (Com.useq (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
          (Com.useq (uqCom dim W pb ps sl ss tOff T d ab anc (anc + d) base (cb + 2 ^ d - 1))
            (Com.useq (Com.embedU (BaseUCom.CNOT ctl (anc + d)))
              (blockComg dim (anc + d) ctl (ab + d) (cb + 2 ^ (d + 1) - 2))))))

/-- the parsed call lowers to `uqCom` at every depth -/
theorem uq_lower (d : Nat) : ∀ (f dim W ab anc pb ps sl ss ctl base tOff cb : Nat)
    (T : Nat → Nat) (aenv : ArrEnv), (∀ n, arrAt aenv "T" n = T n) →
    ∀ (eenv venv : List (String × Nat)),
      (elabAt geGadgets aenv (f + 6 * d + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit anc, GExpr.lit pb, GExpr.lit ps,
            GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some (uqCom dim W pb ps sl ss tOff T d ab anc ctl base cb) := by
  induction d with
  | zero =>
    intro f dim W ab anc pb ps sl ss ctl base tOff cb T aenv hT eenv venv
    show (elabAt geGadgets aenv (f + 7 + 1) eenv _).toBaseCom aenv dim venv 0 = _
    rw [geSegB_is_the_call_body (f + 7), show f + 7 = f + 3 + 4 from rfl,
      geSegB_zero_elab (f + 3)]
    exact uqLeaf_lower dim W pb ps sl ss ctl base tOff (f + 3) eenv venv aenv _ (hT _)
  | succ d ih =>
    intro f dim W ab anc pb ps sl ss ctl base tOff cb T aenv hT eenv venv
    have l1 := ih (f + 2) dim W ab anc pb ps sl ss (anc + d) (base + 2 ^ d) tOff cb T aenv hT eenv
      venv
    have l2 := ih f dim W ab anc pb ps sl ss (anc + d) base tOff (cb + 2 ^ d - 1) T aenv hT eenv
      venv
    rw [show f + 2 + 6 * d + 8 = f + 6 * d + 9 + 1 by omega, geSegB_is_the_call_body] at l1
    rw [show f + 6 * d + 8 = f + 6 * d + 7 + 1 by omega, geSegB_is_the_call_body] at l2
    rw [show f + 6 * (d + 1) + 8 = f + 6 * d + 13 + 1 by omega, geSegB_is_the_call_body,
      geSegB_succ_elab]
    exact segElabStep_toBaseCom aenv dim venv d ab anc ctl cb _ _ _ _ l1 l2

/-- **the row at every depth**, for any block with this row: each level's two depth-`d`
commands enter only through the row at the depth below. -/
theorem uq_blockB {b : SpecBlock} {ctrlN : String} (B : UQBlock b ctrlN) (d : Nat) :
    ∀ (F dim W ab anc pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat) (c : Ctx),
    Binds c (uqBindsN ctrlN dim d W ab anc pb ps sl ss ctl base tOff cb) →
    (∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) →
    Block b newDefs (F + 2 * W + 2) c dim
      (uqCom dim W pb ps sl ss tOff T d ab anc ctl base cb) := by
  induction d with
  | zero =>
    intro F dim W ab anc pb ps sl ss ctl base tOff cb T c hc harrT
    have hx := fun g z ↦ hc.word (by simp; exact fun h ↦ B.hN (by simp [h])) g z
    by_cases hG : UQGeom dim W pb ps sl ss 0 ab anc ctl cb
    · have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := hG
      have hR : restWires dim (gapWires dim cb (cb + 2 ^ 0 - 1)) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr (fun w hw ↦ by
          have := (mem_gapRest hcbd w).mp hw; omega)
      have hpa := leaf_pairAction (dim := dim) (t := T (tOff + base)) hinj hctl (by omega)
        (fun m hm ↦ by have := hcb m hm; omega)
      have hpre : ∀ z, uqPreN anc cb 0 z = z := fun z ↦ by
        unfold uqPreN
        rw [setRegN_zero_self (fun S hS ↦ by omega), setRegN_zero_self (fun S hS ↦ by simp at hS)]
      have hout : ∀ z, setRegN (uqQN W pb ps sl ss ab anc ctl base tOff 0 T z) cb
          (cb + 2 ^ 0 - 1 - cb) 0 = posXorN pb ps sl ss z (bitN z ctl * T (tOff + base)) W := by
        intro z
        unfold uqQN
        rw [setRegN_zero_self (fun S hS ↦ by simp at hS), getRegN_zero, Nat.add_zero,
          setRegN_zero_self (fun S hS ↦ by omega)]
      refine block_of_margAction b newDefs (F + 2 * W + 2) dim c _ uqPreE (.var "cb") uqHI
        (uqQEc ctrlN) (uqPreN anc cb 0) (uqQN W pb ps sl ss ab anc ctl base tOff 0 T) cb
        (cb + 2 ^ 0 - 1) B.hbind B.hA B.hE (hc.get "dim" dim) (by simp) hcbd
        (fun g _ z ↦ uqPreE_value (F + 2 * W) _ (hx g z) (wordVar c g z))
        (fun g _ z ↦ uqQE_value F _ (hx g z) harrT (wordVar c g z) hsl)
        (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
        (fun g _ z ↦ uqHI_value _ _ (hx g z)) (fun _ _ ↦ ?_)
      rw [hR]
      exact MargAction.of_pair ((hpa.congr_inp (fun z _ ↦ (hpre z).symm)).congr
        (fun z _ ↦ by rw [hout]))
    · exact block_of_not_req b newDefs (F + 2 * W + 2) dim c _ B.hbind
        (fun g hr ↦ hG (uq_geomN (F + 2 * W + 1) _ (hc.amp g) B.hN (B.hR ▸ hr)))
  | succ d ih =>
    intro F dim W ab anc pb ps sl ss ctl base tOff cb T c hc harrT
    have hx := fun g z ↦ hc.word (by simp; exact fun h ↦ B.hN (by simp [h])) g z
    have b1 : Binds (bindCtx c (uqBindsN ctrlN dim d W ab anc pb ps sl ss (anc + d)
        (base + 2 ^ d) tOff cb)) (uqBindsN ctrlN dim d W ab anc pb ps sl ss (anc + d)
          (base + 2 ^ d) tOff cb) :=
        binds_bindCtx c _ (uqBindsN_nodup B.hN _ _ _ _ _ _ _ _ _ _ _ _ _)
    have b2 : Binds (bindCtx c (uqBindsN ctrlN dim d W ab anc pb ps sl ss (anc + d) base tOff
        (cb + 2 ^ d - 1))) (uqBindsN ctrlN dim d W ab anc pb ps sl ss (anc + d) base tOff
          (cb + 2 ^ d - 1)) :=
        binds_bindCtx c _ (uqBindsN_nodup B.hN _ _ _ _ _ _ _ _ _ _ _ _ _)
    have r1 := ih F dim W ab anc pb ps sl ss (anc + d) (base + 2 ^ d) tOff cb T _ b1 harrT
    have r2 := ih F dim W ab anc pb ps sl ss (anc + d) base tOff (cb + 2 ^ d - 1) T _ b2 harrT
    by_cases hG : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb
    · have := Nat.two_pow_pos d
      have := Nat.pow_succ 2 d
      have hcbd := hG.hcbd
      have G1 := hG.child (cb' := cb) le_rfl (by omega)
      have G2 := hG.child (cb' := cb + 2 ^ d - 1) (by omega) (by omega)
      have m1 := uq_rowActionB B F dim d W ab anc pb ps sl ss (anc + d) (base + 2 ^ d) tOff cb T _
        b1 harrT G1 (fun g ↦ B.hR ▸ uq_reqN (F + 2 * W + 1) _ (b1.amp g) B.hN G1) _ r1
      have m2 := uq_rowActionB B F dim d W ab anc pb ps sl ss (anc + d) base tOff (cb + 2 ^ d - 1)
        T _ b2 harrT G2 (fun g ↦ B.hR ▸ uq_reqN (F + 2 * W + 1) _ (b2.amp g) B.hN G2) _ r2
      exact block_of_gapState b newDefs (F + 2 * W + 2) dim c _ uqPreE (.var "cb") uqHI
        (uqQEc ctrlN) (uqPreN anc cb (d + 1)) (uqQN W pb ps sl ss ab anc ctl base tOff (d + 1) T)
        cb (cb + 2 ^ (d + 1) - 1) B.hbind B.hA B.hE (hc.get "dim" dim) (by omega) hcbd
        (fun g _ z ↦ uqPreE_value (F + 2 * W) _ (hx g z) (wordVar c g z))
        (fun g _ z ↦ uqQE_value F _ (hx g z) harrT (wordVar c g z) hG.hsl)
        (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
        (fun g _ z ↦ uqHI_value _ _ (hx g z))
        (fun g _ ↦ uq_step hG _ _ m1 m2 g)
    · exact block_of_not_req b newDefs (F + 2 * W + 2) dim c _ B.hbind
        (fun g hr ↦ hG (uq_geomN (F + 2 * W + 1) _ (hc.amp g) B.hN (B.hR ▸ hr)))

/-- **`unaryQROMSegCoh`, the parsed call and its row, at every depth.** -/
theorem uq_parsedCall (d : Nat) : ∀ (F f dim W ab anc pb ps sl ss ctl base tOff cb : Nat)
    (T : Nat → Nat) (c : Ctx), Binds c (uqBinds dim d W ab anc pb ps sl ss ctl base tOff cb) →
    ∀ (aenv : ArrEnv), (∀ n, arrAt aenv "T" n = T n) →
    (∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) → ∀ (eenv venv : List (String × Nat)),
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (f + 6 * d + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit anc, GExpr.lit pb, GExpr.lit ps,
            GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newUQ newDefs (F + 2 * W + 2) c dim C :=
  fun F f dim W ab anc pb ps sl ss ctl base tOff cb T c hc aenv hT harrT eenv venv ↦
    ⟨_, uq_lower d f dim W ab anc pb ps sl ss ctl base tOff cb T aenv hT eenv venv,
      uq_blockB uq_block d F dim W ab anc pb ps sl ss ctl base tOff cb T c hc harrT⟩

#verify_clean uq_geomN
#verify_clean uq_reqN
#verify_clean uq_rowActionB
#verify_clean uq_lower
#verify_clean uq_blockB
#verify_clean uq_geom
#verify_clean uq_req
#verify_clean uq_rowAction
#verify_clean uq_parsedCall

end GEFullStatePilot
