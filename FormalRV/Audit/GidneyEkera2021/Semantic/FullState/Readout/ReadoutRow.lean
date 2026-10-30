import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RunwayAdd

/-!
# Full-state basis row of `readout`

This module parses the `readout` gadget of `GE2021.prog` and proves its basis row: per machine word `z`
the gadget copies the active register into its records, mapping `|setReg(z, cb, w, 0)⟩` to
`|setReg(z, cb, w, getReg(z, act, w))⟩` with `w = regWidth(bits, gSep, pieceLen)`. The leaf's action is
its own record sweep (`ro_actionN`, at any register width, covering GE2021's geometry `ROGeomS` and
CainXu2026's `ROGeom`), and its call exports the row and the command's well-formedness (`ro_block`,
`ro_parsedCall`, `ro_rowAction`). `regWidth_value_any` reads `regWidth` at every separation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `readout` under its full-state basis row

Per machine word `z` the gadget copies the active register into its records:
`|setReg(z, cb, w, 0)⟩ ↦ |setReg(z, cb, w, getReg(z, act, w))⟩`, `w = regWidth(bits, gSep,
pieceLen)`, `act = pBase + (numMults%2)·(wBase − pBase)`. The leaf's action is its own record
sweep (`roChan`). Its call exports the row and the command's well-formedness. -/

namespace GEFullStatePilot

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisReadout (roChain roFold roFold_succ roFold_slot roChan)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets roLoop roNEg roBEg geSlotWidthBody
  gePieceCountBody geCeilDivBody)
open GEWordContract
open Matrix

qparmspec_def newRO from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "readout"

/-! ### `regWidth` at every separation, including `gSep = 0` -/

theorem fdiv_zero_value (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr)
    (hb : SExpr.evalF de fuel c b = ((0 : Nat) : ℂ)) :
    SExpr.evalF de fuel c (SExpr.fdiv a b) = ((0 : Nat) : ℂ) := by
  simp [SExpr.evalF, hb, toI]

/-- `regWidth` is the natural `ceilDiv(bits, gSep)·(pieceLen + 1)`, `/ 0` reading `0` -/
theorem regWidth_value_any (F : Nat) (c : Ctx) (Be Ge Le : SExpr) (bits g L : Nat)
    (hB : SExpr.evalF newDefs (F + 2) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 2) c Ge = (g : ℂ))
    (hL : SExpr.evalF newDefs (F + 2) c Le = (L : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "regWidth" [Be, Ge, Le]) =
      (((bits + g - 1) / g * (L + 1) : Nat) : ℂ) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [evalF_app_any newDefs (F + 2) c "regWidth" "regWidth" _ _ new_regWidth_lookup]
    simp only [List.map_cons, List.map_nil, hB, hG, hL, List.zip_cons_cons, List.zip_nil_right,
      List.cons_append, List.nil_append]
    unfold geSlotWidthBody
    rw [Nat.div_zero, Nat.zero_mul]
    have hpc : SExpr.evalF newDefs (F + 2)
        { c with vars := ("bits", (bits : ℂ)) :: ("gSep", ((0 : Nat) : ℂ)) ::
          ("pieceLen", (L : ℂ)) :: c.vars } (.app "pieceCount" [.var "bits", .var "gSep"]) =
        ((0 : Nat) : ℂ) := by
      rw [evalF_app_any newDefs (F + 1) _ "pieceCount" "pieceCount" _ _ new_pieceCount_lookup]
      unfold gePieceCountBody
      rw [evalF_app_any newDefs F _ "ceilDiv" "ceilDiv" _ _ new_ceilDiv_lookup]
      unfold geCeilDivBody
      apply fdiv_zero_value
      simp [SExpr.evalF, Ctx.lookupVar]
    exact (evalF_mul_nat _ _ _ _ _ 0 (L + 1) hpc
      (evalF_add_nat _ _ _ _ _ L 1 (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _))).trans (by simp)
  · exact slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
      new_ceilDiv_lookup F c Be Ge Le bits g L hB hG hL hg

/-! ### The row -/

def roRW : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
def roAB : SExpr :=
  (SExpr.var "pBase").add
    (((SExpr.var "numMults").mod (.lit 2)).mul ((SExpr.var "wBase").sub (.var "pBase")))
def roP : SExpr := .app "setReg" [.var "z", .var "cb", roRW, .lit 0]
def roU : SExpr := .app "getReg" [.var "z", roAB, roRW]
def roQ : SExpr := .app "setReg" [.var "z", .var "cb", roRW, roU]

def roReq : SProp' :=
  (SProp'.cmp .le (.lit 1) ((SExpr.var "bits").add (.var "gSep"))).and
  ((SProp'.cmp .lt (.lit 0) roRW).and
  ((SProp'.cmp .le ((SExpr.var "pBase").add roRW) (.var "wBase")).and
  ((SProp'.cmp .le ((SExpr.var "wBase").add roRW) (.var "dim")).and
  ((SProp'.cmp .le ((SExpr.var "cb").add roRW) (.var "dim")).and
  ((SProp'.allLt "i" roRW (.allLt "j" roRW
    (.cmp .ne (roAB.add (.var "i")) ((SExpr.var "cb").add (.var "j"))))).and
   (SProp'.cmp .le ((SExpr.var "wBase").add roRW) (.var "cb")))))))

theorem ro_binders : newRO.binders = [("z", some ((SExpr.lit 2).pow (.var "dim")))] := rfl
theorem ro_assumes : newRO.assumes = some { ket := basisKet roP } := rfl
theorem ro_ensures : ∃ post, newRO.ensures = some post ∧ post.ket = basisKet roQ := ⟨_, rfl, rfl⟩
theorem ro_requires : newRO.requires = roReq := rfl

abbrev roBinds (dim bits g L pb wb nM cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("gSep", g), ("pieceLen", L), ("pBase", pb), ("wBase", wb),
    ("numMults", nM), ("cb", cb)]

/-- GE2021's `regWidth`, as a number: the data pieces and one fold-carry slot per piece -/
def roWS (bits g L : Nat) : Nat := (bits + g - 1) / g * (L + 1)

/-- the `P·(2L+1)` register CainXu2026's `readout` still reads -/
def roW (bits g L : Nat) : Nat := (bits + g - 1) / g * (2 * L + 1)

/-- the active register's base -/
def roA (pb wb nM : Nat) : Nat := pb + nM % 2 * (wb - pb)

/-- the sweep's geometry, at a register width `n` -/
structure ROGeomN (dim n pb wb cb : Nat) : Prop where
  pos : 0 < n
  pw : pb + n ≤ wb
  wc : wb + n ≤ cb
  fit : cb + n ≤ dim

/-- GE2021's geometry -/
abbrev ROGeomS (dim bits g L pb wb cb : Nat) : Prop := ROGeomN dim (roWS bits g L) pb wb cb

/-- CainXu2026's geometry -/
abbrev ROGeom (dim bits g L pb wb nM cb : Nat) : Prop := ROGeomN dim (roW bits g L) pb wb cb

theorem roA_le {pb wb nM : Nat} (h : pb ≤ wb) : pb ≤ roA pb wb nM ∧ roA pb wb nM ≤ wb := by
  unfold roA
  rcases Nat.mod_two_eq_zero_or_one nM with h0 | h1
  · rw [h0]; omega
  · rw [h1]; omega

def roPN (cb w z : Nat) : Nat := setRegN z cb w 0
def roQN (ab cb w z : Nat) : Nat := setRegN z cb w (getRegN z ab w)

theorem roRW_value (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) :
    SExpr.evalF newDefs (F + 3) c roRW = (roWS bits g L : ℂ) :=
  regWidth_value_any F c _ _ _ bits g L (valN_var _ _ _ _ _ (hc.get "bits" bits))
    (valN_var _ _ _ _ _ (hc.get "gSep" g)) (valN_var _ _ _ _ _ (hc.get "pieceLen" L))

theorem roAB_value (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (hpw : pb ≤ wb) :
    SExpr.evalF newDefs F c roAB = (roA pb wb nM : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "pBase" pb))
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "numMults" nM))
      (evalF_lit_any _ _ _ _) (by decide))
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "wBase" wb))
        (valN_var _ _ _ _ _ (hc.get "pBase" pb)) hpw))

theorem ro_P (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 5) (c.withVar "z" (z : ℂ)) roP = (roPN cb (roWS bits g L) z : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  exact setReg_value newDefs new_setReg_lookup (F + 4) _ _ _ _ _ z cb _ 0
    (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (roRW_value (F + 1) _ h) (evalF_lit_any _ _ _ _)

theorem ro_Q (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (hpw : pb ≤ wb) (z : Nat) :
    SExpr.evalF newDefs (F + 5) (c.withVar "z" (z : ℂ)) roQ =
      (roQN (roA pb wb nM) cb (roWS bits g L) z : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  exact setReg_value newDefs new_setReg_lookup (F + 4) _ _ _ _ _ z cb _ _
    (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (roRW_value (F + 1) _ h)
    (getReg_value newDefs new_getReg_lookup (F + 3) _ _ _ _ z _ _
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (roAB_value _ _ h hpw) (roRW_value F _ h))

theorem ro_geom (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb))
    (hr : SProp'.holds newDefs (F + 3) c newRO.requires) :
    ROGeomS dim bits g L pb wb cb := by
  rw [ro_requires] at hr
  obtain ⟨_, h2, h3, _, h5, _, h7⟩ := hr
  have vw := roRW_value F c hc
  have v := fun (s : String) (x : Nat) (hm : (s, x) ∈ roBinds dim bits g L pb wb nM cb) ↦
    valN_var newDefs (F + 3) c _ _ (hc.get s x hm)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vw h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "pBase" pb (by simp)) vw)
      (v "wBase" wb (by simp)) h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "wBase" wb (by simp)) vw)
      (v "cb" cb (by simp)) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "cb" cb (by simp)) vw)
      (v "dim" dim (by simp)) h5⟩

theorem ro_req (F : Nat) (c : Ctx) {dim bits g L pb wb nM cb : Nat}
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (G : ROGeomS dim bits g L pb wb cb) :
    SProp'.holds newDefs (F + 3) c newRO.requires := by
  rw [ro_requires]
  have ⟨hpos, hpw, hwc, hfit⟩ := G
  have hA := roA_le (nM := nM) (show pb ≤ wb by omega)
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp [roWS] at hpos
    · exact h
  have vw := roRW_value F c hc
  have v := fun (s : String) (x : Nat) (hm : (s, x) ∈ roBinds dim bits g L pb wb nM cb) ↦
    valN_var newDefs (F + 3) c _ _ (hc.get s x hm)
  refine ⟨holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (v "bits" bits (by simp)) (v "gSep" g (by simp))) (by omega),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vw hpos,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "pBase" pb (by simp)) vw)
      (v "wBase" wb (by simp)) hpw,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "wBase" wb (by simp)) vw)
      (v "dim" dim (by simp)) (by omega),
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "cb" cb (by simp)) vw)
      (v "dim" dim (by simp)) hfit, fun i hi j hj ↦ ?_,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "wBase" wb (by simp)) vw)
      (v "cb" cb (by simp)) hwc⟩
  rw [valN_toN vw] at hi
  have hci := hc.bind "i" (by simp) (i : ℂ)
  rw [valN_toN (roRW_value F _ hci)] at hj
  have hcj := hci.bind "j" (by simp) (j : ℂ)
  exact holds_ne _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (roAB_value _ _ hcj (by omega))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))))
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcj.get "cb" cb))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) (by omega)

/-! ### The leaf's own sweep -/

theorem ro_call (G bits g L pb wb nM cb : Nat) (aenv : ArrEnv) (eenv : VarEnv) :
    elabAt geGadgets aenv (G + 3) eenv
      (Circ.call "readout" [GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit pb,
        GExpr.lit wb, GExpr.lit nM, GExpr.lit cb] MapExpr.idM) =
      elabAt geGadgets aenv (G + 2)
        [("bits", bits), ("gSep", g), ("pieceLen", L), ("pBase", pb), ("wBase", wb),
          ("numMults", nM), ("cb", cb)] roLoop := rfl

theorem ro_lower (dim G bits g L pb wb nM cb : Nat) (aenv : ArrEnv) (eenv venv : VarEnv) :
    (elabAt geGadgets aenv (G + 3) eenv
      (Circ.call "readout" [GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit pb,
        GExpr.lit wb, GExpr.lit nM, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (roChain dim (roA pb wb nM) cb (roWS bits g L)) := by
  rw [ro_call]
  exact FormalRV.Audit.GidneyEkera2021.ReadoutOutcomes.ro_lower dim (roA pb wb nM) cb
    (roWS bits g L) G _ (by simp [roNEg, roWS, nexpr_eval])
    (fun _ ↦ by simp [roBEg, roA, nexpr_eval]) (fun _ ↦ by simp [nexpr_eval]) venv aenv

theorem ro_comOKN {dim n pb wb nM cb : Nat} (G : ROGeomN dim n pb wb cb) :
    ComOK (roChain dim (roA pb wb nM) cb n) := by
  have ⟨_, hpw, hwc, hfit⟩ := G
  have hA := roA_le (nM := nM) (show pb ≤ wb by omega)
  exact FormalRV.QParamSpec.Hoare.roChain_comOK dim _ cb _ (by omega) hfit

theorem ro_comOK {dim bits g L pb wb nM cb : Nat} (G : ROGeom dim bits g L pb wb nM cb) :
    ComOK (roChain dim (roA pb wb nM) cb (roW bits g L)) := ro_comOKN G

/-- a wire the sweep never writes keeps its bit -/
theorem roFold_off (B cb : Nat) : ∀ (W : Nat) (f : Nat → Bool) (q : Nat),
    (∀ k, k < W → q ≠ cb + k) → roFold B cb W f q = f q := by
  intro W
  induction W with
  | zero => intro _ _ _; rfl
  | succ M ih =>
      intro f q hq
      rw [roFold_succ]
      show update (roFold B cb M f) (cb + M) _ q = _
      rw [update_neq _ _ _ _ (hq M (by omega)), ih f q (fun k hk ↦ hq k (by omega))]

/-- The leaf's word action, from its own sweep, at any register width. -/
theorem ro_actionN {dim n pb wb nM cb : Nat} (G : ROGeomN dim n pb wb cb) (z : Nat) :
    c_eval (roChain dim (roA pb wb nM) cb n)
        (word dim (roPN cb n z) * (word dim (roPN cb n z))ᴴ) =
      word dim (roQN (roA pb wb nM) cb n z) * (word dim (roQN (roA pb wb nM) cb n z))ᴴ := by
  have ⟨_, hpw, hwc, hfit⟩ := G
  have hA := roA_le (nM := nM) (show pb ≤ wb by omega)
  set ab := roA pb wb nM
  set p := roPN cb n z
  have hpb : ∀ q, p.testBit q = if cb ≤ q ∧ q < cb + n then false else z.testBit q := by
    intro q
    simp only [p, roPN, testBit_setRegN, Nat.zero_testBit]
  have h := roChan dim ab cb n (fun k hk ↦ by omega) hfit n le_rfl (Nat.testBit p)
    (fun i hi ↦ by rw [hpb, if_pos (by omega)])
  change c_eval _ (FormalRV.QParamSpec.BasisRail.pureOf dim (Nat.testBit p)) = _
  rw [h]
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _
    (Nat.testBit (roQN ab cb n z))]
  intro q hq
  simp only [roQN]
  rw [testBit_setRegN]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · obtain ⟨i, rfl⟩ : ∃ i, q = cb + i := ⟨q - cb, by omega⟩
    rw [roFold_slot ab cb n (fun a b ha hb ↦ by omega) n le_rfl _ i (by omega), if_pos h1,
      hpb, if_neg (by omega), testBit_getRegN]
    simp [show i < n by omega]
  · rw [if_neg h1, roFold_off ab cb n _ q (fun k hk ↦ by omega), hpb, if_neg h1]

theorem ro_action {dim bits g L pb wb nM cb : Nat} (G : ROGeom dim bits g L pb wb nM cb)
    (z : Nat) :
    c_eval (roChain dim (roA pb wb nM) cb (roW bits g L))
        (word dim (roPN cb (roW bits g L) z) * (word dim (roPN cb (roW bits g L) z))ᴴ) =
      word dim (roQN (roA pb wb nM) cb (roW bits g L) z) *
        (word dim (roQN (roA pb wb nM) cb (roW bits g L) z))ᴴ := ro_actionN G z

theorem roPN_lt {dim cb n z : Nat} (hz : z < 2 ^ dim) (hc : cb + n ≤ dim) :
    roPN cb n z < 2 ^ dim := setRegN_lt hz hc

theorem roQN_lt {dim ab cb n z : Nat} (hz : z < 2 ^ dim) (hc : cb + n ≤ dim) :
    roQN ab cb n z < 2 ^ dim := setRegN_lt hz hc

/-- The new full-state `readout` row, from the leaf's own sweep. -/
theorem ro_block (F dim bits g L pb wb nM cb : Nat) (c : Ctx)
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) :
    Block newRO newDefs (F + 5) c dim (roChain dim (roA pb wb nM) cb (roWS bits g L)) := by
  by_cases hG : ROGeomS dim bits g L pb wb cb
  · have ⟨_, hpw, hwc, hfit⟩ := hG
    obtain ⟨post, hE, hEk⟩ := ro_ensures
    exact block_of_basisAction newRO newDefs (F + 5) dim c _ roP roQ (roPN cb (roWS bits g L))
      (roQN (roA pb wb nM) cb (roWS bits g L)) _ post ro_binders ro_assumes rfl hE hEk
      (hc.get "dim" dim) (ro_P F c hc) (ro_Q F c hc (by omega))
      (fun z hz ↦ roPN_lt hz hfit) (fun z hz ↦ roQN_lt hz hfit) (fun z _ _ ↦ ro_actionN hG z)
  · unfold Block
    rw [ro_binders]
    intro z _ hr
    exact absurd (ro_geom (F + 2) _ (hc.bind "z" (by simp) (z : ℂ)) hr) hG

/-- The parsed `readout` call meets its row and is well formed. -/
theorem ro_parsedCall (F G dim bits g L pb wb nM cb : Nat) (c : Ctx)
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (hG : ROGeomS dim bits g L pb wb cb)
    (aenv : ArrEnv) (eenv venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 3) eenv
        (Circ.call "readout" [GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit pb,
          GExpr.lit wb, GExpr.lit nM, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some C
      ∧ Block newRO newDefs (F + 5) c dim C ∧ ComOK C :=
  ⟨_, ro_lower dim G bits g L pb wb nM cb aenv eenv venv, ro_block F dim bits g L pb wb nM cb c hc,
    ro_comOKN hG⟩

/-- the `readout` row's word action, read from the row and well-formedness alone -/
theorem ro_rowAction (F dim bits g L pb wb nM cb : Nat) (c : Ctx)
    (hc : Binds c (roBinds dim bits g L pb wb nM cb)) (hG : ROGeomS dim bits g L pb wb cb)
    (C : BaseCom dim) (hOK : ComOK C) (hrow : Block newRO newDefs (F + 5) c dim C)
    (z : Nat) (hz : z < 2 ^ dim) :
    c_eval C (word dim (roPN cb (roWS bits g L) z) * (word dim (roPN cb (roWS bits g L) z))ᴴ) =
      word dim (roQN (roA pb wb nM) cb (roWS bits g L) z) *
        (word dim (roQN (roA pb wb nM) cb (roWS bits g L) z))ᴴ := by
  have ⟨_, hpw, hwc, hfit⟩ := hG
  obtain ⟨post, hE, hEk⟩ := ro_ensures
  exact basisAction_of_block newRO newDefs (F + 5) dim c C roP roQ (roPN cb (roWS bits g L))
    (roQN (roA pb wb nM) cb (roWS bits g L)) _ post ro_binders ro_assumes rfl hE hEk
    (hc.get "dim" dim) (ro_P F c hc) (ro_Q F c hc (by omega)) (fun z hz ↦ roPN_lt hz hfit)
    (fun z hz ↦ roQN_lt hz hfit) hOK hrow z hz
    (ro_req (F + 2) _ (hc.bind "z" (by simp) (z : ℂ)) hG)

#verify_clean regWidth_value_any
#verify_clean ro_lower
#verify_clean ro_action
#verify_clean ro_block
#verify_clean ro_parsedCall
#verify_clean ro_rowAction

end GEFullStatePilot
