import FormalRV.Audit.CainXu2026.Semantic.FullState.ModExp.ModExp
import FormalRV.QParamSpec.Hoare.DefinitionTransport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ExpMeasureSemantic

/-!
# Cain–Xu `cxExpMeasure`: the measure-and-copy row

This module proves the full-state row of `cxExpMeasure`, which measures the exponent and copies the
outcomes. It states the row's words and geometry (`emP`, `emQ`, `emSep`, `emReq`), proves the row on
the shared definitions from the leaf's own cells (`em_block`), shows that the shared and Cain–Xu
tables give one row (`emx_block_congr`) and that the call elaborates to the shared loop (`emx_call`,
`emx_lower`), and proves `emx_parsedCall` with its word action `emx_rowAction`. It then proves the
authored row with records and `outcomes` included (`em_semantic`, `emx_semAt`, `emx_semantic`).
-/

set_option autoImplicit false

/-! ## `cxExpMeasure`: the measure-and-copy row

A call of CainXu's gadget elaborates to the shared loop `emLoop` (`BasisMeasBasis`), whose
lowering (`emLower`) holds for any gadget table: per exponent wire it measures into the record,
copies the record into the copy band and resets the exponent wire. The row below is stated on
`cxExpMeasure`'s own parsed text; its assertions read only the shared `setReg` and `getReg`
defines, so it is checked on the shared definitions and carried to CainXu's table. -/

namespace FormalRV.Audit.CainXu2026.ExpMeasure

open FormalRV.Audit.CainXu2026
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParamSpec.BasisMeasBasis (emLoop emLower emNEg)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs new_setReg_lookup new_getReg_lookup
  emN_value)
open FormalRV.Audit.SharedGadgets.FullState (emN emE emBinds EMGeom emCom emPN emQN emPN_lt emQN_lt
  em_comOK em_action)
open Matrix
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)

qparmspec_def sEMx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxExpMeasure"

/-! ### The row -/

def emP : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "recBase", emN, .lit 0], .var "cb", emN, .lit 0]
def emQ : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [.var "z", .var "expWire", emN, .lit 0],
    .var "recBase", emN, emE], .var "cb", emN, emE]

def emSep (A : String) : SProp' :=
  .allLt "i" emN (.allLt "j" emN
    (.cmp .ne ((SExpr.var A).add (.var "i")) ((SExpr.var "cb").add (.var "j"))))

def emReq : SProp' :=
  (SProp'.cmp .lt (.lit 0) emN).and
  ((SProp'.cmp .le ((SExpr.var "expWire").add emN) (.var "recBase")).and
  ((SProp'.cmp .le ((SExpr.var "recBase").add emN) (.var "dim")).and
  ((SProp'.cmp .le ((SExpr.var "cb").add emN) (.var "dim")).and
  ((emSep "expWire").and ((emSep "recBase").and
    (SProp'.cmp .le ((SExpr.var "recBase").add emN) (.var "cb")))))))

theorem emx_binders : sEMx.binders = [("z", some ((SExpr.lit 2).pow (.var "dim")))] := rfl
theorem emx_assumes : sEMx.assumes = some { ket := basisKet emP } := rfl
theorem emx_ensures : sEMx.ensures = some { ket := basisKet emQ } := rfl
theorem emx_requires : sEMx.requires = emReq := rfl
theorem emx_outcomes :
    sEMx.outcomes = .prCmp (.range .c ((SExpr.var "cb").sub ((SExpr.var "recBase").add emN))
      (((SExpr.var "cb").add emN).sub ((SExpr.var "recBase").add emN))) emE .eq (.lit 1) := rfl

theorem em_P (F : Nat) (c : Ctx) {dim wE xw rb nM cb : Nat}
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 3) (c.withVar "z" (z : ℂ)) emP = (emPN rb cb (nM * wE) z : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  have hz := lookupVar_withVar_shadows c "z" (z : ℂ)
  exact setReg_value newDefs new_setReg_lookup (F + 2) _ _ _ _ _ _ cb (nM * wE) 0
    (setReg_value newDefs new_setReg_lookup (F + 1) _ _ _ _ _ z rb (nM * wE) 0
      (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ (h.get "recBase" rb))
      (emN_value _ _ (h.get "wExp" wE) (h.get "numMults" nM)) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (emN_value _ _ (h.get "wExp" wE) (h.get "numMults" nM))
    (evalF_lit_any _ _ _ _)

theorem em_E (F : Nat) (c : Ctx) {dim wE xw rb nM cb : Nat}
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 1) (c.withVar "z" (z : ℂ)) emE = (getRegN z xw (nM * wE) : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  exact getReg_value newDefs new_getReg_lookup F _ _ _ _ z xw (nM * wE)
    (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ)))
    (valN_var _ _ _ _ _ (h.get "expWire" xw))
    (emN_value _ _ (h.get "wExp" wE) (h.get "numMults" nM))

theorem em_Q (F : Nat) (c : Ctx) {dim wE xw rb nM cb : Nat}
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 3) (c.withVar "z" (z : ℂ)) emQ =
      (emQN xw rb cb (nM * wE) z : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  have hn := fun G ↦ emN_value G _ (h.get "wExp" wE) (h.get "numMults" nM)
  exact setReg_value newDefs new_setReg_lookup (F + 2) _ _ _ _ _ _ cb (nM * wE) _
    (setReg_value newDefs new_setReg_lookup (F + 1) _ _ _ _ _ _ rb (nM * wE) _
      (setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z xw (nM * wE) 0
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ)))
        (valN_var _ _ _ _ _ (h.get "expWire" xw)) (hn F) (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ (h.get "recBase" rb)) (hn (F + 1)) (em_E F c hc z))
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (hn (F + 2)) (em_E (F + 1) c hc z)

theorem em_geom (F : Nat) (c : Ctx) {dim wE xw rb nM cb : Nat}
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (hr : SProp'.holds newDefs F c sEMx.requires) :
    EMGeom dim wE xw rb nM cb := by
  rw [emx_requires] at hr
  obtain ⟨h1, h2, _, h4, _, _, h7⟩ := hr
  have vn := emN_value F c (hc.get "wExp" wE) (hc.get "numMults" nM)
  have v := fun (s : String) (x : Nat) (hm : (s, x) ∈ emBinds dim wE xw rb nM cb) ↦
    valN_var newDefs F c _ _ (hc.get s x hm)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vn h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "expWire" xw (by simp)) vn)
      (v "recBase" rb (by simp)) h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "recBase" rb (by simp)) vn)
      (v "cb" cb (by simp)) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "cb" cb (by simp)) vn)
      (v "dim" dim (by simp)) h4⟩

theorem em_sep (F : Nat) (c : Ctx) {dim wE xw rb nM cb : Nat}
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (A : String) (a : Nat)
    (hA : c.lookupVar A = (a : ℂ)) (hAi : A ≠ "i") (hAj : A ≠ "j")
    (hsep : ∀ i j, i < nM * wE → j < nM * wE → a + i ≠ cb + j) :
    SProp'.holds newDefs F c (emSep A) := by
  intro i hi j hj
  have vn := emN_value F c (hc.get "wExp" wE) (hc.get "numMults" nM)
  rw [valN_toN vn] at hi
  have hci := hc.bind "i" (by simp) (i : ℂ)
  rw [valN_toN (emN_value F _ (hci.get "wExp" wE) (hci.get "numMults" nM))] at hj
  have hcj := hci.bind "j" (by simp) (j : ℂ)
  exact holds_ne _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (lk_ne _ (Ne.symm hAj) (lk_ne _ (Ne.symm hAi) hA)))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))))
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcj.get "cb" cb))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) (hsep i j hi hj)

theorem em_req (F : Nat) (c : Ctx) {dim wE xw rb nM cb : Nat}
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (G : EMGeom dim wE xw rb nM cb) :
    SProp'.holds newDefs F c sEMx.requires := by
  rw [emx_requires]
  have ⟨hpos, her, hrc, hfit⟩ := G
  have vn := emN_value F c (hc.get "wExp" wE) (hc.get "numMults" nM)
  have v := fun (s : String) (x : Nat) (hm : (s, x) ∈ emBinds dim wE xw rb nM cb) ↦
    valN_var newDefs F c _ _ (hc.get s x hm)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vn hpos,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "expWire" xw (by simp)) vn)
      (v "recBase" rb (by simp)) her,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "recBase" rb (by simp)) vn)
      (v "dim" dim (by simp)) (by omega),
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "cb" cb (by simp)) vn)
      (v "dim" dim (by simp)) hfit,
    em_sep F c hc "expWire" xw (hc.get "expWire" xw) (by decide) (by decide)
      (fun i j hi hj ↦ by omega),
    em_sep F c hc "recBase" rb (hc.get "recBase" rb) (by decide) (by decide)
      (fun i j hi hj ↦ by omega),
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "recBase" rb (by simp)) vn)
      (v "cb" cb (by simp)) hrc⟩

/-- the row on the shared definitions, from the leaf's own cells -/
theorem em_block (F dim wE xw rb nM cb : Nat) (c : Ctx)
    (hc : Binds c (emBinds dim wE xw rb nM cb)) :
    Block sEMx newDefs (F + 3) c dim (emCom dim xw rb cb (nM * wE)) := by
  by_cases hG : EMGeom dim wE xw rb nM cb
  · have ⟨_, her, hrc, hfit⟩ := hG
    exact block_of_basisAction sEMx newDefs (F + 3) dim c _ emP emQ
      (emPN rb cb (nM * wE)) (emQN xw rb cb (nM * wE)) _ _ emx_binders emx_assumes rfl
      emx_ensures rfl (hc.get "dim" dim) (em_P F c hc) (em_Q F c hc)
      (fun z hz ↦ emPN_lt hz (by omega) hfit) (fun z hz ↦ emQN_lt hz (by omega) (by omega) hfit)
      (fun z _ _ ↦ em_action hG z)
  · unfold Block
    rw [emx_binders]
    intro z _ hr
    exact absurd (em_geom (F + 3) _ (hc.bind "z" (by simp) (z : ℂ)) hr) hG

/-- the row on the shared definitions and on CainXu's table are one row -/
theorem emx_block_congr (F dim : Nat) (c : Ctx) (C : BaseCom dim) :
    Block sEMx newDefs (F + 3) c dim C ↔ Block sEMx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (F + 3) c dim C :=
  block_defEnv_congr newDefs FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs Transport.sharedDefs
    FormalRV.Audit.CainXu2026.Transport.shared_agree
    Transport.shared_closed (F + 3) sEMx (by apps_ok sEMx) (by apps_ok sEMx) dim C c

/-- CainXu's call elaborates to the shared loop -/
theorem emx_call (G wE xw rb nM cb : Nat) (aenv : ArrEnv) (eenv : VarEnv) :
    elabAt cxGadgets aenv (G + 7) eenv
      (Circ.call "cxExpMeasure" [GExpr.lit wE, GExpr.lit xw, GExpr.lit rb, GExpr.lit nM,
        GExpr.lit cb] MapExpr.idM) =
      elabAt cxGadgets aenv (G + 6)
        [("wExp", wE), ("expWire", xw), ("recBase", rb), ("numMults", nM), ("cb", cb)] emLoop :=
  rfl

theorem emx_lower (dim G wE xw rb nM cb : Nat) (aenv : ArrEnv) (eenv venv : VarEnv) :
    (elabAt cxGadgets aenv (G + 7) eenv
      (Circ.call "cxExpMeasure" [GExpr.lit wE, GExpr.lit xw, GExpr.lit rb, GExpr.lit nM,
        GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (emCom dim xw rb cb (nM * wE)) := by
  rw [emx_call]
  exact emLower cxGadgets dim xw cb rb (nM * wE) G _
    (by simp [emNEg, nexpr_eval]) (fun _ ↦ by simp [nexpr_eval]) (fun _ ↦ by simp [nexpr_eval])
    (fun _ ↦ by simp [nexpr_eval]) venv aenv

/-- **`cxExpMeasure`, the parsed call and its row** -/
theorem emx_parsedCall (F G dim wE xw rb nM cb : Nat) (c : Ctx)
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (hG : EMGeom dim wE xw rb nM cb)
    (aenv : ArrEnv) (eenv venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 7) eenv
        (Circ.call "cxExpMeasure" [GExpr.lit wE, GExpr.lit xw, GExpr.lit rb, GExpr.lit nM,
          GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sEMx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c dim C ∧ ComOK C :=
  ⟨_, emx_lower dim G wE xw rb nM cb aenv eenv venv,
    (emx_block_congr F dim c _).mp (em_block F dim wE xw rb nM cb c hc), em_comOK hG⟩

/-- the `cxExpMeasure` row's word action, read from the row and well-formedness alone -/
theorem emx_rowAction (F dim wE xw rb nM cb : Nat) (c : Ctx)
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (hG : EMGeom dim wE xw rb nM cb)
    (C : BaseCom dim) (hOK : ComOK C)
    (hrow : Block sEMx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c dim C)
    (z : Nat) (hz : z < 2 ^ dim) :
    c_eval C (word dim (emPN rb cb (nM * wE) z) * (word dim (emPN rb cb (nM * wE) z))ᴴ) =
      word dim (emQN xw rb cb (nM * wE) z) * (word dim (emQN xw rb cb (nM * wE) z))ᴴ := by
  have ⟨_, her, hrc, hfit⟩ := hG
  exact basisAction_of_block sEMx newDefs (F + 3) dim c C emP emQ (emPN rb cb (nM * wE))
    (emQN xw rb cb (nM * wE)) _ _ emx_binders emx_assumes rfl emx_ensures rfl (hc.get "dim" dim)
    (em_P F c hc) (em_Q F c hc) (fun z hz ↦ emPN_lt hz (by omega) hfit)
    (fun z hz ↦ emQN_lt hz (by omega) (by omega) hfit) hOK ((emx_block_congr F dim c C).mpr hrow)
    z hz (em_req _ _ (hc.bind "z" (by simp) (z : ℂ)) hG)

#verify_clean emx_call
#verify_clean emx_lower
#verify_clean em_block
#verify_clean emx_parsedCall
#verify_clean emx_rowAction

end FormalRV.Audit.CainXu2026.ExpMeasure

/-! ## `cxExpMeasure`'s whole row: `ensures` and `outcomes`

At each word the row's input is that word alone (a valid state on every cell of it), so the leaf's
output is the post word: the records read the exponent word with probability `1`. The record band
`c[cb − (recBase + n), cb + n − (recBase + n))` is read from the row's record base, the gadget's
declared width `recBase + n`. The row is proved on the shared definitions and read with CainXu's
table. -/

namespace FormalRV.Audit.CainXu2026.ExpMeasure

open FormalRV.Audit.CainXu2026
open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs emN_value)
open FormalRV.Audit.SharedGadgets.FullState (emN emE emBinds emCom emPN emQN emPN_lt emQN_lt
  emQN_bit em_action valid_allCells bandReadsProb_word)
open Matrix

/-- the authored row on the shared definitions, `outcomes` included, for the leaf's command -/
theorem em_semantic (F dim wE xw rb nM cb : Nat) (c : Ctx)
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (hrb : c.recBase = rb + nM * wE) :
    underBinders newDefs (F + 3) sEMx.binders c (fun cc ↦
      SProp'.holds newDefs (F + 3) cc sEMx.requires →
        SemanticAt sEMx newDefs (F + 3) cc dim (emCom dim xw rb cb (nM * wE))) := by
  rw [emx_binders]
  intro z hz hreq
  have hd := hc.get "dim" dim
  rw [pow_dim_value newDefs (F + 3) dim c hd] at hz
  have hcz := hc.bind "z" (by simp) (z : ℂ)
  have G := em_geom (F + 3) _ hcz hreq
  have ⟨hpos, her, hrc, hfit⟩ := G
  have hd' : (c.withVar "z" (z : ℂ)).lookupVar "dim" = (dim : ℂ) := hcz.get "dim" dim
  have hpl := emPN_lt (rb := rb) (cb := cb) (n := nM * wE) hz (by omega) hfit
  have hql := emQN_lt (xw := xw) (rb := rb) (cb := cb) (n := nM * wE) hz (by omega) (by omega)
    hfit
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hs := (basis_holds_iff newDefs (F + 3) dim _ emP _ hd' (em_P F c hc z) _ rfl ρ).mp
    hρ.2.1
  have hout : c_eval (emCom dim xw rb cb (nM * wE)) ρ =
      word dim (emQN xw rb cb (nM * wE) z) * (word dim (emQN xw rb cb (nM * wE) z))ᴴ := by
    rw [valid_allCells hpl hρ.1 hs, em_action G z]
  rw [hout]
  refine ⟨⟨Matrix.posSemidef_self_mul_conjTranspose _, trace_word_outer dim _ hql⟩,
    ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [emx_ensures, basis_holds_iff newDefs (F + 3) dim _ emQ _ hd' (em_Q F c hc z) _ rfl]
    simpa only [one_smul] using satCells_allCells_smul hql 1
  · rw [emx_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [emx_outcomes]
    simp only [outcomesHolds]
    have hcz' := hcz
    have vn := emN_value (F + 3) _ (hcz'.get "wExp" wE) (hcz'.get "numMults" nM)
    have vrn := evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcz'.get "recBase" rb)) vn
    have vlo := valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcz'.get "cb" cb)) vrn (by omega)
    have vhi := valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (hcz'.get "cb" cb)) vn) vrn (by omega)
    have hw : Band.wires newDefs (F + 3) (c.withVar "z" (z : ℂ))
        (.range .c ((SExpr.var "cb").sub ((SExpr.var "recBase").add emN))
          (((SExpr.var "cb").add emN).sub ((SExpr.var "recBase").add emN))) =
        (List.range (nM * wE)).map (fun j ↦ cb + j) := by
      simp only [Band.wires, valN_toN vlo, valN_toN vhi]
      have hrb' : (c.withVar "z" (z : ℂ)).recBase = rb + nM * wE := hrb
      simp only [hrb', beq_self_eq_true, ite_true]
      rw [show cb + nM * wE - (rb + nM * wE) - (cb - (rb + nM * wE)) = nM * wE by omega]
      refine List.map_congr_left (fun j _ ↦ by omega)
    rw [hw, valN_toN (em_E (F + 2) c hc z)]
    rw [bandReadsProb_word cb (nM * wE) _ _ hfit (fun i hi ↦ by
      rw [emQN_bit her hrc, ite_eq_left (by omega), testBit_getRegN]
      simp [hi, show cb + i - cb = i by omega])]
    simp [CmpOp.relR, SExpr.evalF]

/-- the row read with either table -/
theorem emx_semAt (fuel dim : Nat) (c : Ctx) (C : BaseCom dim) :
    SemanticAt sEMx newDefs fuel c dim C ↔
      SemanticAt sEMx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fuel c dim C := by
  have hag := FormalRV.Audit.CainXu2026.Transport.shared_agree
  have hcl := FormalRV.Audit.CainXu2026.Transport.shared_closed
  have hA : StateAssertionHolds newDefs fuel c dim sEMx.assumes =
      StateAssertionHolds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fuel c dim
      sEMx.assumes := by
    funext ρ
    rw [emx_assumes]
    unfold StateAssertionHolds
    rw [assertionHolds_defEnv_congr _ _ _ hag hcl fuel dim _ (by
      simp [Assertion.appsOf, Ket.appsOf, Writer.appsOf, Band.appsOf, SExpr.appsOf, basisKet,
        emP, emN, FormalRV.Audit.CainXu2026.Transport.sharedDefs]) c ρ]
    simp [cregHolds]
  have hP : SemanticPost sEMx newDefs fuel c dim =
      SemanticPost sEMx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fuel c dim := by
    funext ρ
    unfold SemanticPost StateAssertionHolds specOutcomes
    rw [emx_ensures, emx_outcomes,
      assertionHolds_defEnv_congr _ _ _ hag hcl fuel dim _ (by
        simp [Assertion.appsOf, Ket.appsOf, Writer.appsOf, Band.appsOf, SExpr.appsOf, basisKet,
          emQ, emE, emN, FormalRV.Audit.CainXu2026.Transport.sharedDefs]) c ρ]
    simp only [outcomesHolds,
      band_wires_defEnv_congr _ _ _ hag hcl fuel c
        (.range .c ((SExpr.var "cb").sub ((SExpr.var "recBase").add emN))
          (((SExpr.var "cb").add emN).sub ((SExpr.var "recBase").add emN))) (by
        simp [Band.appsOf, SExpr.appsOf, emN, FormalRV.Audit.CainXu2026.Transport.sharedDefs]),
      evalF_defEnv_congr _ _ _ hag hcl fuel emE (by
        simp [CallsWithin, SExpr.appsOf, emE, emN, Transport.sharedDefs]) c,
      evalF_defEnv_congr _ _ _ hag hcl fuel (.lit 1) (by simp [CallsWithin, SExpr.appsOf]) c]
    simp [cregHolds]
  unfold SemanticAt
  rw [hA, hP]

/-- **`cxExpMeasure`'s authored row, records and `outcomes` included**, for the command its
call lowers to (`emx_lower`) -/
theorem emx_semantic (F dim wE xw rb nM cb : Nat) (c : Ctx)
    (hc : Binds c (emBinds dim wE xw rb nM cb)) (hrb : c.recBase = rb + nM * wE) :
    underBinders FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) sEMx.binders c (fun cc ↦
      SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) cc sEMx.requires →
        SemanticAt sEMx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) cc dim
        (emCom dim xw rb cb (nM * wE))) := by
  have h := em_semantic F dim wE xw rb nM cb c hc hrb
  rw [emx_binders] at h
  rw [emx_binders]
  intro z hz hreq
  have hbd := evalF_defEnv_congr newDefs FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    Transport.sharedDefs Transport.shared_agree Transport.shared_closed (F + 3)
    ((SExpr.lit 2).pow (.var "dim")) (by simp [CallsWithin, SExpr.appsOf]) c
  have hr := (holds_defEnv_congr newDefs FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    Transport.sharedDefs Transport.shared_agree Transport.shared_closed (F + 3) sEMx.requires
    (by apps_ok sEMx) _).mpr hreq
  exact (emx_semAt (F + 3) dim _ _).mp (h z (by rw [hbd]; exact hz) hr)

#verify_clean em_semantic
#verify_clean emx_semAt
#verify_clean emx_semantic

end FormalRV.Audit.CainXu2026.ExpMeasure
