import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.BasisRow
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.Audit.GidneyEkera2021.Semantic.Contracts.HoareContractChain
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.IdealIQFTRow
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutDischarge
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MajChain

/-!
# Full-state basis row of `gExpAllMeasure`

This module parses the `gExpAllMeasure` gadget of `GE2021.prog` and proves its basis row: per machine
word `z` the gadget measures the exponent band into the records and resets it, mapping
`|setReg(z, cb, n, 0)⟩` to `|setReg(setReg(z, expWire, n, 0), cb, n, e)⟩` with `e = getReg(z, expWire, n)`.
The leaf's action is its own loop of measure-and-reset cells (`erCell_basis`, `erLoop_basis`,
`er_action`), and its call exports the row and the command's well-formedness (`er_block`,
`er_parsedCall`, `er_rowAction`). The module also defines the measure-and-copy words (`EMGeom`, `emPN`,
`emQN`, `em_action`) that the top chain and CainXu2026's `cxExpMeasure` read.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gExpAllMeasure` under its full-state basis row

Per machine word `z` the gadget measures the exponent band into the records and resets it:
`|setReg(z, cb, n, 0)⟩ ↦ |setReg(setReg(z, expWire, n, 0), cb, n, e)⟩`,
`e = getReg(z, expWire, n)`, `n = numMults·wExp`. The leaf's action is its own loop of
measure-and-reset cells (`erLoop_basis`). Its call exports the row and the command's
well-formedness (`ComOK`), which a basis row needs to fix the output's weight. -/

namespace GEFullStatePilot

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisMeasBasis (c_eval_meas_pure emNEg)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open GEWordContract
open Matrix

/-! ### The measure-and-reset cell: `measure q ↦ c[s]; when c[s]: X(q)`

The act transcribes the circuit; the three facts a row reads off are theorems below it. -/

noncomputable def erAct (q c : Nat) (f : BasisFn) : BasisFn :=
  let f1 := if f q then update f c (!f c) else f
  if f1 c then update f1 q (!f1 q) else f1

/-- the cell is a basis map -/
theorem erCell_basis (dim q c : Nat) (hq : q < dim) (hc : c < dim) (f : BasisFn) :
    c_eval (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim q c) (pureOf dim f) = pureOf dim (erAct q c f) := by
  show c_eval (Com.meas c _ _) (c_eval (Com.meas q _ _) (pureOf dim f)) = _
  rw [c_eval_meas_pure dim q hq _ _ f]
  unfold erAct
  by_cases hfq : f q = true
  · rw [if_pos hfq]
    simp only [hfq, if_true]
    rw [c_eval_x_pure dim c hc f, c_eval_meas_pure dim c hc _ _ _]
    by_cases h1 : (update f c (!f c)) c = true
    · rw [if_pos h1, if_pos h1, c_eval_x_pure dim q hq _]
    · rw [if_neg h1, if_neg h1]; rfl
  · simp only [Bool.not_eq_true] at hfq
    rw [if_neg (by simp [hfq])]
    simp only [hfq, Bool.false_eq_true, if_false]
    show c_eval (Com.meas c _ _) (pureOf dim f) = _
    rw [c_eval_meas_pure dim c hc _ _ f]
    by_cases h1 : f c = true
    · rw [if_pos h1, if_pos h1, c_eval_x_pure dim q hq _, hfq]
    · rw [if_neg h1, if_neg h1]; rfl

/-- the record slot ends holding the measured bit -/
theorem erAct_slot (q c : Nat) (f : BasisFn) (hs : f c = false) (hqc : q ≠ c) :
    erAct q c f c = f q := by
  unfold erAct
  split_ifs <;> simp_all [update, Ne.symm hqc]

/-- the measured wire is released to `|0⟩` -/
theorem erAct_src (q c : Nat) (f : BasisFn) (hs : f c = false) (hqc : q ≠ c) :
    erAct q c f q = false := by
  unfold erAct
  split_ifs <;> simp_all [update]

/-- a wire the cell never names is untouched -/
theorem erAct_off (q c : Nat) (f : BasisFn) (w : Nat) (hwq : w ≠ q) (hwc : w ≠ c) :
    erAct q c f w = f w := by
  unfold erAct
  split_ifs <;> simp_all [update]

/-! ### The loop over two unit-stride bands -/

noncomputable def erFold (EW CB : Nat) (m : Nat) (f : BasisFn) : BasisFn :=
  (List.range m).foldl (fun g k => erAct (EW + k) (CB + k) g) f

theorem erFold_zero (EW CB : Nat) (f : BasisFn) : erFold EW CB 0 f = f := rfl

theorem erFold_succ (EW CB m : Nat) (f : BasisFn) :
    erFold EW CB (m + 1) f = erAct (EW + m) (CB + m) (erFold EW CB m f) := by
  unfold erFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-- after `m` trips the first `m` exponent wires are released and their records hold the
bits; the rest are as they started -/
theorem erFold_bands (EW CB N e : Nat) (f : BasisFn)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hE : ∀ i : Nat, i < N → f (EW + i) = Nat.testBit e i)
    (hC : ∀ i : Nat, i < N → f (CB + i) = false) :
    ∀ m : Nat, m ≤ N → ∀ i : Nat, i < N →
        erFold EW CB m f (EW + i) = (if i < m then false else Nat.testBit e i)
      ∧ erFold EW CB m f (CB + i) = (if i < m then Nat.testBit e i else false) := by
  intro m
  induction m with
  | zero =>
      intro _ i hi
      rw [erFold_zero]
      simp only [Nat.not_lt_zero, if_false]
      exact ⟨hE i hi, hC i hi⟩
  | succ n ih =>
      intro hn i hi
      have hnN : n < N := by omega
      obtain ⟨ihE, ihC⟩ := ih (by omega) i hi
      rw [erFold_succ]
      set g : BasisFn := erFold EW CB n f with hg
      have hgCn : g (CB + n) = false := by
        have := (ih (by omega) n hnN).2
        simpa using this
      have hgEn : g (EW + n) = Nat.testBit e n := by
        have := (ih (by omega) n hnN).1
        simpa using this
      by_cases hin : i = n
      · subst hin
        refine ⟨?_, ?_⟩
        · rw [erAct_src (EW + i) (CB + i) g hgCn (fun h => hEC i i hi hi h), if_pos (by omega)]
        · rw [erAct_slot (EW + i) (CB + i) g hgCn (fun h => hEC i i hi hi h), if_pos (by omega),
            hgEn]
      · refine ⟨?_, ?_⟩
        · rw [erAct_off (EW + n) (CB + n) g (EW + i) (by omega) (fun h => hEC i n hi hnN h), ihE]
          by_cases h : i < n
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [erAct_off (EW + n) (CB + n) g (CB + i) (fun h => hEC n i hnN hi h.symm)
            (by omega), ihC]
          by_cases h : i < n
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]

/-- a wire off both bands never moves -/
theorem erFold_off (EW CB N : Nat) (f : BasisFn) (w : Nat)
    (hw : ∀ k : Nat, k < N → w ≠ EW + k ∧ w ≠ CB + k) :
    ∀ m : Nat, m ≤ N → erFold EW CB m f w = f w := by
  intro m
  induction m with
  | zero => intro _; rw [erFold_zero]
  | succ n ih =>
      intro hn
      rw [erFold_succ]
      obtain ⟨h1, h2⟩ := hw n (by omega)
      rw [erAct_off (EW + n) (CB + n) _ w h1 h2]
      exact ih (by omega)

/-- the whole loop is a basis map -/
theorem erLoop_basis (dim EW CB N : Nat)
    (hE : ∀ k : Nat, k < N → EW + k < dim) (hC : ∀ k : Nat, k < N → CB + k < dim)
    (f : BasisFn) :
    c_eval ((List.range N).foldl
        (fun acc k => Com.useq acc (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim (EW + k) (CB + k))) Com.cskip)
        (pureOf dim f)
      = pureOf dim (erFold EW CB N f) :=
  c_eval_loop_basis (fun k => FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim (EW + k) (CB + k))
    (fun k g => erAct (EW + k) (CB + k) g) (List.range N)
    (fun k hk g => by
      have hk' : k < N := List.mem_range.mp hk
      exact erCell_basis dim (EW + k) (CB + k) (hE k hk') (hC k hk') g)
    f

/-! ### The measure-and-copy words

The measure-and-copy loop of `BasisMeasBasis` moves an exponent band into a copy band and the
records. The top chain of `Top/Chain` and CainXu2026's `cxExpMeasure` read these words. -/

abbrev emBinds (dim wE xw rb nM cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("expWire", xw), ("recBase", rb), ("numMults", nM), ("cb", cb)]

/-- three disjoint bands of `n = numMults·wExp` wires, in order -/
structure EMGeom (dim wE xw rb nM cb : Nat) : Prop where
  pos : 0 < nM * wE
  er : xw + nM * wE ≤ rb
  rc : rb + nM * wE ≤ cb
  fit : cb + nM * wE ≤ dim

def emPN (rb cb n z : Nat) : Nat := setRegN (setRegN z rb n 0) cb n 0
def emQN (xw rb cb n z : Nat) : Nat :=
  setRegN (setRegN (setRegN z xw n 0) rb n (getRegN z xw n)) cb n (getRegN z xw n)

/-- the measure-and-copy loop: one cell per exponent wire -/
noncomputable def emCom (dim xw rb cb n : Nat) : BaseCom dim :=
  (List.range n).foldl
    (fun acc k ↦ Com.useq acc (FormalRV.QParamSpec.BasisMeasBasis.emCellCom dim (xw + k) (cb + k)
      (rb + k))) Com.cskip

theorem em_comOK {dim wE xw rb nM cb : Nat} (G : EMGeom dim wE xw rb nM cb) :
    ComOK (emCom dim xw rb cb (nM * wE)) := by
  have ⟨_, her, hrc, hfit⟩ := G
  unfold emCom
  apply comOK_foldl _ _ _ ComOK.cskip
  intro k hk
  have hk' := List.mem_range.mp hk
  exact .useq (.meas (by omega) (.embedU (.app1 (by omega))) .cskip)
    (.meas (by omega) (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (.embedU (.app1 (by omega)))) .cskip)

/-- the post word's bits, band by band -/
theorem emQN_bit {xw rb cb n z q : Nat} (her : xw + n ≤ rb) (hrc : rb + n ≤ cb) :
    (emQN xw rb cb n z).testBit q =
      if cb ≤ q ∧ q < cb + n then z.testBit (xw + (q - cb))
      else if rb ≤ q ∧ q < rb + n then z.testBit (xw + (q - rb))
      else if xw ≤ q ∧ q < xw + n then false else z.testBit q := by
  unfold emQN
  rw [testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_getRegN, testBit_getRegN]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · rw [if_pos h1, if_pos h1]; simp [show q - cb < n by omega]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : rb ≤ q ∧ q < rb + n
    · rw [if_pos h2, if_pos h2]; simp [show q - rb < n by omega]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : xw ≤ q ∧ q < xw + n
      · rw [if_pos h3, if_pos h3]; simp
      · rw [if_neg h3, if_neg h3]

theorem emPN_lt {dim rb cb n z : Nat} (hz : z < 2 ^ dim) (hr : rb + n ≤ dim)
    (hc : cb + n ≤ dim) : emPN rb cb n z < 2 ^ dim :=
  setRegN_lt (setRegN_lt hz hr) hc

theorem emQN_lt {dim xw rb cb n z : Nat} (hz : z < 2 ^ dim) (hx : xw + n ≤ dim)
    (hr : rb + n ≤ dim) (hc : cb + n ≤ dim) : emQN xw rb cb n z < 2 ^ dim :=
  setRegN_lt (setRegN_lt (setRegN_lt hz hx) hr) hc

/-- the measure-and-copy loop's word action -/
theorem em_action {dim wE xw rb nM cb : Nat} (G : EMGeom dim wE xw rb nM cb) (z : Nat) :
    c_eval (emCom dim xw rb cb (nM * wE))
        (word dim (emPN rb cb (nM * wE) z) * (word dim (emPN rb cb (nM * wE) z))ᴴ) =
      word dim (emQN xw rb cb (nM * wE) z) * (word dim (emQN xw rb cb (nM * wE) z))ᴴ := by
  have ⟨_, her, hrc, hfit⟩ := G
  set n := nM * wE
  set p := emPN rb cb n z
  have hpb : ∀ q, p.testBit q = if cb ≤ q ∧ q < cb + n then false
      else if rb ≤ q ∧ q < rb + n then false else z.testBit q := by
    intro q
    simp only [p, emPN, testBit_setRegN, Nat.zero_testBit]
    try (split_ifs <;> first | rfl | omega)
  have hbands := FormalRV.QParamSpec.BasisMeasBasis.emFold_bands xw cb rb n (getRegN z xw n)
    (Nat.testBit p) (fun a b ha hb ↦ by omega) (fun a b ha hb ↦ by omega)
    (fun a b ha hb ↦ by omega)
    (fun i hi ↦ by rw [hpb, if_neg (by omega), if_neg (by omega), testBit_getRegN]; simp [hi])
    (fun i hi ↦ by rw [hpb, if_neg (by omega), if_pos (by omega)])
    (fun i hi ↦ by rw [hpb, if_pos (by omega)]) n le_rfl
  have h := FormalRV.QParamSpec.BasisMeasBasis.emLoop_basis dim xw cb rb n (fun k hk ↦ by omega)
    (fun k hk ↦ by omega) (fun k hk ↦ by omega) (fun k hk ↦ by omega) (Nat.testBit p)
  change c_eval _ (f_to_vec dim (Nat.testBit p) * (f_to_vec dim (Nat.testBit p))ᴴ) = _
  rw [show f_to_vec dim (Nat.testBit p) * (f_to_vec dim (Nat.testBit p))ᴴ =
    FormalRV.QParamSpec.BasisRail.pureOf dim (Nat.testBit p) from rfl]
  unfold emCom
  rw [h]
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _
    (Nat.testBit (emQN xw rb cb n z))]
  intro q hq
  rw [emQN_bit her hrc]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · obtain ⟨i, rfl⟩ : ∃ i, q = cb + i := ⟨q - cb, by omega⟩
    rw [(hbands i (by omega)).2.2, if_pos (by omega), if_pos h1, testBit_getRegN]
    simp [show i < n by omega]
  · rw [if_neg h1]
    by_cases h2 : rb ≤ q ∧ q < rb + n
    · obtain ⟨i, rfl⟩ : ∃ i, q = rb + i := ⟨q - rb, by omega⟩
      rw [(hbands i (by omega)).2.1, if_pos (by omega), if_pos h2, testBit_getRegN]
      simp [show i < n by omega]
    · rw [if_neg h2]
      by_cases h3 : xw ≤ q ∧ q < xw + n
      · obtain ⟨i, rfl⟩ : ∃ i, q = xw + i := ⟨q - xw, by omega⟩
        rw [(hbands i (by omega)).1, if_pos (by omega), if_pos h3]
      · rw [if_neg h3, FormalRV.QParamSpec.BasisMeasBasis.emFold_off xw cb rb n _ q
          (fun k hk ↦ ⟨by omega, by omega, by omega⟩) n le_rfl, hpb, if_neg h1, if_neg h2]

/-! ### GE2021's `gExpAllMeasure` row -/

qparmspec_def newEM from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gExpAllMeasure"

def emN : SExpr := (SExpr.var "numMults").mul (.var "wExp")
def emE : SExpr := .app "getReg" [.var "z", .var "expWire", emN]
def erP : SExpr := .app "setReg" [.var "z", .var "cb", emN, .lit 0]
def erQ : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "expWire", emN, .lit 0], .var "cb", emN, emE]

def erSep : SProp' :=
  .allLt "i" emN (.allLt "j" emN
    (.cmp .ne ((SExpr.var "expWire").add (.var "i")) ((SExpr.var "cb").add (.var "j"))))

def erReq : SProp' :=
  (SProp'.cmp .lt (.lit 0) emN).and
  ((SProp'.cmp .le ((SExpr.var "expWire").add emN) (.var "dim")).and
  ((SProp'.cmp .le ((SExpr.var "cb").add emN) (.var "dim")).and
  (erSep.and (SProp'.cmp .le ((SExpr.var "expWire").add emN) (.var "cb")))))

theorem er_binders : newEM.binders = [("z", some ((SExpr.lit 2).pow (.var "dim")))] := rfl
theorem er_assumes : newEM.assumes = some { ket := basisKet erP } := rfl
theorem er_ensures : newEM.ensures = some { ket := basisKet erQ } := rfl
theorem er_requires : newEM.requires = erReq := rfl

abbrev erBinds (dim wE xw nM cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("expWire", xw), ("numMults", nM), ("cb", cb)]

/-- the row's geometry: the exponent band, then the records -/
structure ERGeom (dim wE xw nM cb : Nat) : Prop where
  pos : 0 < nM * wE
  ec : xw + nM * wE ≤ cb
  fit : cb + nM * wE ≤ dim

def erPN (cb n z : Nat) : Nat := setRegN z cb n 0
def erQN (xw cb n z : Nat) : Nat := setRegN (setRegN z xw n 0) cb n (getRegN z xw n)

theorem emN_value (F : Nat) (c : Ctx) {wE nM : Nat} (hw : c.lookupVar "wExp" = (wE : ℂ))
    (hm : c.lookupVar "numMults" = (nM : ℂ)) :
    SExpr.evalF newDefs F c emN = ((nM * wE : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hm) (valN_var _ _ _ _ _ hw)

theorem er_P (F : Nat) (c : Ctx) {dim wE xw nM cb : Nat}
    (hc : Binds c (erBinds dim wE xw nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 2) (c.withVar "z" (z : ℂ)) erP = (erPN cb (nM * wE) z : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  exact setReg_value newDefs new_setReg_lookup (F + 1) _ _ _ _ _ z cb (nM * wE) 0
    (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (valN_var _ _ _ _ _ (h.get "cb" cb))
    (emN_value _ _ (h.get "wExp" wE) (h.get "numMults" nM)) (evalF_lit_any _ _ _ _)

theorem er_E (F : Nat) (c : Ctx) {dim wE xw nM cb : Nat}
    (hc : Binds c (erBinds dim wE xw nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 1) (c.withVar "z" (z : ℂ)) emE = (getRegN z xw (nM * wE) : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  exact getReg_value newDefs new_getReg_lookup F _ _ _ _ z xw (nM * wE)
    (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (valN_var _ _ _ _ _ (h.get "expWire" xw))
    (emN_value _ _ (h.get "wExp" wE) (h.get "numMults" nM))

theorem er_Q (F : Nat) (c : Ctx) {dim wE xw nM cb : Nat}
    (hc : Binds c (erBinds dim wE xw nM cb)) (z : Nat) :
    SExpr.evalF newDefs (F + 2) (c.withVar "z" (z : ℂ)) erQ = (erQN xw cb (nM * wE) z : ℂ) := by
  have h := hc.bind "z" (by simp) (z : ℂ)
  have hn := fun G ↦ emN_value G _ (h.get "wExp" wE) (h.get "numMults" nM)
  exact setReg_value newDefs new_setReg_lookup (F + 1) _ _ _ _ _ _ cb (nM * wE) _
    (setReg_value newDefs new_setReg_lookup F _ _ _ _ _ z xw (nM * wE) 0
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows c "z" (z : ℂ))) (valN_var _ _ _ _ _ (h.get "expWire" xw))
      (hn F) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (hn (F + 1)) (er_E F c hc z)

theorem er_geom (F : Nat) (c : Ctx) {dim wE xw nM cb : Nat}
    (hc : Binds c (erBinds dim wE xw nM cb)) (hr : SProp'.holds newDefs F c newEM.requires) :
    ERGeom dim wE xw nM cb := by
  rw [er_requires] at hr
  obtain ⟨h1, _, h3, _, h5⟩ := hr
  have vn := emN_value F c (hc.get "wExp" wE) (hc.get "numMults" nM)
  have v := fun (s : String) (x : Nat) (hm : (s, x) ∈ erBinds dim wE xw nM cb) ↦
    valN_var newDefs F c _ _ (hc.get s x hm)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vn h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "expWire" xw (by simp)) vn)
      (v "cb" cb (by simp)) h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "cb" cb (by simp)) vn)
      (v "dim" dim (by simp)) h3⟩

theorem er_sep (F : Nat) (c : Ctx) {dim wE xw nM cb : Nat}
    (hc : Binds c (erBinds dim wE xw nM cb))
    (hsep : ∀ i j, i < nM * wE → j < nM * wE → xw + i ≠ cb + j) :
    SProp'.holds newDefs F c erSep := by
  intro i hi j hj
  have vn := emN_value F c (hc.get "wExp" wE) (hc.get "numMults" nM)
  rw [valN_toN vn] at hi
  have hci := hc.bind "i" (by simp) (i : ℂ)
  rw [valN_toN (emN_value F _ (hci.get "wExp" wE) (hci.get "numMults" nM))] at hj
  have hcj := hci.bind "j" (by simp) (j : ℂ)
  exact holds_ne _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcj.get "expWire" xw))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))))
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcj.get "cb" cb))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) (hsep i j hi hj)

theorem er_req (F : Nat) (c : Ctx) {dim wE xw nM cb : Nat}
    (hc : Binds c (erBinds dim wE xw nM cb)) (G : ERGeom dim wE xw nM cb) :
    SProp'.holds newDefs F c newEM.requires := by
  rw [er_requires]
  have ⟨hpos, hec, hfit⟩ := G
  have vn := emN_value F c (hc.get "wExp" wE) (hc.get "numMults" nM)
  have v := fun (s : String) (x : Nat) (hm : (s, x) ∈ erBinds dim wE xw nM cb) ↦
    valN_var newDefs F c _ _ (hc.get s x hm)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vn hpos,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "expWire" xw (by simp)) vn)
      (v "dim" dim (by simp)) (by omega),
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "cb" cb (by simp)) vn)
      (v "dim" dim (by simp)) hfit,
    er_sep F c hc (fun i j hi hj ↦ by omega),
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v "expWire" xw (by simp)) vn)
      (v "cb" cb (by simp)) hec⟩

/-! ### The leaf's own cells -/

/-- the parsed body, verbatim -/
def erLoop : Circ :=
  Circ.forRange "g" (.lit 0) emNEg
    (Circ.seq
      (Circ.measure ((GExpr.var "expWire").add (.var "g")) ((GExpr.var "cb").add (.var "g")))
      (Circ.cif ((GExpr.var "cb").add (.var "g")) (Circ.X ((GExpr.var "expWire").add (.var "g")))))

/-- the lowered loop: one measure-and-reset cell per exponent wire -/
noncomputable def erCom (dim xw cb n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k ↦ Com.useq acc (FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim (xw + k) (cb + k))) Com.cskip

theorem erLower (genv : GadgetEnv) (dim EW CB N gf : Nat) (env : VarEnv)
    (hNg : emNEg.eval env [] = N)
    (hEWg : ∀ k : Nat, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
    (hCBg : ∀ k : Nat, (GExpr.var "cb").eval (("g", k) :: env) [] = CB)
    (venv : VarEnv) (aenv : ArrEnv) :
    (elabAt genv aenv (gf + 6) env erLoop).toBaseCom aenv dim venv 0
      = some (erCom dim EW CB N) := by
  rw [erLoop, FormalRV.QParam.elab_forRange]
  have hcnt : emNEg.eval env aenv - (GExpr.lit 0).eval env aenv = N := by
    change emNEg.eval env [] - 0 = N
    simpa using hNg
  rw [hcnt]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k => FormalRV.QParamPPM.QuarterRotEncapsulation.mzIntoComC dim (EW + k) (CB + k)) (fun k => ?_) N
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
      FormalRV.QParam.elab_X]
  have h0 : (GExpr.lit 0).eval env [] = 0 := rfl
  have hg : ∀ (nm : String) (base : Nat),
      (∀ x : Nat, (GExpr.var nm).eval (("g", x) :: env) [] = base) →
      ((GExpr.var nm).add (GExpr.var "g")).eval (("g", (GExpr.lit 0).eval env [] + k) :: env) []
        = base + k := by
    intro nm base hb
    show (GExpr.var nm).eval _ [] + (GExpr.var "g").eval _ [] = base + k
    rw [h0, hb (0 + k)]
    congr 1
    simp [nexpr_eval]
  show (some (Com.useq
      (Com.meas (0 + ((GExpr.var "expWire").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) [])
        (Com.embedU (BaseUCom.X (((GExpr.var "cb").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) []))) Com.cskip)
      (Com.meas (((GExpr.var "cb").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) [])
        (Com.embedU (BaseUCom.X (0 + ((GExpr.var "expWire").add (GExpr.var "g")).eval
          (("g", (GExpr.lit 0).eval env [] + k) :: env) []))) Com.cskip)) :
        Option (BaseCom dim)) = _
  rw [hg "expWire" EW hEWg, hg "cb" CB hCBg]
  simp only [Nat.zero_add]
  rfl

theorem er_call (G wE xw nM cb : Nat) (aenv : ArrEnv) (eenv : VarEnv) :
    elabAt geGadgets aenv (G + 7) eenv
      (Circ.call "gExpAllMeasure" [GExpr.lit wE, GExpr.lit xw, GExpr.lit nM, GExpr.lit cb]
        MapExpr.idM) =
      elabAt geGadgets aenv (G + 6)
        [("wExp", wE), ("expWire", xw), ("numMults", nM), ("cb", cb)] erLoop :=
  rfl

theorem er_lower (dim G wE xw nM cb : Nat) (aenv : ArrEnv) (eenv venv : VarEnv) :
    (elabAt geGadgets aenv (G + 7) eenv
      (Circ.call "gExpAllMeasure" [GExpr.lit wE, GExpr.lit xw, GExpr.lit nM, GExpr.lit cb]
        MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (erCom dim xw cb (nM * wE)) := by
  rw [er_call]
  exact erLower geGadgets dim xw cb (nM * wE) G _ (by simp [emNEg, nexpr_eval])
    (fun _ ↦ by simp [nexpr_eval]) (fun _ ↦ by simp [nexpr_eval]) venv aenv

theorem er_comOK {dim wE xw nM cb : Nat} (G : ERGeom dim wE xw nM cb) :
    ComOK (erCom dim xw cb (nM * wE)) := by
  have ⟨_, hec, hfit⟩ := G
  unfold erCom
  apply comOK_foldl _ _ _ ComOK.cskip
  intro k hk
  have hk' := List.mem_range.mp hk
  exact .useq (.meas (by omega) (.embedU (.app1 (by omega))) .cskip)
    (.meas (by omega) (.embedU (.app1 (by omega))) .cskip)

/-- the post word's bits, band by band -/
theorem erQN_bit {xw cb n z q : Nat} :
    (erQN xw cb n z).testBit q =
      if cb ≤ q ∧ q < cb + n then z.testBit (xw + (q - cb))
      else if xw ≤ q ∧ q < xw + n then false else z.testBit q := by
  unfold erQN
  rw [testBit_setRegN, testBit_setRegN, testBit_getRegN]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · rw [if_pos h1, if_pos h1]; simp [show q - cb < n by omega]
  · rw [if_neg h1, if_neg h1]
    by_cases h3 : xw ≤ q ∧ q < xw + n
    · rw [if_pos h3, if_pos h3]; simp
    · rw [if_neg h3, if_neg h3]

/-- The leaf's word action, from its own cells. -/
theorem er_action {dim wE xw nM cb : Nat} (G : ERGeom dim wE xw nM cb) (z : Nat) :
    c_eval (erCom dim xw cb (nM * wE))
        (word dim (erPN cb (nM * wE) z) * (word dim (erPN cb (nM * wE) z))ᴴ) =
      word dim (erQN xw cb (nM * wE) z) * (word dim (erQN xw cb (nM * wE) z))ᴴ := by
  have ⟨_, hec, hfit⟩ := G
  set n := nM * wE
  set p := erPN cb n z
  have hpb : ∀ q, p.testBit q = if cb ≤ q ∧ q < cb + n then false else z.testBit q := by
    intro q
    simp only [p, erPN, testBit_setRegN, Nat.zero_testBit]
  have hbands := erFold_bands xw cb n (getRegN z xw n) (Nat.testBit p)
    (fun a b ha hb ↦ by omega)
    (fun i hi ↦ by rw [hpb, if_neg (by omega), testBit_getRegN]; simp [hi])
    (fun i hi ↦ by rw [hpb, if_pos (by omega)]) n le_rfl
  have h := erLoop_basis dim xw cb n (fun k hk ↦ by omega) (fun k hk ↦ by omega) (Nat.testBit p)
  change c_eval _ (f_to_vec dim (Nat.testBit p) * (f_to_vec dim (Nat.testBit p))ᴴ) = _
  rw [show f_to_vec dim (Nat.testBit p) * (f_to_vec dim (Nat.testBit p))ᴴ =
    FormalRV.QParamSpec.BasisRail.pureOf dim (Nat.testBit p) from rfl]
  unfold erCom
  rw [h]
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _
    (Nat.testBit (erQN xw cb n z))]
  intro q hq
  rw [erQN_bit]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · obtain ⟨i, rfl⟩ : ∃ i, q = cb + i := ⟨q - cb, by omega⟩
    rw [(hbands i (by omega)).2, if_pos (by omega), if_pos h1, testBit_getRegN]
    simp [show i < n by omega]
  · rw [if_neg h1]
    by_cases h3 : xw ≤ q ∧ q < xw + n
    · obtain ⟨i, rfl⟩ : ∃ i, q = xw + i := ⟨q - xw, by omega⟩
      rw [(hbands i (by omega)).1, if_pos (by omega), if_pos h3]
    · rw [if_neg h3, erFold_off xw cb n _ q (fun k hk ↦ ⟨by omega, by omega⟩) n le_rfl, hpb,
        if_neg h1]

theorem erPN_lt {dim cb n z : Nat} (hz : z < 2 ^ dim) (hc : cb + n ≤ dim) :
    erPN cb n z < 2 ^ dim :=
  setRegN_lt hz hc

theorem erQN_lt {dim xw cb n z : Nat} (hz : z < 2 ^ dim) (hx : xw + n ≤ dim)
    (hc : cb + n ≤ dim) : erQN xw cb n z < 2 ^ dim :=
  setRegN_lt (setRegN_lt hz hx) hc

/-- The full-state `gExpAllMeasure` row, from the leaf's own cells. -/
theorem er_block (F dim wE xw nM cb : Nat) (c : Ctx)
    (hc : Binds c (erBinds dim wE xw nM cb)) :
    Block newEM newDefs (F + 3) c dim (erCom dim xw cb (nM * wE)) := by
  by_cases hG : ERGeom dim wE xw nM cb
  · have ⟨_, hec, hfit⟩ := hG
    exact block_of_basisAction newEM newDefs (F + 3) dim c _ erP erQ
      (erPN cb (nM * wE)) (erQN xw cb (nM * wE)) _ _ er_binders er_assumes rfl
      er_ensures rfl (hc.get "dim" dim) (er_P (F + 1) c hc) (er_Q (F + 1) c hc)
      (fun z hz ↦ erPN_lt hz hfit) (fun z hz ↦ erQN_lt hz (by omega) hfit)
      (fun z _ _ ↦ er_action hG z)
  · unfold Block
    rw [er_binders]
    intro z _ hr
    exact absurd (er_geom (F + 3) _ (hc.bind "z" (by simp) (z : ℂ)) hr) hG

/-- The parsed `gExpAllMeasure` call meets its row and is well formed. -/
theorem er_parsedCall (F G dim wE xw nM cb : Nat) (c : Ctx)
    (hc : Binds c (erBinds dim wE xw nM cb)) (hG : ERGeom dim wE xw nM cb)
    (aenv : ArrEnv) (eenv venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 7) eenv
        (Circ.call "gExpAllMeasure" [GExpr.lit wE, GExpr.lit xw, GExpr.lit nM, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newEM newDefs (F + 3) c dim C ∧ ComOK C :=
  ⟨_, er_lower dim G wE xw nM cb aenv eenv venv, er_block F dim wE xw nM cb c hc, er_comOK hG⟩

/-- the `gExpAllMeasure` row's word action, read from the row and well-formedness alone -/
theorem er_rowAction (F dim wE xw nM cb : Nat) (c : Ctx)
    (hc : Binds c (erBinds dim wE xw nM cb)) (hG : ERGeom dim wE xw nM cb)
    (C : BaseCom dim) (hOK : ComOK C) (hrow : Block newEM newDefs (F + 3) c dim C)
    (z : Nat) (hz : z < 2 ^ dim) :
    c_eval C (word dim (erPN cb (nM * wE) z) * (word dim (erPN cb (nM * wE) z))ᴴ) =
      word dim (erQN xw cb (nM * wE) z) * (word dim (erQN xw cb (nM * wE) z))ᴴ := by
  have ⟨_, hec, hfit⟩ := hG
  exact basisAction_of_block newEM newDefs (F + 3) dim c C erP erQ (erPN cb (nM * wE))
    (erQN xw cb (nM * wE)) _ _ er_binders er_assumes rfl er_ensures rfl (hc.get "dim" dim)
    (er_P (F + 1) c hc) (er_Q (F + 1) c hc) (fun z hz ↦ erPN_lt hz hfit)
    (fun z hz ↦ erQN_lt hz (by omega) hfit) hOK hrow z hz
    (er_req _ _ (hc.bind "z" (by simp) (z : ℂ)) hG)

#verify_clean em_action
#verify_clean er_lower
#verify_clean er_action
#verify_clean er_block
#verify_clean er_parsedCall
#verify_clean er_rowAction

end GEFullStatePilot
