import FormalRV.Audit.IonQ.Semantic.Composition.Top
import FormalRV.Audit.IonQ.Semantic.Composition.Event
import FormalRV.Audit.IonQ.Semantic.Composition.Requires
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.WellFormed
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoareInitialState
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# The row `ionq`, for the lowered program

The top row states, for one run (one choice of the masks):

    assumes  {{ |0⟩_q[0, dim) }}
    ensures  {{ |0⟩_q[iqXw, iqXw + w0) }}
    outcomes Pr[ iqGood(ordR, dlog, …, c[…), c[…)) ]  ≥  pGoodNum/pGoodDen

`iq_row`: the lowered program `iqProgCom dim v M`, its windows well formed, off the readout's
records and reading the exponent wires as controls (`Contracts.WinOK`), meets the row
(`Hoare.SemanticAt`) in every context whose two parameters `pGoodNum`, `pGoodDen` state a bound
that the program's probability of a good pair meets (`hgood`).

* The `ensures` is proved: every exponent window wire is measured and reset by its window's
  readout and read as a control by the windows (`Blocks/WellFormed.blkLoop_satCells`).
* The `outcomes` bound is a parameter of the row: the probability of a good pair under the run's
  masks.  The row carries it, with the `ensures`, through the compilation; what the program
  achieves is `Top.iq_top_success`, the mean over the masks.

`good_sum`: the event's probability (`Event.eventProb_eq_band`) is the sum over the good pairs of
the probability that the records read the pair (`Success.outWord`), the form of
`Top.iq_top_success`; `iqGoodProb v C` names that probability for a command `C`.

`iq_top_semantic`: at every context meeting the parsed `requires`, with the callees lowering to
windows that meet `WinOK`, the parsed program lowers to a command that meets the row whenever the
row's bound is at most the command's `iqGoodProb`.  `iq_top_success_prob`: the mean of
`iqGoodProb` over the masks is at least `(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`
(`Top.iq_top_success` at the row's `ordR` and `dlog`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.IonQ.Driver

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqTop iqDefs iqGadgets iqProgram)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.Audit.IonQ.Success
open FormalRV.Shor.DiscreteLog
open FormalRV.QParam.Ex1 (hBandCom zeroKet)
open FormalRV.QParam.ExE (comAsc)
open GEWordContract (Vec word)
open Matrix

/-! ## The parsed clauses -/

/-- The first exponent window wire, as the row writes it. -/
def sXw : SExpr := .add (.add (.mul (.lit 3) (.var "nb")) (.lit 9)) (.mul (.lit 2) (.var "gM"))

/-- The `ensures`: the `w0` exponent window wires in `|0⟩`. -/
def iqOutputWriter : Writer := .ketConst false (.range .q sXw (.add sXw (.var "w0")))

theorem iqTop_assumes : iqTop.assumes =
    some ({ ket := .w (.ketConst false (.range .q (.lit 0) (.var "dim"))) } : Assertion) := rfl

theorem iqTop_ensures : iqTop.ensures = some { ket := .w iqOutputWriter } := rfl

/-- The quantum width of the row: the records start after it. -/
theorem iqTop_qWidth : iqTop.qWidth =
    some (.add (.add (.add (.mul (.lit 3) (.var "nb")) (.lit 10)) (.mul (.lit 2) (.var "gM")))
      (.mul (.lit 2) (.var "w0"))) := rfl

section Clauses

variable (F : Nat) (c : Ctx) (v : String → Nat)

/-- **The parsed `assumes` determines the input**: the all-zero state. -/
theorem assumes_eq_zero (hdim : c.lookupVar "dim" = (v "dim" : ℂ)) (ρ : DensityMat (v "dim"))
    (hvalid : ValidState ρ)
    (hassumes : StateAssertionHolds iqDefs F c (v "dim") iqTop.assumes ρ) :
    ρ = word (v "dim") 0 * (word (v "dim") 0)ᴴ := by
  have hquantum := hassumes.1
  rw [iqTop_assumes] at hquantum
  change satisfiesWriter iqDefs F c (v "dim")
    (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at hquantum
  have hwires := wires_range_zero iqDefs F c (.var "dim") (v "dim")
    (by simpa only [evalF_var_any] using hdim)
  change bandProj (v "dim") ((Band.range .q (.lit 0) (.var "dim")).wires iqDefs F c)
      (fun _ ↦ false) * ρ *
    (bandProj (v "dim") ((Band.range .q (.lit 0) (.var "dim")).wires iqDefs F c)
      (fun _ ↦ false)).conjTranspose = ρ at hquantum
  rw [hwires] at hquantum
  have h0 := FormalRV.Audit.GidneyEkera2021.HoareInitialState.normalized_zero_support (v "dim") ρ
    hvalid.2 hquantum
  have hz : zeroKet (v "dim") = word (v "dim") 0 := by
    unfold zeroKet word
    congr 1
    funext q
    simp
  rw [h0, hz]

/-- **The parsed `ensures` is cell support on the `w0` exponent window wires.** -/
theorem ensures_iff_cells (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (ρ : DensityMat (v "dim")) :
    AssertionHolds iqDefs F c (v "dim") iqTop.ensures ρ ↔
      satCells (v "dim") (zeroBandCells (iqXw v) (v "w0")) ρ := by
  have x (s : String) := valN_var iqDefs F c s (v s) (hv s)
  have hxw : SExpr.evalF iqDefs F c sXw = ((iqXw v : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (x "nb")) (evalF_lit_any _ _ _ 9))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "gM"))
  have hw := wires_range_q iqDefs F c sXw (.add sXw (.var "w0")) (iqXw v) (iqXw v + v "w0") hxw
    (evalF_add_nat _ _ _ _ _ _ _ hxw (x "w0"))
  rw [Nat.add_sub_cancel_left] at hw
  rw [iqTop_ensures]
  change satisfiesWriter iqDefs F c (v "dim") iqOutputWriter ρ ↔ _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ (by rfl)]
  unfold iqOutputWriter
  rw [show writerCells iqDefs F c (.ketConst false (.range .q sXw (.add sXw (.var "w0")))) =
      zeroBandCells (iqXw v) (v "w0") by
    simpa only [zeroBandCells, Nat.one_mul] using
      cellsEq_ketConst_stride iqDefs F c false (.range .q sXw (.add sXw (.var "w0"))) (iqXw v) 1
        (v "w0") hw]

/-- The row's record base is the quantum width. -/
theorem record_base (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hrecord : ∃ width, iqTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqDefs F c width)) :
    c.recBase = iqQ v := by
  obtain ⟨width, hw, hc⟩ := hrecord
  rw [iqTop_qWidth, Option.some.injEq] at hw
  subst hw
  have x (s : String) := valN_var iqDefs F c s (v s) (hv s)
  rw [hc, evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (x "nb")) (evalF_lit_any _ _ _ 10))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "gM")))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "w0")), toN_natCast]

end Clauses

/-! ## The event's probability, over the good pairs -/

/-- **The good words are the good pairs.**  The reading probability summed over the record words
whose two outcomes are a good pair is the sum over the good pairs of the probability that the
records read the pair. -/
theorem good_sum (r d n1 n2 : Nat) (f : Nat → ℂ) :
    (∑ x ∈ Finset.range (2 ^ (n1 + n2)),
        if Good r d n1 n2 (bitWord (Nat.testBit x) n1,
          bitWord (fun j ↦ Nat.testBit x (n1 + j)) n2) then f x else 0) =
      ∑ y ∈ goodOutcomes r d n1 n2, f (outWord n1 n2 y) := by
  have hdec : ∀ y1 < 2 ^ n1, ∀ y2 < 2 ^ n2,
      bitWord (Nat.testBit (y1 + 2 ^ n1 * y2)) n1 = y1 ∧
        bitWord (fun j ↦ Nat.testBit (y1 + 2 ^ n1 * y2) (n1 + j)) n2 = y2 := by
    intro y1 h1 y2 h2
    refine ⟨?_, ?_⟩
    · rw [bitWord_testBit_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · have hfun : (fun j ↦ Nat.testBit (y1 + 2 ^ n1 * y2) (n1 + j)) = Nat.testBit y2 := by
        funext j
        rw [Nat.add_comm n1 j, ← Nat.testBit_div_two_pow,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos n1), Nat.div_eq_of_lt h1, Nat.zero_add]
      rw [hfun, bitWord_testBit_mod, Nat.mod_eq_of_lt h2]
  rw [pow_add, FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ n1) _ (2 ^ n2),
    Finset.sum_comm]
  unfold goodOutcomes
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun y1 ↦ ∑ y2 ∈ Finset.range (2 ^ n2),
      if Good r d n1 n2 (bitWord (Nat.testBit (y1 + 2 ^ n1 * y2)) n1,
        bitWord (fun j ↦ Nat.testBit (y1 + 2 ^ n1 * y2) (n1 + j)) n2)
      then f (y1 + 2 ^ n1 * y2) else 0) (2 ^ n1)]
  refine Finset.sum_congr rfl fun y1 _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun y2 ↦
      if Good r d n1 n2 (bitWord (Nat.testBit (y1.val + 2 ^ n1 * y2)) n1,
        bitWord (fun j ↦ Nat.testBit (y1.val + 2 ^ n1 * y2) (n1 + j)) n2)
      then f (y1.val + 2 ^ n1 * y2) else 0) (2 ^ n2)]
  refine Finset.sum_congr rfl fun y2 _ ↦ ?_
  obtain ⟨e1, e2⟩ := hdec y1.val y1.isLt y2.val y2.isLt
  rw [e1, e2]
  rfl

/-! ## The lowered program is well formed -/

theorem comOK_iqProgCom (dim : Nat) (v : String → Nat) (M : Nat → BaseCom dim)
    (hM : ∀ k < v "nWin" + 1, ComOK (M k)) (hww : v "wWin" ≤ v "w0")
    (hdim : iqR0 v + iqNE v ≤ dim) : ComOK (iqProgCom dim v M) := by
  have hww' := hww
  have hNEd : iqNE v = v "w0" + v "nWin" * v "wWin" := rfl
  have hR : iqR0 v = iqXw v + 2 * v "w0" + 1 + iqRb v := by
    show 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" + iqRb v =
      3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0" + 1 + iqRb v
    omega
  have hc : iqCtl v = iqXw v + 2 * v "w0" := rfl
  have hX : ComOK (Com.embedU (BaseUCom.X (iqCtl v)) : BaseCom dim) :=
    ComOK.embedU (UCom.WellTyped.app1 (by omega))
  have hcells : ∀ m, m ≤ v "nWin" → ComOK (comAsc (iqWinCom dim v M) m) := by
    intro m
    induction m with
    | zero => intro _; exact ComOK.cskip
    | succ m ih =>
        intro hm
        have hmul : (m + 1) * v "wWin" ≤ v "nWin" * v "wWin" := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul] at hmul
        exact ComOK.useq (ih (by omega))
          (ComOK.useq (FormalRV.QParamSpec.BasisForget.comOK_hBandCom dim _ _ (by omega))
            (ComOK.useq (hM (m + 1) (by omega))
              (comOK_qpeRead dim _ _ _ _ _ (by omega) (by omega))))
  exact ComOK.useq hX
    (ComOK.useq (FormalRV.QParamSpec.BasisForget.comOK_hBandCom dim _ _ (by omega))
      (ComOK.useq (hM 0 (by omega))
        (ComOK.useq (comOK_qpeRead dim _ _ _ _ _ (by omega) (by omega))
          (ComOK.useq (hcells (v "nWin") (le_refl _)) hX))))

/-! ## The row -/

/-- **The lowered program meets the row `ionq`**, for the bound its probability of a good pair
meets. -/
theorem iq_row (F : Nat) (c : Ctx) (v : String → Nat) (M : Nat → BaseCom (v "dim"))
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hrecord : ∃ width, iqTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqDefs (F + 6) c width))
    (hww : v "wWin" ≤ v "w0") (hn2 : v "nb" + 2 ≤ iqNE v) (hdim : iqR0 v + iqNE v ≤ v "dim")
    (hM : ∀ k < v "nWin" + 1, WinOK v (M k))
    (hgood : (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤
      ∑ y ∈ goodOutcomes (v "ordR") (v "dlog") (iqNA v) (iqNE v - iqNA v),
        (bandReadsProb (v "dim") ((List.range (iqNE v)).map (fun j ↦ iqR0 v + j))
          (outWord (iqNA v) (iqNE v - iqNA v) y)
          (c_eval (iqProgCom (v "dim") v M) (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re) :
    SemanticAt iqTop iqDefs (F + 6) c (v "dim") (iqProgCom (v "dim") v M) := by
  have hNA : iqNA v = v "nb" + 1 := rfl
  have hNE : iqNE v = iqNA v + (iqNE v - iqNA v) := by omega
  have hNEd : iqNE v = v "w0" + v "nWin" * v "wWin" := rfl
  have hc : iqCtl v = iqXw v + 2 * v "w0" := rfl
  have hR : iqR0 v = iqCtl v + 1 + iqRb v := by
    show 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" + iqRb v =
      3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0" + 1 + iqRb v
    omega
  have hctl : iqCtl v < v "dim" := by omega
  have hbase := record_base (F + 6) c v hv hrecord
  refine semanticAt_of_comOK
    (comOK_iqProgCom (v "dim") v M (fun k hk ↦ (hM k hk).ok) hww hdim)
    ⟨_, iqTop_assumes, rfl⟩ ⟨_, iqTop_ensures, rfl⟩ ?_
  intro ρ hρ
  have hρ0 := assumes_eq_zero (F + 6) c v (hv "dim") ρ hρ.1 hρ.2
  subst hρ0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the `ensures`: the exponent window wires are clear
    refine (ensures_iff_cells (F + 6) c v hv _).mpr ?_
    rw [c_eval_iqProgCom, flag_flip (v "dim") (iqCtl v) hctl]
    have hL : ∀ p ∈ zeroBandCells (iqXw v) (v "w0"),
        iqXw v ≤ p.1 ∧ p.1 < iqXw v + v "w0" ∧ p.2 = false := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
      exact ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
    refine satCells_frame_of_avoids _ (fun p hp ↦ ComAvoids.embedU _ ?_) _ ?_
    · show p.1 ≠ iqCtl v
      have := hL p hp
      omega
    · have hu0 : ∀ z < 2 ^ v "dim",
          (fun z ↦ if z = 2 ^ iqCtl v then (1 : ℂ) else 0) z =
            if z = 2 ^ iqCtl v then 1 else 0 := fun _ _ ↦ rfl
      have hvec := blkVec_indicator (xw := iqXw v) (wE := v "w0") (R0 := iqR0 v) (nE := iqNE v)
        0 0 _ (2 ^ iqCtl v) (Nat.pow_lt_pow_right (by norm_num) hctl) 1 hu0
      rw [one_smul, flag_canonical v (iqNE v)] at hvec
      rw [← hvec]
      exact blkLoop_satCells (by omega) (by omega) (Or.inl (by omega)) M (iqNA v) (iqWid v) _
        (v "nWin" + 1) (fun k _ ↦ iqWid_le v hww k) (le_of_eq (iqPos_last v))
        (fun k hk ↦ (hM k hk).recs) (fun k hk ↦ (hM k hk).ctrl) _
        (fun p hp ↦ by have := hL p hp; omega) hL
  · rw [iqTop_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · -- the `outcomes`: the row's bound against the probability of a good pair
    unfold specOutcomes
    rw [source_outcomes]
    change (SExpr.evalF iqDefs (F + 6) c iqBound).re ≤ _
    rw [bound_value (F + 6) c v hv, eventProb_eq_band (F + 6) c (v "dim") v hv hn2
      (by rw [hbase]; omega), good_sum, hbase, Complex.re_sum]
    refine hgood.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← hNE]

/-! ## The parsed program -/

/-- The probability that the readout's records hold a good pair after the command `C` on
`|0…0⟩`, for the row's group order `ordR` and logarithm `dlog`. -/
noncomputable def iqGoodProb (v : String → Nat) (C : BaseCom (v "dim")) : ℝ :=
  ∑ y ∈ goodOutcomes (v "ordR") (v "dlog") (iqNA v) (iqNE v - iqNA v),
    (bandReadsProb (v "dim") ((List.range (iqNE v)).map (fun j ↦ iqR0 v + j))
      (outWord (iqNA v) (iqNE v - iqNA v) y)
      (c_eval C (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re

/-- **The parsed program meets the row `ionq`** at every context meeting the parsed `requires`,
its callees lowering to windows that meet `WinOK`, whenever the row's bound is at most the
probability of a good pair of the command it lowers to. -/
theorem iq_top_semantic (F fuel f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqDefs (F + 6) c width))
    (hreq : SProp'.holds iqDefs (F + 6) c iqTop.requires)
    (hcon : IqWindows (v "dim") aenv v f0 (fun _ M ↦ WinOK v M)) :
    ∃ C : BaseCom (v "dim"),
      (elabAt iqGadgets aenv (fuel + f0 + 14) env iqProgram).toBaseCom aenv (v "dim") venv 0 =
        some C ∧
      ((v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v C →
        SemanticAt iqTop iqDefs (F + 6) c (v "dim") C) := by
  have R := iq_req_of_requires (F + 6) c v hv hreq
  obtain ⟨hdim, hn2, -⟩ := R.layout
  obtain ⟨M, hP, hlow⟩ := prog_lower (v "dim") fuel f0 aenv env venv v (fun _ M ↦ WinOK v M)
    hargs hcon
  exact ⟨_, hlow, fun hg ↦ iq_row F c v M hv hrecord R.ww hn2 hdim hP hg⟩

/-- **The mean over the masks of the probability of a good pair** of the commands the parsed
program lowers to, from the callees' contracts: `Top.iq_top_success` at the row's `ordR` and
`dlog`. -/
theorem iq_top_success_prob {Ω : Type*} [Fintype Ω] {δ : Type} [DecidableEq δ]
    (fuel f0 : Nat) (aenv : Ω → ArrEnv) (env0 venv : VarEnv) (v : String → Nat)
    (hr : 0 < v "ordR")
    (hargs : ∀ ω name, name ≠ "dim" → (GExpr.var name).eval env0 (aenv ω) = v name)
    (hww : v "wWin" ≤ v "w0") (hn2 : v "nb" + 2 ≤ iqNE v) (hn : iqNE v ≤ 2 * (v "nb" + 1))
    (hdim : iqR0 v + iqNE v ≤ v "dim")
    (mdl : Ω → IqModel δ) (hcon : ∀ ω, IqContracts (v "dim") (aenv ω) v f0 (mdl ω))
    (hcurve : ∀ ω, ∀ e e' : Pair (iqNA v) (iqNE v - iqNA v),
      iqExact v (mdl ω) e → iqExact v (mdl ω) e' →
      (iqData v (mdl ω) e = iqData v (mdl ω) e' ↔
        (e.1.val + v "dlog" * e.2.val) % v "ordR" = (e'.1.val + v "dlog" * e'.2.val) % v "ordR"))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v) (iqNE v - iqNA v),
      ∑ ω, w ω * (if iqExact v (mdl ω) e then 0 else 1) ≤ p) :
    ∃ C : Ω → BaseCom (v "dim"),
      (∀ ω, (elabAt iqGadgets (aenv ω) (fuel + f0 + 14) env0 iqProgram).toBaseCom (aenv ω)
        (v "dim") venv 0 = some (C ω)) ∧
      (max 0 (Real.sqrt (((v "ordR" : ℝ) - 1) / v "ordR" * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
        ∑ ω, w ω * iqGoodProb v (C ω) :=
  iq_top_success (v "ordR") (v "dlog") hr fuel f0 aenv env0 venv v hargs hww hn2 hn hdim mdl hcon
    hcurve w hw0 hw1 p hp

#verify_clean assumes_eq_zero
#verify_clean ensures_iff_cells
#verify_clean record_base
#verify_clean good_sum
#verify_clean comOK_iqProgCom
#verify_clean iq_row
#verify_clean iq_top_semantic
#verify_clean iq_top_success_prob

end FormalRV.Audit.IonQ.Driver
