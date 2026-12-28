import FormalRV.Audit.Jacinto2026.Semantic.Composition.Lower
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadBaseEvent
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFinal
import FormalRV.Audit.Jacinto2026.Semantic.Composition.MulContract
import FormalRV.Audit.Jacinto2026.Semantic.Composition.CosetContract
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareRecoverEvent

/-!
# `jacinto2026`, from its new gadgets' contracts

The source program lowers to the flip of `aBase`, the two coset initialisers and the window loop
(`Lower.prog_lower`), every callee as its contract states (`Contracts.JcContracts`, the named
premises).  The initialisers leave the branch family before any window (`Contracts.jc_prefix`);
the window loop, each multiplication GE2021's runway word map at one piece (`Words.jcMul_word`),
leaves the final branch family (`Semiclassical.qpe_loop`); its records read an outcome recoverable
by Ekerå's lattice step with probability at least `1 − ehTail − 2^{−ehB}`
(`Semiclassical.qpe_bound` at `P = 1`, where the runway wrap condition holds outright).

`jc_top_semantic` is the source row of `jacinto2026`, conditional on `JcContracts`;
`jc_top_semantic_of_cosets` the same row with the multiplication's contract discharged
(`MulContract.jc_mult_contract`), conditional on the coset initialisers' (`JcCosetContracts`) and
on the program's table array holding `T`; `jc_top_semantic_full` the row with both contracts
discharged (`CosetContract.jc_coset_contracts`), its only premises the context's and the program's
arrays agreeing on `T`, `KC` and `KCbar`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped ComplexOrder BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj)
open FormalRV.QParam.GateLang
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets jcProgram jcDefs jcTop)
open FormalRV.Audit.Shared.WordContract (word Cells PairAction MargAction mem_gapRest)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpeW_le qpeRead qpeRun qpeRecs qpeRecs_mem qpePhi
  qpePos qpePos_window qpeRegs qpeRegs_lt qpeRegs_succ qpe_loop qpe_bound QPELayout qpeWord
  qpeWord_bit)
open FormalRV.QParam.Ex1 (hBandCom)
open Matrix

/-! ## The `ensures` -/

/-- Jacinto's `ensures`, as the reader parses it. -/
def jcOutputWriter : Writer :=
  .tensor (.ketConst false (.range .q (.var "expWire") (.add (.var "expWire") (.var "wExp"))))
    (.ketConst false (.range .q (.var "cBase") (.add (.var "tBase") (.var "bits"))))

theorem jcTop_ensures : jcTop.ensures = some { ket := .w jcOutputWriter } := rfl

/-- **Jacinto's `ensures` is cell support on the window wires and the scratch.** -/
theorem jc_ensures_iff_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (htc : v "tBase" + v "bits" = v "cBase" + jcNS v)
    (ρ : DensityMat (v "dim")) :
    AssertionHolds jcDefs (F + 6) c (v "dim") jcTop.ensures ρ ↔
      satCells (v "dim") (zeroBandCells (v "expWire") (v "wExp") ++
        zeroBandCells (v "cBase") (jcNS v)) ρ := by
  have x (f : Nat) (s : String) := valN_var jcDefs f c s (v s) (hv s)
  have hzr : ∀ (lo hi : SExpr) (a n : Nat), SExpr.evalF jcDefs (F + 6) c lo = (a : ℂ) →
      SExpr.evalF jcDefs (F + 6) c hi = ((a + n : Nat) : ℂ) →
      writerCells jcDefs (F + 6) c (.ketConst false (.range .q lo hi)) = zeroBandCells a n := by
    intro lo hi a n hl hh
    have hw := wires_range_q jcDefs (F + 6) c lo hi a (a + n) hl hh
    rw [Nat.add_sub_cancel_left] at hw
    simpa only [zeroBandCells, Nat.one_mul] using
      cellsEq_ketConst_stride jcDefs (F + 6) c false (.range .q lo hi) a 1 n hw
  rw [jcTop_ensures]
  change satisfiesWriter jcDefs (F + 6) c (v "dim") jcOutputWriter ρ ↔ _
  rw [satisfiesWriter_iff_satCells _ _ _ _ _ (by rfl)]
  unfold jcOutputWriter
  rw [writerCells_tensor,
    hzr _ _ _ _ (x _ "expWire") (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp")),
    hzr _ _ _ _ (x _ "cBase")
      (by rw [← htc]; exact evalF_add_nat _ _ _ _ _ _ _ (x _ "tBase") (x _ "bits"))]

/-! ## The row -/

section Row

open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.QParam (elabAt)

/-- The source outcome: GE2021's recoverable-event bound over the records from `readBase`. -/
theorem source_outcomes :
    jcTop.outcomes = .prPred FormalRV.Audit.ReadBaseEvent.eventRec .ge
      FormalRV.Audit.SharedGadgets.HoareReadoutEvent.recBound := rfl

/-- **The final state of `jacinto2026`.** For every context meeting the top `requires`, if the
contracts hold, the parsed program lowers to `jcProgCom`, and the state it leaves on `|0⟩`, the
records off the readout forgotten, is the branch family of the recycled-window phase estimation
after every exponent bit. The forgotten records lie below the readout. The outcome bound
(`jc_top_semantic`, `TopCompl.jc_recoverable_compl`) is read off this. -/
theorem jc_final_family (F fuel f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (hcon : JcContracts (v "dim") aenv v T f0) :
    ∃ (CA CB : BaseCom (v "dim")) (Mf : Nat → BaseCom (v "dim")),
      (elabAt jcGadgets aenv (fuel + f0 + 13) env jcProgram).toBaseCom aenv (v "dim") venv 0 =
        some (jcProgCom (v "dim") (v "aBase") (v "expWire") (jcRb v + v "readBase") (v "nA")
        (v "wExp") (jcNE v) (v "numFullExp") CA CB Mf) ∧
      forgetRest (v "dim") (qpeRecs (v "dim") (jcC0 v) (v "windowRecords") (v "numMults") ++
        (recBand (v "dim") (jcRb v + v "initRec") (v "initRec") ++
          recBand (v "dim") (jcRb v) (v "initRec")))
        (c_eval (jcProgCom (v "dim") (v "aBase") (v "expWire") (jcRb v + v "readBase") (v "nA")
        (v "wExp") (jcNE v) (v "numFullExp") CA CB Mf)
          (word (v "dim") 0 * (word (v "dim") 0)ᴴ)) =
      (∑ r ∈ Finset.range (2 ^ jcNE v),
        qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
            (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
              (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
            (v "nA") (jcNE v) r *
          (qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
            (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
              (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
            (v "nA") (jcNE v) r)ᴴ) ∧
      (∀ w ∈ (qpeRecs (v "dim") (jcC0 v) (v "windowRecords") (v "numMults") ++
        (recBand (v "dim") (jcRb v + v "initRec") (v "initRec") ++
          recBand (v "dim") (jcRb v) (v "initRec"))),
        jcRb v ≤ w ∧ w < jcRb v + v "readBase") := by
  have R := jc_req_of_requires F c v T hv hT hreq
  -- the point
  have hb := R.bits
  have hwE := R.wExp
  have hwM := R.wMul
  have hnA := R.nA
  have hL := R.ehL
  have hM := R.ehM
  have hjL := R.jL
  have hcm0 := R.cm0
  have hcmb := R.cmb
  have hnE : v "nA" + v "ehL" = 3029 := by rw [hnA, hL, hM]
  have hnM : v "numMults" = 606 := by rw [R.nM, hnE, hwE]
  have hnF : v "numFullExp" = 605 := by have := R.nFE; omega
  have hqF : ∀ k < v "numFullExp", qpeW (v "wExp") (jcNE v) k = v "wExp" := by
    intro k hk
    unfold qpeW jcNE
    rw [hnE, hwE]
    rw [hnF] at hk
    split_ifs <;> omega
  have hqL : qpeW (v "wExp") (jcNE v) (v "numFullExp") = jcNE v - v "numFullExp" * v "wExp" := by
    unfold qpeW jcNE
    rw [hnE, hwE, hnF]
    decide
  have hX := R.wr
  have hrb := R.rb
  have hiR := R.initRec
  have hrecS := R.recS
  have hxa := R.xa
  have hab := R.ab
  have hbc := R.bc
  have htc := R.tc
  have hfit := R.fit
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hrec : c.recBase = jcRb v := by
    obtain ⟨width, hw, hr⟩ := hrecord
    have hq : jcTop.qWidth = some (.add (.var "tBase") (.var "bits")) := rfl
    rw [hq] at hw
    cases Option.some.inj hw
    simpa only [evalF_add_any, evalF_var_any, hv, ← Nat.cast_add, toN_natCast] using hr
  -- the program, lowered
  obtain ⟨CA, CB, Mf, hA, hB, hav, hMf, hlow⟩ :=
    prog_lower (v "dim") fuel f0 aenv env venv v T hargs hcon R.nFE hqF hqL
  -- the prefix
  have h0 := jc_prefix (dim := v "dim") (aB := v "aBase") (bB := v "bBase") (L := v "jL")
    (G := v "bits") (cm := v "cm") (N := v "N") (xw := v "expWire") (wE := v "wExp")
    (sB := v "cBase") (nS := jcNS v) (rb := jcRb v) (iR := v "initRec")
    (R0 := jcRb v + v "readBase") (nE := jcNE v) T (v "wMul") (v "numWinMul") (v "tSize")
    (v "nA") hjL (by omega) hcm0 hN1 R.Nbits hxa hab hbc (by unfold jcNS jcRb; omega)
    (by unfold jcRb; omega) (by unfold jcRb jcNE; omega) CA CB hA hB hav
  -- the window loop
  have eRb : jcRb v = v "tBase" + v "bits" := rfl
  have eNS : jcNS v = v "jL" - 1 + v "bits" := rfl
  have eNE : jcNE v = v "nA" + v "ehL" := rfl
  have eC0 : jcC0 v = v "tBase" + v "bits" + 2 * v "initRec" := rfl
  have hL1 : 1 * v "jL" = v "jL" := Nat.one_mul _
  have LY : QPELayout (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
      (jcRb v + v "readBase") (jcNE v) := by
    rw [hL1]
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  have hcov : ∀ k < v "numMults", k * v "wExp" < jcNE v := by
    intro k hk
    rw [eNE, hnE, hwE]
    rw [hnM] at hk
    omega
  have hkX : ∀ k < v "numMults", k * v "windowRecords" + v "windowRecords" ≤
      v "numMults" * v "windowRecords" := by
    intro k hk
    have := Nat.mul_le_mul_right (v "windowRecords") (show k + 1 ≤ v "numMults" by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hB0 : ∀ q ∈ recBand (v "dim") (jcRb v + v "initRec") (v "initRec") ++
      recBand (v "dim") (jcRb v) (v "initRec"), jcRb v ≤ q ∧ q < jcC0 v := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have := (mem_gapRest (by omega) q).mp hq
      omega
    · have := (mem_gapRest (by omega) q).mp hq
      omega
  have hρ0 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving CB _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving CA _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (Com.embedU (BaseUCom.X (v "aBase"))) _
      (Matrix.posSemidef_self_mul_conjTranspose (word (v "dim") 0))))
  have hloop := qpe_loop (dim := v "dim") (K := 0) LY (Nat.two_pow_pos _) (by omega) (by omega)
    (by omega) (by omega) (Pcm := 1 * v "cm") (nA := v "nA")
    (nM := v "numMults") (b0 := jcRb v) (c0 := jcC0 v) (X := v "windowRecords") (by omega)
    (by omega) hcov (by omega) (Or.inr (by omega))
    (Or.inl (by omega)) (by omega) _ hB0
    (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N") (v "wExp") (v "wMul") (v "numWinMul")
      (v "tSize")) Mf
    (fun k ↦ jcMulPre (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords") (v "windowRecords"))
    (fun k ↦ jcMulOut T (v "bits") (v "jL") (v "aBase") (v "bBase") (v "expWire") (v "wExp")
      (v "wMul") (v "numWinMul") (v "tSize") k (v "cBase") (jcNS v)
      (jcC0 v + k * v "windowRecords") (v "windowRecords"))
    (fun k ↦ jcClearCells (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords")
      (v "windowRecords"))
    (fun k _ ↦ FormalRV.Audit.SharedGadgets.FullState.had_pairAction (v "dim") (v "expWire") _
      (by have := qpeW_le (v "wExp") (jcNE v) k; omega))
    hMf
    (fun k hk regs a r ↦ by
      have := hkX k hk
      rw [jcClearCells_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> rw [qpeWord_bit] <;> split_ifs <;>
        first | omega | simp)
    (fun k hk c hc ↦ by
      have := hkX k hk
      simp only [jcClearCells, List.mem_append] at hc
      rcases hc with hc | hc <;>
        obtain ⟨j, hj, rfl⟩ := (FormalRV.QParamSpec.Hoare.mem_zeroBandCells _ _ _).mp hc <;>
        dsimp only <;> omega)
    (fun k _ x _ hx ↦ jcClearCells_pre x hx)
    (fun k hk x _ _ q hq1 hq2 ↦ jcMulOut_off x q (by
      have := hkX k hk
      unfold JcMulWrites; omega))
    (fun k hk B hBq x _ _ ↦ jcMulOut_clrN B x (fun q hq ↦ by
      have := hBq q hq
      have := hkX k hk
      refine ⟨by unfold JcMulWrites; omega,
        Or.inr (by omega)⟩))
    (fun k _ x _ _ q hq1 hq2 ↦ jcMulOut_band x q hq1 hq2)
    (fun k hk x hx a ha r ↦ by
      obtain ⟨hp, -⟩ := qpePos_window (hcov k hk)
      have hx2 : x.2 < 2 ^ (k * v "wExp") := by
        simp only [FormalRV.Audit.Shared.Runway.ixSet, Finset.mem_product, Finset.mem_range] at hx
        rw [← hp]; exact hx.2
      have ha' : a < 2 ^ v "wExp" := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num)
        (qpeW_le (v "wExp") (jcNE v) k))
      obtain ⟨b1, b2⟩ := qpeRegs_lt T 1 (v "bits") (v "jL") (v "cm") (v "N") (v "wExp") (v "wMul")
        (v "numWinMul") (v "tSize") hjL k x
      rw [hL1] at b1 b2 ⊢
      have := hkX k hk
      rw [jcMul_word hxa hab hbc (by omega)
          (by omega) _ b1 b2 a r ha', hp,
        qpeRegs_succ T 1 (v "bits") (v "jL") (v "cm") (v "N") (v "wExp") (v "wMul")
          (v "numWinMul") (v "tSize") k x a hx2 ha'])
    _ hρ0 h0 (v "numMults") le_rfl
  rw [show qpePos (v "wExp") (jcNE v) (v "numMults") = jcNE v by
    unfold qpePos; rw [eNE, hnM, hwE, hnE]; decide] at hloop
  -- the final state
  obtain ⟨ρf, hρf⟩ : ∃ ρ, ρ = c_eval (jcProgCom (v "dim") (v "aBase") (v "expWire")
      (jcRb v + v "readBase") (v "nA") (v "wExp") (jcNE v) (v "numFullExp") CA CB Mf)
      (word (v "dim") 0 * (word (v "dim") 0)ᴴ) := ⟨_, rfl⟩
  have hfam : forgetRest (v "dim") (qpeRecs (v "dim") (jcC0 v) (v "windowRecords") (v "numMults") ++
      (recBand (v "dim") (jcRb v + v "initRec") (v "initRec") ++
        recBand (v "dim") (jcRb v) (v "initRec"))) ρf =
      ∑ r ∈ Finset.range (2 ^ jcNE v),
        qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
            (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
              (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
            (v "nA") (jcNE v) r *
          (qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
            (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
              (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
            (v "nA") (jcNE v) r)ᴴ := by
    rw [hρf, c_eval_jcProgCom, show v "numFullExp" + 1 = v "numMults" from R.nFE]
    exact hloop
  have hpsd : ρf.PosSemidef := by
    rw [hρf]
    exact FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (Matrix.posSemidef_self_mul_conjTranspose _)
  have hrecs := qpeRecs_mem (v "dim") (jcC0 v) (v "windowRecords") (v "numMults") (by omega)
  have hBall : ∀ w ∈ qpeRecs (v "dim") (jcC0 v) (v "windowRecords") (v "numMults") ++
      (recBand (v "dim") (jcRb v + v "initRec") (v "initRec") ++
        recBand (v "dim") (jcRb v) (v "initRec")),
      jcRb v ≤ w ∧ w < jcRb v + v "readBase" := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have := hrecs w hw; omega
    · have := hB0 w hw; omega
  exact ⟨CA, CB, Mf, hlow, hρf ▸ hfam, hBall⟩

/-- **`jacinto2026`, from its new gadgets' contracts.**  For every context meeting the top
`requires`, if the coset initialisers and the windowed multiplications meet their contracts
(`JcContracts`), the parsed program lowers to a command that meets the parsed
`assumes`/`ensures`/`outcomes` and keeps states valid: the recycled-window readout reads an
outcome recoverable by Ekerå's lattice step with probability at least `1 − ehTail − 2^{−ehB}`. -/
theorem jc_top_semantic (F fuel f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (hcon : JcContracts (v "dim") aenv v T f0) :
    ∃ B : BaseCom (v "dim"),
      (elabAt jcGadgets aenv (fuel + f0 + 13) env jcProgram).toBaseCom aenv (v "dim") venv 0 =
        some B ∧
      SemanticAt jcTop jcDefs (F + 6) c (v "dim") B := by
  have R := jc_req_of_requires F c v T hv hT hreq
  -- the point
  have hb := R.bits
  have hwE := R.wExp
  have hwM := R.wMul
  have hnA := R.nA
  have hL := R.ehL
  have hM := R.ehM
  have hjL := R.jL
  have hcm0 := R.cm0
  have hcmb := R.cmb
  have hnE : v "nA" + v "ehL" = 3029 := by rw [hnA, hL, hM]
  have hnM : v "numMults" = 606 := by rw [R.nM, hnE, hwE]
  have hnF : v "numFullExp" = 605 := by have := R.nFE; omega
  have hqF : ∀ k < v "numFullExp", qpeW (v "wExp") (jcNE v) k = v "wExp" := by
    intro k hk
    unfold qpeW jcNE
    rw [hnE, hwE]
    rw [hnF] at hk
    split_ifs <;> omega
  have hqL : qpeW (v "wExp") (jcNE v) (v "numFullExp") = jcNE v - v "numFullExp" * v "wExp" := by
    unfold qpeW jcNE
    rw [hnE, hwE, hnF]
    decide
  have hX := R.wr
  have hrb := R.rb
  have hiR := R.initRec
  have hrecS := R.recS
  have hxa := R.xa
  have hab := R.ab
  have hbc := R.bc
  have htc := R.tc
  have hfit := R.fit
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hrec : c.recBase = jcRb v := by
    obtain ⟨width, hw, hr⟩ := hrecord
    have hq : jcTop.qWidth = some (.add (.var "tBase") (.var "bits")) := rfl
    rw [hq] at hw
    cases Option.some.inj hw
    simpa only [evalF_add_any, evalF_var_any, hv, ← Nat.cast_add, toN_natCast] using hr
  -- the program's final state
  obtain ⟨CA, CB, Mf, hlow, hfam0, hBall⟩ := jc_final_family F fuel f0 env venv aenv c v T hv hargs
    hrecord hT hreq hcon
  have eRb : jcRb v = v "tBase" + v "bits" := rfl
  have eNS : jcNS v = v "jL" - 1 + v "bits" := rfl
  have eNE : jcNE v = v "nA" + v "ehL" := rfl
  have eC0 : jcC0 v = v "tBase" + v "bits" + 2 * v "initRec" := rfl
  have hL1 : 1 * v "jL" = v "jL" := Nat.one_mul _
  obtain ⟨ρf, hρf⟩ : ∃ ρ, ρ = c_eval (jcProgCom (v "dim") (v "aBase") (v "expWire")
      (jcRb v + v "readBase") (v "nA") (v "wExp") (jcNE v) (v "numFullExp") CA CB Mf)
      (word (v "dim") 0 * (word (v "dim") 0)ᴴ) := ⟨_, rfl⟩
  have hfam := hfam0
  rw [← hρf] at hfam
  have hpsd : ρf.PosSemidef := by
    rw [hρf]
    exact FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (Matrix.posSemidef_self_mul_conjTranspose _)
  -- the bound
  obtain ⟨p, q, hpp, hqq, hpq, hNpq, hD⟩ := R.factors
  have hcop : (v "g").Coprime (v "N") := Nat.coprime_of_mul_modEq_one (v "gInv") R.ginv
  have hcover : Runway.vwWidthN 1 (v "bits") (v "jL") ≤ v "numWinMul" * v "wMul" := by
    have h1 := Nat.div_add_mod (v "jL" + v "wMul" - 1) (v "wMul")
    have h2 := Nat.mod_lt (v "jL" + v "wMul" - 1) (show 0 < v "wMul" by omega)
    rw [← R.nWc, Nat.mul_comm] at h1
    simp only [FormalRV.Audit.Shared.Runway.vwWidthN, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    omega
  have LY' : QPELayout (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
      (jcRb v + v "readBase") (v "ehL" + v "ehM" + v "ehL") := by
    rw [hL1]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hfam' := hfam
  rw [eNE, hnA] at hfam'
  obtain ⟨hbound0, htrace⟩ := qpe_bound T c (P := 1) (G := v "bits") (L := v "jL") (cm := v "cm")
    (N := v "N") (g := v "g") (gInv := v "gInv") (d := v "ehD") (wM := v "wMul")
    (nM := v "numMults") (nW := v "numWinMul") (tSize := v "tSize") (ℓ := v "ehL") (m := v "ehM")
    (A := v "ehA") (r₀ := v "ehR0") (B := v "ehB") (J0 := 1) LY' (Nat.two_pow_pos _)
    (by omega) (by omega) (by omega) (by omega) hjL (by norm_num) (by omega) (by omega)
    (by omega) hN1 hpp hqq hpq hNpq R.odd hD hcop R.ginv
    (le_of_lt (by rw [Nat.one_mul]; exact R.Nbits)) (Or.inl rfl) hcover
    (fun k hk pass hpass j hj a ha ↦ by
      have h := R.table k hk pass hpass j hj a (by rw [R.ts]; exact ha)
      rw [show (v "bits" + v "bits" - 1) / v "bits" = 1 by rw [hb], hnA] at h
      exact h)
    (by omega) (by rw [hL, hM, hnM, hwE]; norm_num) R.ehD (by rw [← hnA]; exact R.guard)
    (by rw [← hnA]; exact R.nA5) R.ehA R.ehR0 R.ehR0M
    (by
      have h := R.budget
      rwa [show 1 * v "numWinMul" + 1 + 1 = v "numWinMul" + 2 by ring])
    ρf _ (fun w hw ↦ by have := hBall w hw; omega) (fun w hw ↦ Or.inl (hBall w hw).2) hfam'
  -- the `ensures`
  obtain ⟨Lc, hLc⟩ : ∃ L : List (Nat × Bool), L = zeroBandCells (v "expWire") (v "wExp") ++
      zeroBandCells (v "cBase") (jcNS v) := ⟨_, rfl⟩
  have hLpos : ∀ p ∈ Lc, ((v "expWire" ≤ p.1 ∧ p.1 < v "expWire" + v "wExp") ∨
      (v "cBase" ≤ p.1 ∧ p.1 < v "cBase" + jcNS v)) ∧ p.2 = false := by
    intro p hp
    simp only [hLc, List.mem_append] at hp
    rcases hp with hp | hp <;> obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp <;>
      exact ⟨by dsimp only; omega, rfl⟩
  have hLlt : ∀ p ∈ Lc, p.1 < v "dim" := fun p hp ↦ by have := (hLpos p hp).1; omega
  have hLdis : ∀ p ∈ Lc, ∀ w ∈ qpeRecs (v "dim") (jcC0 v) (v "windowRecords") (v "numMults") ++
      (recBand (v "dim") (jcRb v + v "initRec") (v "initRec") ++
        recBand (v "dim") (jcRb v) (v "initRec")), p.1 ≠ w := fun p hp w hw ↦ by
    have := (hLpos p hp).1; have := hBall w hw; omega
  have hcells : ∀ (regs : Nat × Nat) (r : Nat), Cells Lc (qpeWord 0 (v "aBase") (v "bBase")
      (1 * v "jL") (v "expWire") (v "wExp") (jcRb v + v "readBase") (jcNE v) regs 0 r) := by
    intro regs r p hp
    obtain ⟨hq, hp2⟩ := hLpos p hp
    rw [hp2, qpeWord_bit, hL1]
    split_ifs <;> first | omega | simp
  have hsat : satCells (v "dim") Lc (∑ r ∈ Finset.range (2 ^ jcNE v),
      qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
          (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
            (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
          (v "nA") (jcNE v) r *
        (qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
          (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
            (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
          (v "nA") (jcNE v) r)ᴴ) := by
    unfold satCells
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    have hfix : cellsProj (v "dim") Lc * qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL")
        (v "expWire") (v "wExp") (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL")
          (v "cm") (v "N") (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults"))
        (1 * v "cm") (v "nA") (jcNE v) r =
        qpePhi (v "dim") 0 (v "aBase") (v "bBase") (1 * v "jL") (v "expWire") (v "wExp")
          (jcRb v + v "readBase") (jcNE v) (qpeRegs T 1 (v "bits") (v "jL") (v "cm") (v "N")
            (v "wExp") (v "wMul") (v "numWinMul") (v "tSize") (v "numMults")) (1 * v "cm")
          (v "nA") (jcNE v) r := by
      unfold qpePhi
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Matrix.mul_smul, FullState.cellsProj_word_of_cells hLlt (hcells _ r)]
    rw [← Matrix.mul_assoc, hfix, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hfix]
  have hens := satCells_of_forgetRest Lc _ hLlt (fun w hw ↦ by have := hBall w hw; omega) hLdis
    ρf hpsd (by rw [hfam]; exact hsat)
  -- the outcome
  have hev := FormalRV.Audit.ReadBaseEvent.eventProb_eq_band F c (v "dim") (v "readBase") (v "nA")
    (v "ehM") (v "ehL") (v "ehD") (v "ehA") (v "ehR0") (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
    (hv _) (by rw [hrec]; omega) ρf
  rw [hnA] at hev
  have hbound : 1 - ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") - 1 / 2 ^ v "ehB" ≤
      (eventProb jcDefs (F + 6) c (v "dim") ρf FormalRV.Audit.ReadBaseEvent.eventRec).re := by
    rw [jacinto_resource_definitions, hev]
    simp only [Complex.re_sum, apply_ite, Complex.zero_re]
    rw [hrec]
    exact hbound0
  -- the packaged row
  refine ⟨_, hlow, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_⟩
  intro ρ hρ
  have hρ0 := FormalRV.Audit.GidneyEkera2021.HoareInitialState.parsed_assumes_eq_zero jcDefs
    (F + 6) c (v "dim") (hv "dim") ρ hρ.1 hρ.2
  subst hρ0
  rw [FormalRV.Audit.SharedGadgets.FullState.zeroKet_word, ← hρf]
  refine ⟨⟨hpsd, htrace⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (jc_ensures_iff_cells F c v hv (by omega) _).mpr (by rw [← hLc]; exact hens)
  · rw [jcTop_ensures]
    simp only [cregHolds, List.not_mem_nil, false_implies, implies_true]
  · unfold specOutcomes
    rw [source_outcomes]
    change (SExpr.evalF jcDefs (F + 6) c
      FormalRV.Audit.SharedGadgets.HoareReadoutEvent.recBound).re ≤ _
    rw [jacinto_resource_definitions,
      FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.recBound_value (F + 5) c (v "ehM")
        (v "ehL") (v "ehA") (v "ehR0") (v "ehB") (by have := R.nA5; omega) (hv _) (hv _) (hv _)
        (hv _) (hv _)]
    exact hbound

end Row

/-- the coset initialisers' contracts and the discharged multiplication's make the named
contracts, at fuel `f0 + 184` -/
theorem jc_contracts_of_cosets {aenv : ArrEnv} {v : String → Nat} {T : Nat → Nat} {f0 : Nat}
    (R : JcReq v T) (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (hc : JcCosetContracts (v "dim") aenv v f0) : JcContracts (v "dim") aenv v T (f0 + 184) where
  cosetA f env venv e := by
    have h := hc.cosetA (f + 184) env venv e
    rwa [show f + 184 + f0 = f + (f0 + 184) by ring] at h
  cosetB f env venv e := by
    have h := hc.cosetB (f + 184) env venv e
    rwa [show f + 184 + f0 = f + (f0 + 184) by ring] at h
  mult f env venv e k hk := by
    have h := jc_mult_contract R aenv hTT (f + f0) env venv e k hk
    rwa [show f + f0 + 184 = f + (f0 + 184) by ring] at h

/-- **`jacinto2026`, from the coset initialiser's contract alone**: the windowed
multiplication's contract is discharged (`MulContract.jc_mult_contract`); for every context
meeting the top `requires` whose table array is `T`, if the coset initialisers meet their
contract, the parsed program lowers to a command that meets the parsed `assumes`/`ensures`/
`outcomes`: the readout reads an outcome recoverable by Ekerå's lattice step with probability at
least `1 − ehTail − 2^{−ehB}`. -/
theorem jc_top_semantic_of_cosets (F fuel f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (hc : JcCosetContracts (v "dim") aenv v f0) :
    ∃ B : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt jcGadgets aenv (fuel + (f0 + 184) + 13) env jcProgram).toBaseCom aenv
        (v "dim") venv 0 =
        some B ∧
      SemanticAt jcTop jcDefs (F + 6) c (v "dim") B :=
  jc_top_semantic F fuel (f0 + 184) env venv aenv c v T hv hargs hrecord hT hreq
    (jc_contracts_of_cosets (jc_req_of_requires F c v T hv hT hreq) hTT hc)

/-- **`jacinto2026`, the source row**: both new gadgets' contracts are discharged
(`MulContract.jc_mult_contract`, `CosetContract.jc_coset_contracts`, the coset tables read from the
`requires` by `jc_tables_of_requires`).  For every context meeting the top `requires` whose arrays
`T`, `KC`, `KCbar` are the program's, the parsed program lowers to a command that meets the parsed
`assumes`/`ensures`/`outcomes`: the readout reads an outcome recoverable by Ekerå's lattice step
with probability at least `1 − ehTail − 2^{−ehB}`. -/
theorem jc_top_semantic_full (F fuel : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Core.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) :
    ∃ B : BaseCom (v "dim"),
      (FormalRV.QParam.elabAt jcGadgets aenv (fuel + (40 + 184) + 13) env jcProgram).toBaseCom aenv
        (v "dim") venv 0 =
        some B ∧
      SemanticAt jcTop jcDefs (F + 6) c (v "dim") B := by
  obtain ⟨k1, k2⟩ := jc_tables_of_requires F c v KC KCbar hv hKC hKCb hreq
  exact jc_top_semantic_of_cosets F fuel 40 env venv aenv c v T hv hargs hrecord hT hTT hreq
    (jc_coset_contracts (jc_req_of_requires F c v T hv hT hreq) aenv
      (fun r hr ↦ by rw [kcT, hKCT]; exact k1 r hr)
      (fun r hr ↦ by rw [kcbT, kcT, hKCbT, hKCT]; exact k2 r hr))

#verify_clean jc_top_semantic_full
#verify_clean jc_contracts_of_cosets
#verify_clean jc_top_semantic_of_cosets
#verify_clean jcTop_ensures
#verify_clean jc_ensures_iff_cells
#verify_clean source_outcomes
#verify_clean jc_top_semantic

end FormalRV.Audit.Jacinto2026.Driver
