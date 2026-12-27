import FormalRV.Audit.Zhou2025.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.Zhou2025.Semantic.Compilation.Requires
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Top
import FormalRV.Descent.Passes.Admit.AdmitContractTransfer
import FormalRV.Audit.SharedGadgets.Semantic.Compilation.Admission.Contracts

/-!
# Zhou2025 admission: the contracts, the library and the program

The 40 GE2021 members keep GE2021's contracts (`Admission.K`) and their proofs
(`Admission.libK`), carried to Zhou's library by `libKP_transfer`: the members agree with GE2021's
on a set closed under calls (`zhou_arithmetic_environment`).  The driver `zhRecycled` gets its own
contract (`ZK`, `preDriver`): GE2021's multiplication layout at window `0` of the exponent wires,
both runway preparations, then the windows' records and the readout's records above its record base
`cb`.  `ok_driver` admits its body against the callees' contracts; `main_admitted` admits the
program body at every parameter point meeting the row's `requires` (`ZhReq`), with the quantum
width `ctrl + 1` and a data width covering the record register.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.GidneyEkera2021.Compilation.Admission (K val Disj span Geo preMulFromLow
  preInsert pieces regW zone Runway preAdder preMult)

variable (Q D : Nat)

/-- The driver's layout: GE2021's multiplication layout with the exponent window at `eb` (window
`0`), the two runway preparations into `pB` and `wB`, and `nM` windows of `wr` records followed by
the `nE` readout records, from the record base `cb` up. -/
def preDriver (wExp wMul W bits cm gSep pieceLen pB wB ob ab zn eb ctrl nM nE wr rb cb : Nat) :
    Prop :=
  Geo Q wExp wMul W bits gSep pieceLen pB wB ob zn eb 0 ctrl ∧
    preMulFromLow Q (bits + cm) cm pB ob ab ∧ preInsert Q bits cm gSep pB ab ∧
    preMulFromLow Q (bits + cm) cm wB ob ab ∧ preInsert Q bits cm gSep wB ab ∧
    Q ≤ cb ∧ rb = nM * wr ∧ cb + rb + nE ≤ D

/-- **The Zhou2025 contracts**: the driver's, and GE2021's for every other name. -/
def ZK (g : String) : Contract :=
  if g = "zhRecycled" then
    ⟨fun e o ↦ o = 0 ∧ preDriver Q D (val e "wExp") (val e "wMul") (val e "W") (val e "bits")
      (val e "cm") (val e "gSep") (val e "pieceLen") (val e "pBase") (val e "wBase")
      (val e "outBase") (val e "addBase") (val e "addrZone") (val e "expWire") (val e "ctrl")
      (val e "numMults") (val e "nA" + val e "ehL") (val e "windowRecords") (val e "readBase")
      (val e "cb") ∧
      val e "windowRecords" = 2 * (val e "numWinMul" * span (val e "wExp" + val e "wMul") (val e "W")),
      fun e ↦ val e "wExp" + val e "wMul" + 8⟩
  else FormalRV.Audit.GidneyEkera2021.Compilation.Admission.K Q D g

variable (ae : ArrEnv)

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
local macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

set_option hygiene false in
/-- A call site of the driver, by the callee's contract. -/
local macro "zcall" : tactic => `(tactic| (
  refine callKP_id (K := ZK Q D) _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_ <;>
    simp only [ZK, K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preMult, Geo,
      Runway, preMulFromLow, preInsert, preAdder, Disj, pieces, regW, zone] <;>
    simp))

/-- **The driver meets its contract**: both runway preparations, the multiplications and the
`hadamards` by their contracts; the readout's rotations as synthesized runs, its measurements and
branches on records below `D`. -/
theorem ok_driver : GadgetKP zhSourceGadgets (SynthOK D ae) D ae (ZK Q D) "zhRecycled" := by
  intro d hd R hR env off hpre
  simp only [zhSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [ZK, ite_true, val, FormalRV.Symbolic.ScalarEnv.get_varEnv] at hpre ⊢
  obtain ⟨rfl, ⟨⟨⟨hg, hgL, hb, hW⟩, hw, hpw, hwo, hoz, hzn, heb, hcQ⟩, hm1, hi1, hm2, hi2,
    hQcb, hrb, hD⟩, hwr⟩ := hpre
  simp only [preMulFromLow, preInsert, preAdder, Disj, pieces, regW, zone] at *
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine ⟨?_, ?_, Or.inl ⟨by omega, by decide⟩, fun k hk ↦ ⟨?_, ?_, fun i hi ↦ ?_⟩⟩
  · zcall
    all_goals omega
  · zcall
    all_goals omega
  · zcall
    all_goals (split_ifs <;> omega)
  · have h3 := mul_step (2 * (lk "numWinMul" * span (lk "wExp" + lk "wMul") (lk "W"))) hk
    rw [hwr] at hrb
    zcall
    all_goals (try rw [hwr])
    all_goals omega
  · have hlt : k * lk "wExp" + i < lk "nA" + lk "ehL" ∧ i < lk "wExp" := by
      split_ifs at hi <;> omega
    refine ⟨fun d hd ↦ ⟨by omega, ?_⟩, Or.inl ⟨by omega, by decide⟩, ⟨by omega, by omega, by omega⟩,
      by omega, Or.inl ⟨by omega, by decide⟩⟩
    refine Or.inr (synthOK_of_b ?_)
    simp only [synthOKB, Bool.and_eq_true]
    refine ⟨?_, by decide⟩
    simp [check, nexpr_eval]
    omega

/-- The source gadgets are the bindings' parse. -/
theorem gadgets_are_the_rows : FormalRV.Audit.Zhou2025.Semantic.zhGadgets = zhSourceGadgets := rfl

theorem program_is_the_row : FormalRV.Audit.Zhou2025.Semantic.zhProgram = zhSourceProgram := rfl

/-- Every source gadget is an imported GE2021 member or the driver. -/
theorem source_names : (zhSourceGadgets.map (·.name)).all
    (fun n ↦ FormalRV.Audit.Zhou2025.Semantic.importedArithmeticNames.contains n ||
      n == "zhRecycled") = true := by
  decide +kernel

/-- **The Zhou library meets its admission contracts**: the 40 GE2021 members by GE2021's
proofs (`libKP_transfer`), the driver by `ok_driver`. -/
theorem libKP (hQD : Q ≤ D) : LibKP zhSourceGadgets (SynthOK D ae) D ae (ZK Q D) := by
  refine libKP_transfer
    (FormalRV.Audit.GidneyEkera2021.Compilation.Admission.libK Q D ae hQD)
    FormalRV.Audit.Zhou2025.Semantic.zhou_arithmetic_environment (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · have hne : g ≠ "zhRecycled" := by
      rintro rfl
      exact absurd hg (by decide)
    simp only [ZK, ite_eq_right hne]
  · by_cases h : g = "zhRecycled"
    · subst h
      exact ok_driver Q D ae
    · intro d hd
      exfalso
      have hmem : d ∈ zhSourceGadgets := List.mem_of_find?_eq_some hd
      have hname : d.name = g := by simpa using! List.find?_some hd
      have hall := List.all_eq_true.mp source_names d.name (List.mem_map_of_mem hmem)
      rw [hname] at hall
      simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at hall
      rcases hall with hall | hall
      · exact hg hall
      · exact h hall

/-- **The program body is admitted against the contracts**, at every parameter point meeting
the row's layout, with the quantum width `ctrl + 1` and a data width covering the records. -/
theorem main_admitted (v : String → Nat) (env : VarEnv)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env ae = v name)
    (Rq : ZhReq v) (hQ : Q = v "ctrl" + 1) (hD : v "ctrl" + 1 + v "recSlots" ≤ D) :
    ∀ R, dict zhSourceProgram = some R →
      AdmitL (CallKP zhSourceGadgets ae (ZK Q D) (v "wExp" + v "wMul" + 9)) (SynthOK D ae) D ae
        env 0 R := by
  intro R hR
  simp only [zhSourceProgram] at hR
  simp [dict] at hR
  subst hR
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using! hargs s hs
  simp [AdmitL, AdmitI]
  refine callKP_id (K := ZK Q D) _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_
  · have pw := Rq.pw
    have wo := Rq.wo
    have oz := Rq.oz
    have zx := Rq.zx
    have xc := Rq.xc
    have oa := Rq.oa
    have ac := Rq.ac
    have rb := Rq.rb
    have wr := Rq.wr
    have recS := Rq.recS
    simp only [zhP, Rq.piece, Rq.W, Rq.bits, Rq.gSep, Rq.cm, Rq.wExp, Rq.wMul,
      FormalRV.Audit.GidneyEkera2021.ResourceProof.measLookupAddN,
      FormalRV.Audit.GidneyEkera2021.ResourceProof.measUnlookN] at pw wo oz zx xc oa ac wr
    norm_num at pw wo oz zx xc oa ac wr
    simp (disch := decide) only [ZK, ite_true, val, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      nexpr_eval, List.map, List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simp [preDriver, Geo, Runway, preMulFromLow, preInsert, preAdder, Disj, pieces, regW, zone,
      span, e "gSep" (by decide), e "pieceLen" (by decide), e "bits" (by decide), e "W" (by decide), e "wExp" (by decide), e "wMul" (by decide), e "pBase" (by decide), e "wBase" (by decide), e "outBase" (by decide), e "addrZone" (by decide), e "expWire" (by decide), e "ctrl" (by decide), e "cm" (by decide), e "addBase" (by decide), e "numMults" (by decide), e "nA" (by decide), e "ehL" (by decide), e "windowRecords" (by decide), e "readBase" (by decide), e "numWinMul" (by decide)]
    simp only [Rq.piece, Rq.W, Rq.bits, Rq.gSep, Rq.cm, Rq.wExp, Rq.wMul, hQ]
    norm_num
    omega
  · simp (disch := decide) only [ZK, ite_true, val, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      nexpr_eval, List.map, List.zip, List.zipWith, List.cons_append, List.nil_append, List.find?]
    simp [e "wExp" (by decide), e "wMul" (by decide)]

#verify_clean ok_driver
#verify_clean libKP
#verify_clean main_admitted

end FormalRV.Audit.Zhou2025.Compilation.Admission
