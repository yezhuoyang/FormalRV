import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Inlined
import FormalRV.Descent.Passes.Admit.AdmitContractIntro

/-!
# Jacinto2026 admission: the contracts

One `Contract` per gadget of the inlined source (`jcInlinedLit`): a precondition on its formals
and on the program's parameters, and a rank bounding its call depth.  `Q` is the quantum width
(every gate and measured qubit lies below it) and `D` the data width (every record lies in
`[Q, D)`).  Every call of the inlined source is identity-placed, so every precondition fixes the
placement offset to `0`.  The measured adder's members are inlined into `jcAdder` and called by no
one: their contracts are `False`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.Jacinto2026.Compilation

/-- The value a name has in an environment. -/
abbrev val (env : VarEnv) (x : String) : Nat := FormalRV.Symbolic.ScalarEnv.get env x

/-- Two wire intervals `[a, a + n)` and `[b, b + m)` are disjoint. -/
def Disj (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

variable (Q D : Nat)

/-! ## Preconditions -/

/-- ★ **The program's register layout**, read through an environment: the exponent wires below the
two multiplicand registers `aBase`, `bBase` of `jL` wires, then the carries from `cBase`, whose
last wire is the target's first (`tBase + 1 = cBase + jL`), and the target's `bits` wires up to the
quantum width `Q`; room in the carries for the unary encoding of an exponent window and its
ladder; `numWinMul = numFullMul + 1` multiplicand windows of `wMul` wires covering `jL`; the record
stride `stepRec` of one lookup-add. -/
def Lay (e : VarEnv) : Prop :=
  val e "expWire" + val e "wExp" ≤ val e "aBase" ∧ val e "aBase" + val e "jL" ≤ val e "bBase" ∧
    val e "bBase" + val e "jL" ≤ val e "cBase" ∧ val e "tBase" + 1 = val e "cBase" + val e "jL" ∧
    val e "tBase" + val e "bits" = Q ∧ 2 ^ val e "wExp" + val e "wMul" ≤ val e "jL" ∧
    2 ≤ val e "bits" ∧ val e "bits" < val e "jL" ∧ 1 ≤ val e "wExp" ∧ 1 ≤ val e "wMul" ∧
    val e "numWinMul" = val e "numFullMul" + 1 ∧
    val e "numFullMul" * val e "wMul" < val e "jL" ∧
    val e "jL" ≤ val e "numFullMul" * val e "wMul" + val e "wMul" ∧
    val e "stepRec" = (2 ^ (val e "wExp" + val e "wMul") - 2) + (val e "jL" - 1) + val e "bits" +
      (2 ^ val e "wExp" - 1) + (2 ^ val e "wMul" - 2)

/-- The measurement of a register in the `X` basis, its records from `cb`. -/
def preMeasX (W tB cb : Nat) : Prop := tB + W ≤ Q ∧ Q ≤ cb ∧ cb + W ≤ D

/-- The unary encoding of `lowBits` address bits into `2^lowBits` wires. -/
def preUnary (lowBits aB uB : Nat) : Prop :=
  aB + lowBits ≤ Q ∧ uB + 2 ^ lowBits ≤ Q ∧ Disj aB lowBits uB (2 ^ lowBits)

/-- Its measured release, its records from `cb`. -/
def preUnaryDeinit (lowBits aB uB cb : Nat) : Prop :=
  preUnary Q lowBits aB uB ∧ Q ≤ cb ∧ cb + 2 ^ lowBits - 1 ≤ D

/-- The unary unlookup of a window of `hq` multiplicand wires from `sB`, its records from `cb`. -/
def preUnlookup (e : VarEnv) (hq sB cb : Nat) : Prop :=
  Lay Q e ∧ 1 ≤ hq ∧ hq ≤ val e "wMul" ∧ val e "expWire" + val e "wExp" ≤ sB ∧
    sB + hq ≤ val e "cBase" ∧ Q ≤ cb ∧
    cb + val e "bits" + (2 ^ hq - 2) + (2 ^ val e "wExp" - 1) ≤ D

/-- The recursive lookup at depth `d`: the exponent address wires `[eB, eB + we)`, the window's
`[sB, sB + (d − we))`, the ancillas `[ancB, ancB + d)`, the target `[tB, tB + W)` and the control
`ctl`, pairwise apart; its `2^d − 1` records from `cb`. -/
def preQROM (d W eB we sB ancB tB ctl cb : Nat) : Prop :=
  tB + W ≤ Q ∧ ancB + d ≤ Q ∧ ctl < Q ∧ eB + we ≤ Q ∧ sB + (d - we) ≤ Q ∧
    Disj eB we ancB d ∧ Disj eB we tB W ∧ Disj sB (d - we) ancB d ∧ Disj sB (d - we) tB W ∧
    Disj ancB d tB W ∧ Disj ctl 1 eB we ∧ Disj ctl 1 sB (d - we) ∧ Disj ctl 1 ancB d ∧
    Disj ctl 1 tB W ∧ Q ≤ cb ∧ cb + 2 ^ d - 1 ≤ D

/-- The two-sided lookup of a `wq = we + hq`-bit address, the window's top wire its control. -/
def preLookup (wq hq W eB we sB ancB tB cb : Nat) : Prop :=
  wq = we + hq ∧ 1 ≤ hq ∧ tB + W ≤ Q ∧ ancB + (wq - 1) ≤ Q ∧ eB + we ≤ Q ∧ sB + hq ≤ Q ∧
    Disj eB we ancB (wq - 1) ∧ Disj eB we tB W ∧ Disj sB hq ancB (wq - 1) ∧ Disj sB hq tB W ∧
    Disj ancB (wq - 1) tB W ∧ Disj eB we sB hq ∧ Q ≤ cb ∧ cb + 2 ^ wq - 2 ≤ D

/-- The carry tail of the measured adder: target `[yB, yB + nL)`, carries `[cB, cB + nL − 1)`. -/
def preTail (nn nL yB cB cb : Nat) : Prop :=
  1 ≤ nn ∧ nn < nL ∧ yB + nL ≤ Q ∧ cB + (nL - 1) ≤ Q ∧ Disj yB nL cB (nL - 1) ∧ Q ≤ cb ∧
    cb + (nL - 1 - nn) ≤ D

/-- The measured adder of the `nn`-wire addend `[tB, tB + nn)` into the target, its records
from `cb`. -/
def preAdd (nn nL tB yB cB cb : Nat) : Prop :=
  2 ≤ nn ∧ nn < nL ∧ tB + nn ≤ Q ∧ yB + nL ≤ Q ∧ cB + (nL - 1) ≤ Q ∧ Disj tB nn yB nL ∧
    Disj tB nn cB (nL - 1) ∧ Disj yB nL cB (nL - 1) ∧ Q ≤ cb ∧ cb + (nL - 1) ≤ D

/-- One lookup-add of a `wq = wExp + hq`-bit window, the multiplicand window from `sB`, into the
target register from `yB`; its records from `cb`. -/
def preLookupAdd (e : VarEnv) (wq hq sB yB cb : Nat) : Prop :=
  Lay Q e ∧ wq = val e "wExp" + hq ∧ 1 ≤ hq ∧ hq ≤ val e "wMul" ∧
    val e "expWire" + val e "wExp" ≤ sB ∧ sB + hq ≤ val e "cBase" ∧
    val e "expWire" + val e "wExp" ≤ yB ∧ yB + val e "jL" ≤ val e "cBase" ∧
    Disj sB hq yB (val e "jL") ∧ Q ≤ cb ∧
    cb + (2 ^ wq - 2) + (val e "jL" - 1) + val e "bits" + (2 ^ hq - 2) + (2 ^ val e "wExp" - 1) ≤ D

/-- The multiplication's passes: the layout, `n` lookup-add strides of records from `cb`. -/
def preStrides (e : VarEnv) (n cb : Nat) : Prop :=
  Lay Q e ∧ Q ≤ cb ∧ cb + n * val e "stepRec" ≤ D

/-- The coset preparation's controlled constant adder: control `ctl`, register `[zB, zB + nL)`,
carries `[cB, cB + nL − 1)`; its records from `cb`, `nL − 1 − u` of them. -/
def preScAdd (u nL ctl zB cB cb : Nat) : Prop :=
  2 ≤ nL ∧ ctl < Q ∧ zB + nL ≤ Q ∧ cB + (nL - 1) ≤ Q ∧ Disj ctl 1 zB nL ∧
    Disj ctl 1 cB (nL - 1) ∧ Disj zB nL cB (nL - 1) ∧ Q ≤ cb ∧ cb + (nL - 1 - u) ≤ D

/-- The comparator's phase: register `[xB, xB + nL)`, carries `[cB, cB + nL)`. -/
def preCmp (nL xB cB cb : Nat) : Prop :=
  1 ≤ nL ∧ xB + nL ≤ Q ∧ cB + nL ≤ Q ∧ Disj xB nL cB nL ∧ Q ≤ cb ∧ cb + (nL - 1) ≤ D

/-- The coset preparation of `nc` steps, its control `ctl` apart from the register and from
the carries below the last (the comparator's top carry may be `ctl`). -/
def preCoset (nL nc zB ctl cB cb : Nat) : Prop :=
  2 ≤ nL ∧ ctl < Q ∧ zB + nL ≤ Q ∧ cB + nL ≤ Q ∧ Disj ctl 1 zB nL ∧ Disj ctl 1 cB (nL - 1) ∧
    Disj zB nL cB nL ∧ Q ≤ cb ∧ cb + nc * (2 * nL) ≤ D

/-- The recycled-window driver: the layout, both coset preparations, then the windows' records
and the readout's above the record base `cb`. -/
def preDriver (e : VarEnv) (cb : Nat) : Prop :=
  Lay Q e ∧ val e "jL" = val e "bits" + val e "cm" ∧
    val e "initRec" = val e "cm" * (2 * val e "jL") ∧
    val e "windowRecords" = 2 * (val e "numWinMul" * val e "stepRec") ∧
    val e "readBase" = 2 * val e "initRec" + (val e "numFullExp" + 1) * val e "windowRecords" ∧
    val e "numFullExp" * val e "wExp" < val e "nA" + val e "ehL" ∧
    val e "nA" + val e "ehL" ≤ val e "numFullExp" * val e "wExp" + val e "wExp" ∧
    Q ≤ cb ∧ cb + val e "readBase" + (val e "nA" + val e "ehL") ≤ D

/-- The rank above every lookup-add's. -/
abbrev rk (e : VarEnv) (k : Nat) : Nat := val e "wExp" + val e "wMul" + k

/-! ## The contract table -/

/-- ★ **The Jacinto2026 contracts.**  Every call is identity-placed (offset `0`); the measured
adder's members are inlined into `jcAdder` and get `False`. -/
def K : String → Contract
  | "hadamards" => ⟨fun e o ↦ o = 0 ∧ val e "base" + val e "n" ≤ Q, fun _ ↦ 0⟩
  | "jcMeasureX" =>
      ⟨fun e o ↦ o = 0 ∧ preMeasX Q D (val e "W") (val e "tB") (val e "cb"), fun _ ↦ 0⟩
  | "jcUnaryInit" =>
      ⟨fun e o ↦ o = 0 ∧ preUnary Q (val e "lowBits") (val e "aB") (val e "uB"), fun _ ↦ 0⟩
  | "jcUnaryDeinit" =>
      ⟨fun e o ↦ o = 0 ∧ preUnaryDeinit Q D (val e "lowBits") (val e "aB") (val e "uB")
        (val e "cb"), fun _ ↦ 0⟩
  | "jcUnlookup" =>
      ⟨fun e o ↦ o = 0 ∧ preUnlookup Q D e (val e "hq") (val e "sB") (val e "cb"), fun _ ↦ 1⟩
  | "jcQROM" =>
      ⟨fun e o ↦ o = 0 ∧ preQROM Q D (val e "d") (val e "W") (val e "eB") (val e "we")
        (val e "sB") (val e "ancB") (val e "tB") (val e "ctl") (val e "cb"), fun e ↦ val e "d"⟩
  | "jcLookup" =>
      ⟨fun e o ↦ o = 0 ∧ preLookup Q D (val e "wq") (val e "hq") (val e "W") (val e "eB")
        (val e "we") (val e "sB") (val e "ancB") (val e "tB") (val e "cb"), fun e ↦ val e "wq"⟩
  | "jcCarryTail" =>
      ⟨fun e o ↦ o = 0 ∧ preTail Q D (val e "nn") (val e "nL") (val e "yB") (val e "cB")
        (val e "cb"), fun _ ↦ 0⟩
  | "jcAdder" =>
      ⟨fun e o ↦ o = 0 ∧ preAdd Q D (val e "nn") (val e "nL") (val e "tB") (val e "yB")
        (val e "cB") (val e "cb"), fun _ ↦ 1⟩
  | "jcLookupAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preLookupAdd Q D e (val e "wq") (val e "hq") (val e "sB") (val e "yB")
        (val e "cb"), fun e ↦ rk e 1⟩
  | "jcMultiplyAddFull" =>
      ⟨fun e o ↦ o = 0 ∧ preStrides Q D e (val e "numFullMul") (val e "cb"), fun e ↦ rk e 2⟩
  | "jcMultiplyAdd" =>
      ⟨fun e o ↦ o = 0 ∧ preStrides Q D e (val e "numWinMul") (val e "cb"), fun e ↦ rk e 3⟩
  | "jcMultiplication" =>
      ⟨fun e o ↦ o = 0 ∧ val e "cnt" ≤ val e "wExp" ∧
        preStrides Q D e (2 * val e "numWinMul") (val e "cb"), fun e ↦ rk e 4⟩
  | "jcScUncompute" =>
      ⟨fun e o ↦ o = 0 ∧ preScAdd Q D 1 (val e "nL") (val e "ctl") (val e "zB") (val e "cB")
        (val e "cb"), fun _ ↦ 0⟩
  | "jcScCtrlAddConst" =>
      ⟨fun e o ↦ o = 0 ∧ preScAdd Q D 0 (val e "nL") (val e "ctl") (val e "zB") (val e "cB")
        (val e "cb"), fun _ ↦ 1⟩
  | "jcScComparePhase" =>
      ⟨fun e o ↦ o = 0 ∧ preCmp Q D (val e "nL") (val e "xB") (val e "cB") (val e "cb"),
        fun _ ↦ 0⟩
  | "jcCosetInit" =>
      ⟨fun e o ↦ o = 0 ∧ preCoset Q D (val e "nL") (val e "nc") (val e "zB") (val e "ctl")
        (val e "cB") (val e "cb"), fun _ ↦ 2⟩
  | "jcRecycled" => ⟨fun e o ↦ o = 0 ∧ preDriver Q D e (val e "cb"), fun e ↦ rk e 5⟩
  | _ => ⟨fun _ _ ↦ False, fun _ ↦ 0⟩

variable (ae : ArrEnv)

/-- ★ **A gadget meets its contract** in the inlined source. -/
abbrev GadgetOK (g : String) : Prop :=
  GadgetKP jcInlinedLit (SynthOK D ae) D ae (K Q D) g

set_option hygiene false in
/-- Unfold a gadget of the inlined source: find it, compute its IR, read its precondition. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [jcInlinedLit, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [K, val, rk, FormalRV.Symbolic.ScalarEnv.get_varEnv, Lay, preMeasX, preUnary,
    preUnaryDeinit, preUnlookup, preQROM, preLookup, preTail, preAdd, preLookupAdd, preStrides,
    preScAdd, preCmp, preCoset, preDriver, Disj] at hpre ⊢))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

/-- Split the obligations: conjunctions, binders, leaf runs by the run and backend checks, and
arithmetic by `omega`.  Call sites are left open. -/
scoped macro "obl" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try omega)))

set_option hygiene false in
/-- An identity-placed call site by the callee's contract, the callee's formals computed by
evaluation, its precondition and rank unfolded. -/
scoped macro "callk" : tactic => `(tactic| (
  refine callKP_id (K := K Q D) _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_ <;>
    simp only [K, val, rk, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, Lay, preMeasX,
      preUnary, preUnaryDeinit, preUnlookup, preQROM, preLookup, preTail, preAdd, preLookupAdd,
      preStrides, preScAdd, preCmp, preCoset, preDriver, Disj] <;>
    simp))

/-! ## The leaves -/

theorem ok_hadamards (hQD : Q ≤ D) : GadgetOK Q D ae "hadamards" := by
  gadget_intro
  obtain ⟨rfl, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  exact Or.inl ⟨by omega, by decide⟩

theorem ok_measureX : GadgetOK Q D ae "jcMeasureX" := by
  gadget_intro
  obtain ⟨rfl, hW, hQ, hD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  refine ⟨Or.inl ⟨by omega, by decide⟩, ⟨by omega, by omega, by omega⟩, by omega,
    Or.inl ⟨by omega, by decide⟩⟩

theorem ok_unaryInit (hQD : Q ≤ D) : GadgetOK Q D ae "jcUnaryInit" := by
  gadget_intro
  obtain ⟨rfl, ha, hu, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  generalize lk "lowBits" = L at *
  generalize lk "aB" = aB at *
  generalize lk "uB" = uB at *
  have h0 := Nat.one_le_two_pow (n := L)
  refine ⟨Or.inl ⟨by omega, by decide⟩, fun k hk p hp ↦ ?_⟩
  have h1 : 2 ^ (k + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_succ] at h1
  obl

theorem ok_unaryDeinit (hQD : Q ≤ D) : GadgetOK Q D ae "jcUnaryDeinit" := by
  gadget_intro
  obtain ⟨rfl, ⟨ha, hu, hd⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  generalize lk "lowBits" = L at *
  generalize lk "aB" = aB at *
  generalize lk "uB" = uB at *
  generalize lk "cb" = cb at *
  have h0 := Nat.one_le_two_pow (n := L)
  refine ⟨fun k hk p hp ↦ ?_, Or.inl ⟨by omega, by decide⟩⟩
  have e1 : (2 ^ k - 1) * 2 ^ (L - k) = 2 ^ L - 2 ^ (L - k) := by
    have : 2 ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← pow_add]; congr 1; omega
    rw [this, Nat.sub_mul, one_mul]
  have e2 : 2 ^ (L - k) = 2 * 2 ^ (L - 1 - k) := by rw [← pow_succ']; congr 1; omega
  have e3 : 2 ^ (L - k) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e1]
  obl

end FormalRV.Audit.Jacinto2026.Compilation.Admission
