import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Top
import FormalRV.Descent.Passes.Admit.ControlContract

/-!
# IonQ control reading: the contracts

For one wire `q` below the quantum width `Q`, a control contract a gadget of the inlined source:
under it the gadget's body meets the control judgment of `Descent/Passes/Ground/GroundControl`
and is even on `q`.  Every gadget but the point addition never targets `q` at all (`FrzL`).

A control contract is built from admission contracts (`Admission/Contracts.K`), and the admission
of a body already states its callees' admission preconditions at every call site
(`ControlContract.gadgetKC_of_admit`).  The admission contracts state a gadget's wires relative
to the quantum width they are given, and its records above that width.  So:

* for every gadget but five, the control contract is the admission contract twice (`KC`): at the
  width `q`, which puts all the gadget's wires below `q`, and at the width `Q`, which puts its
  records above `q`.  A call site then has nothing to prove: the two admissions of the caller's
  body state both preconditions of the callee;
* the two lookups, the two steps of the phase lookup and the point addition touch the wires
  around `q`: their control contract is the admission contract at `Q` with a clause `X`.  A
  lookup: `q` is off its ancillas and its outputs (it may be an address wire, which the lookup
  reads as a control).  The point addition: `q` is one of the exponent window wires.

The tactics mirror the admission's: `ctl_start` reads a gadget's body and its precondition
(the wires' clauses at `q`, and the record base above `Q`), `upg` discharges a call site,
`frz_all` closes the obligations.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Control

open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission
open FormalRV.QParamSpecPPM
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission

variable (q Q D : Nat)

/-- **What the control contract of a lookup, of a step of the phase lookup or of the point
addition adds** to its admission contract at the quantum width. -/
def X (g : String) (e : VarEnv) : Prop :=
  if g = "iqQrom2" then
    Off q (val e "ancB") (val e "d") ∧ Off q (val e "o1") (val e "n") ∧
      Off q (val e "o2") (val e "n")
  else if g = "iqQrom1" then Off q (val e "ancB") (val e "d") ∧ Off q (val e "o1") (val e "n")
  else if g = "iqAffineAdd" then
    3 * val e "nb" + 9 + 2 * val e "gM" ≤ q ∧ q < 3 * val e "nb" + 9 + 2 * val e "gM" + val e "w0"
  else Off q (val e "ancB") (val e "L")

/-- **The control contract of a gadget for the wire `q`.** -/
def KC (g : String) : Contract :=
  if g = "iqQrom2" ∨ g = "iqQrom1" ∨ g = "iqPfStep" ∨ g = "iqPfFinish" ∨ g = "iqAffineAdd" then
    ⟨fun e o ↦ (K Q D g).pre e o ∧ X q g e, (K Q D g).rank⟩
  else ⟨fun e o ↦ (K q D g).pre e o ∧ (K Q D g).pre e o, (K Q D g).rank⟩

/-- The rank of an admission contract does not depend on the widths. -/
theorem K_rank (Q D Q' D' : Nat) (g : String) (e : VarEnv) :
    (K Q D g).rank e = (K Q' D' g).rank e := by
  unfold K
  split <;> rfl

/-- The rank of a control contract is the admission contract's. -/
theorem KC_rank (Q' D' : Nat) (g : String) (e : VarEnv) :
    (KC q Q D g).rank e = (K Q' D' g).rank e := by
  unfold KC
  split <;> exact K_rank _ _ _ _ _ _

variable (ae : ArrEnv)

/-- **A gadget never targets `q`** under its control contract, each call site giving its
callee's control precondition from the admission preconditions at the widths `Q1` and `Q`. -/
abbrev GadgetFrz (Q1 : Nat) (g : String) : Prop :=
  ∀ d, GadgetEnv.find iqInlinedLit g = some d → ∀ R, dict d.body = some R → ∀ env off,
    (KC q Q D g).pre env off →
      FrzL (UpgC iqInlinedLit ae (K Q1 D) (K Q D) (KC q Q D)) q ae env off R

set_option hygiene false in
/-- Unfold a gadget of the inlined source that is not one of the five: find it, compute its IR,
read its control precondition as the admission precondition at `q` (`hpre`) and at `Q`
(`hrec`). -/
scoped macro "ctl_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [iqInlinedLit, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [KC, String.reduceEq, or_self, or_false, false_or, ↓reduceIte] at hpre
  obtain ⟨hpre, hrec⟩ := hpre))

set_option hygiene false in
/-- `ctl_intro`, then the environment's values read through one function `u` (`hu`); of the
precondition at `Q` only the record base is kept (`hcb : Q ≤ u "cb"`, for a gadget with records);
the precondition at `q` is split into its clauses, the layout clause named `hL`. -/
scoped macro "ctl_start" : tactic => `(tactic| (
  ctl_intro
  obtain ⟨u, hu⟩ : ∃ u : String → Nat, ∀ s,
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [K, val, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, preXor, preCx, preCswap, preTape,
    preClear, preTopEq, preLadder, preQrom, prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd,
    preModAdd, preModCompl, preRelLadder, preModNeg, SqChain, preSqStep, preSquare, preLocalAdd,
    preComplC, preLocalSub, preWrapSub, preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs,
    preGDigit, preG, preAddCMinus, preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord,
    preHalve, preZeroP, preGcdDivAdd, preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow,
    lenSqHigh, lenSqCross, lenAffine] at hrec
  simp only [hu] at hrec
  first
    | (have hcb : Q ≤ u "cb" := by
        obtain ⟨-, hrec⟩ := hrec
        try (casesm* _ ∧ _)
        assumption)
    | skip
  clear hrec
  simp only [K, val, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, preXor, preCx, preCswap, preTape,
    preClear, preTopEq, preLadder, preQrom, prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd,
    preModAdd, preModCompl, preRelLadder, preModNeg, SqChain, preSqStep, preSquare, preLocalAdd,
    preComplC, preLocalSub, preWrapSub, preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs,
    preGDigit, preG, preAddCMinus, preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord,
    preHalve, preZeroP, preGcdDivAdd, preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow,
    lenSqHigh, lenSqCross, lenAffine] at hpre
  simp only [hu] at hpre
  obtain ⟨rfl, hpre⟩ := hpre
  try (casesm* _ ∧ _)
  first | (have hL := Lay.out (by assumption)) | skip))

set_option hygiene false in
/-- A call site whose callee is not one of the five: its control precondition is its two
admission preconditions, which the caller's two admissions state. -/
scoped macro "upg" : tactic => `(tactic| (
  refine upgC_id _ (params_of_find rfl) rfl ?_
  simp only [KC, String.reduceEq, or_self, or_false, false_or, ↓reduceIte]
  exact fun h1 h2 ↦ ⟨h1, h2⟩))

set_option hygiene false in
/-- Close a gadget's obligations: split them, discharge each call site by `upg`, and the
arithmetic by `omega` after splitting the selectors. -/
scoped macro "frz_all" : tactic => `(tactic| (
  try simp only [hu]
  repeat' (first | apply And.intro | intro)
  all_goals (first
    | upg
    | omega
    | (split_ifs at * <;> omega))))

set_option hygiene false in
/-- Unfold one of the five: find it, compute its IR, read its control precondition (the admission
precondition at `Q` and the clause `X`), the environment's values through `u` (`hu`). -/
scoped macro "ctl_special" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [iqInlinedLit, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [KC, X, String.reduceEq, or_self, or_false, false_or, or_true, true_or, ↓reduceIte, K,
    val, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv,
    preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom, prePhase, Disj,
    Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder, preModNeg, SqChain,
    preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub, preAddBDigit, preAddB,
    preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus, preFam, preGcdStep, GcdChain,
    preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd, preGcdRStep, preGcdReplay,
    preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine] at hpre
  obtain ⟨u, hu⟩ : ∃ u : String → Nat, ∀ s,
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env)).getD 0 = u s :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hu] at hpre
  obtain ⟨⟨rfl, hpre⟩, hX⟩ := hpre))

set_option hygiene false in
/-- A call site whose callee is one of the five: its admission precondition at `Q`, which the
caller's admission states, and the callee's clause `X`, left open. -/
scoped macro "upgX" : tactic => `(tactic| (
  refine upgC_id _ (params_of_find rfl) rfl ?_
  simp only [KC, X, String.reduceEq, or_self, or_false, false_or, or_true, true_or, ↓reduceIte]
  refine fun h1 _ ↦ ⟨h1, ?_⟩
  clear h1
  simp only [val, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
    List.cons_append, List.nil_append, List.find?, nexpr_eval, Off]
  try simp
  try simp only [hu]))

end FormalRV.Audit.IonQ.Compilation.Control
