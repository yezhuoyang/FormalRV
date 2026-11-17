import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Contracts

/-!
# IonQ control reading: the point addition

The point addition `iqAffineAdd` reads an exponent window wire `q` as a control.

* Its arithmetic never targets `q`: at each call site the callee's admission precondition at the
  quantum width, which the point addition's admission states, holds at the width `q` too, the
  callee's registers lying below the window (`down_*`: an admission precondition at a smaller
  width, from the bounds of the wires it states against the width).
* Its lookups and the steps of its phase lookup take `q` among their address wires, off their
  ancillas and their outputs.
* Its own gates on the window are the phase fix's: `CZ` under parities of the lookups' cleared
  records, and two flips of the lowest window wire in each trip of the phase fix's loop.  The
  trip is even on that wire, so the body is (`ctl_affineAdd`: the judgment `CtlL`, parity even).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Control

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission

variable (q Q D : Nat) (hqQ : q ≤ Q)

/-! ## An admission precondition at a smaller width -/

include hqQ in
theorem down_addMask (e : VarEnv) (o : Nat) (h : (K Q D "iqAddMask").pre e o)
    (h1 : 3 * val e "nb" + 9 + 2 * val e "gM" ≤ q) :
    (K q D "iqAddMask").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_gcdDiv (e : VarEnv) (o : Nat) (h : (K Q D "iqGcdDiv").pre e o)
    (h1 : val e "aB" + val e "n" ≤ q) :
    (K q D "iqGcdDiv").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_gcdMul (e : VarEnv) (o : Nat) (h : (K Q D "iqGcdMul").pre e o)
    (h1 : val e "aB" + val e "n" ≤ q) :
    (K q D "iqGcdMul").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_gcdRecord (e : VarEnv) (o : Nat) (h : (K Q D "iqGcdRecord").pre e o)
    (h1 : val e "cB" + (val e "n" + 2) ≤ q) :
    (K q D "iqGcdRecord").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_gcdUnrecord (e : VarEnv) (o : Nat) (h : (K Q D "iqGcdUnrecord").pre e o)
    (h1 : val e "cB" + (val e "n" + 2) ≤ q) :
    (K q D "iqGcdUnrecord").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_modAddAt (e : VarEnv) (o : Nat) (h : (K Q D "iqModAddAt").pre e o)
    (h1 : val e "aB" + val e "n" ≤ q) (h2 : val e "bB" + val e "n" ≤ q)
    (h3 : val e "cB" + val e "n" ≤ q) :
    (K q D "iqModAddAt").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_modNegAt (e : VarEnv) (o : Nat) (h : (K Q D "iqModNegAt").pre e o)
    (h1 : val e "bB" + val e "n" ≤ q) (h2 : val e "cB" + val e "n" ≤ q) :
    (K q D "iqModNegAt").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_modSubAt (e : VarEnv) (o : Nat) (h : (K Q D "iqModSubAt").pre e o)
    (h1 : val e "aB" + val e "n" ≤ q) (h2 : val e "bB" + val e "n" ≤ q)
    (h3 : val e "cB" + val e "n" ≤ q) :
    (K q D "iqModSubAt").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_squareSub (e : VarEnv) (o : Nat) (h : (K Q D "iqSquareSub").pre e o)
    (h1 : val e "hB" + val e "hw" ≤ q) :
    (K q D "iqSquareSub").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

include hqQ in
theorem down_xClear (e : VarEnv) (o : Nat) (h : (K Q D "iqXClear").pre e o)
    (h1 : val e "base" + val e "n" ≤ q) :
    (K q D "iqXClear").pre e o := by
  simp only [K, preXor, preCx, preCswap, preTape, preClear, preTopEq, preLadder, preQrom,
    prePhase, Disj, Off, Rec, Add3, Add3C, preWrapAdd, preModAdd, preModCompl, preRelLadder,
    preModNeg, SqChain, preSqStep, preSquare, preLocalAdd, preComplC, preLocalSub, preWrapSub,
    preAddBDigit, preAddB, preAddCDigit, preHsDigit, preHs, preGDigit, preG, preAddCMinus,
    preFam, preGcdStep, GcdChain, preGcdGroup, preGcdRecord, preHalve, preZeroP, preGcdDivAdd,
    preGcdRStep, preGcdReplay, preAddMask, preAffine, lenSqLow, lenSqHigh, lenSqCross, lenAffine,
    lay_iff] at h ⊢
  casesm* _ ∧ _
  repeat' apply And.intro
  all_goals (first | assumption | omega)

/-! ## The point addition -/

set_option hygiene false in
/-- A call site of the point addition whose callee is not one of the five: the callee's admission
precondition at `q` from the one at `Q` (`down_*`), its wires' bounds by `omega`. -/
scoped macro "upgD " t:term : tactic => `(tactic| (
  refine upgC_id _ (params_of_find rfl) rfl ?_
  simp only [KC, String.reduceEq, or_self, or_false, false_or, ↓reduceIte]
  refine fun h1 h2 ↦ ⟨?_, h2⟩
  apply (($t) (Nat.le_of_lt hlt) _ _ h1) <;>
    (simp only [val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
       List.cons_append, List.nil_append, List.find?, nexpr_eval]
     try simp
     try simp only [hu]
     omega)))

variable (ae : ArrEnv) (hlt : q < Q)

include hlt in
set_option maxHeartbeats 16000000 in
/-- **The point addition reads an exponent window wire as a control**: under its control
contract its body meets the judgment for `q` and is even on `q`. -/
theorem ctl_affineAdd : ∀ d, GadgetEnv.find iqInlinedLit "iqAffineAdd" = some d → ∀ R,
    dict d.body = some R → ∀ env off, (KC q Q D "iqAffineAdd").pre env off →
      CtlL (UpgC iqInlinedLit ae (K Q D) (K Q D) (KC q Q D)) q ae env off R ∧
        parL q ae env off R = false := by
  ctl_special
  obtain ⟨hlo, hhi⟩ := hX
  simp [CtlL, CtlI, parL, parI, runCtl, runPar, leafCtl, srcL, srcI, nexpr_eval, GPred.eval]
  try simp only [hu]
  repeat' (first | apply And.intro | intro)
  all_goals (first
    | (upgX; omega)
    | upgD down_addMask q Q D
    | upgD down_gcdDiv q Q D
    | upgD down_gcdMul q Q D
    | upgD down_gcdRecord q Q D
    | upgD down_gcdUnrecord q Q D
    | upgD down_modAddAt q Q D
    | upgD down_modNegAt q Q D
    | upgD down_modSubAt q Q D
    | upgD down_squareSub q Q D
    | upgD down_xClear q Q D
    | omega)

#verify_clean ctl_affineAdd

#verify_clean down_addMask
#verify_clean down_gcdDiv
#verify_clean down_gcdMul
#verify_clean down_gcdRecord
#verify_clean down_gcdUnrecord
#verify_clean down_modAddAt
#verify_clean down_modNegAt
#verify_clean down_modSubAt
#verify_clean down_squareSub
#verify_clean down_xClear

end FormalRV.Audit.IonQ.Compilation.Control
