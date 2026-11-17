import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Adders
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# IonQ admission: the binary GCD and its replays

One step of the binary GCD and its inverse on the low wires of the two registers, the group of
three steps with its six history bits moved to the tape, the `nG` groups (`iqGcdRecord`,
`iqGcdUnrecord`), and the replays of the recorded steps on the dividend (`iqGcdDiv`, `iqGcdMul`):
the halving and doubling modulo the prime, the exchange of zero with the prime, the modular
addition of one step.  Their registers lie in the order the program gives them (`Contracts`).

A loop's step `a` writes its records at `a·S` for the step's budget `S`; `mul_succ_le` and
`mul_step_le` bound that product by the loop's budget.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.IonQ.Compilation

/-- Step `a` of `m`, each of budget `S`, ends within `m·S`. -/
theorem mul_succ_le (a m S : Nat) (h : a + 1 ≤ m) : a * S + S ≤ m * S := by
  have h1 := Nat.mul_le_mul_right S h
  have e : (a + 1) * S = a * S + S := by ring
  omega

/-- Group `k` of `m`, each of three steps of budget `S`, ends within `3·m·S`. -/
theorem mul_step_le (k m S : Nat) (h : k < m) : k * (3 * S) + 3 * S ≤ 3 * m * S := by
  have h1 : (k + 1) * (3 * S) ≤ m * (3 * S) := Nat.mul_le_mul_right (3 * S) h
  have e1 : (k + 1) * (3 * S) = k * (3 * S) + 3 * S := by ring
  have e2 : m * (3 * S) = 3 * m * S := by ring
  omega

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdStep : GadgetOK Q D ae "iqGcdStep" := by
  gadget_start
  have e1 : (3 * u "tr" - 1) % 3 = 2 := three_pred_mod (by omega)
  have e2 : (3 * u "tr" - 1) / 3 = u "tr" - 1 := three_pred_div (by omega)
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, hu, e1, e2]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdUnstep : GadgetOK Q D ae "iqGcdUnstep" := by
  gadget_start
  have e1 : (3 * u "tr" - 1) % 3 = 2 := three_pred_mod (by omega)
  have e2 : (3 * u "tr" - 1) / 3 = u "tr" - 1 := three_pred_div (by omega)
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, hu, e1, e2]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_halveMod : GadgetOK Q D ae "iqHalveMod" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_doubleMod : GadgetOK Q D ae "iqDoubleMod" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_zeroPSwap : GadgetOK Q D ae "iqZeroPSwap" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdDivAdd : GadgetOK Q D ae "iqGcdDivAdd" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdDivStep : GadgetOK Q D ae "iqGcdDivStep" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdMulStep : GadgetOK Q D ae "iqGcdMulStep" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdGroup : GadgetOK Q D ae "iqGcdGroup" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (rename_i k hk; interval_cases k <;> split_ifs <;> arith)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdUngroup : GadgetOK Q D ae "iqGcdUngroup" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (rename_i k hk; interval_cases k <;> split_ifs <;> arith)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdRecord : GadgetOK Q D ae "iqGcdRecord" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (rename_i k hk
             have F := mul_step_le k (u "nG") (u "n" + 2 + u "tr") hk
             arith)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdUnrecord : GadgetOK Q D ae "iqGcdUnrecord" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (first
    | (have F := mul_step_le 0 (u "nG") (u "n" + 2 + u "tr") (by omega); arith)
    | (rename_i k hk
       have F := mul_step_le (1 + k) (u "nG") (u "n" + 2 + u "tr") (by omega)
       arith))

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdDiv : GadgetOK Q D ae "iqGcdDiv" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (first
    | (have F := mul_succ_le 2 (3 * u "nG") (u "n" + 2 * u "kap" + u "del" + u "tau" - 2)
         (by omega)
       arith)
    | (rename_i k1 h1 k h
       have F := mul_succ_le (3 * (1 + k1) + k - 1) (3 * u "nG")
         (u "n" + 2 * u "kap" + u "del" + u "tau" - 2) (by omega)
       arith))

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gcdMul : GadgetOK Q D ae "iqGcdMul" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (first
    | (have F := mul_succ_le 2 (3 * u "nG") (u "n" + 2 * u "kap" + u "del" + u "tau" - 2)
         (by omega)
       arith)
    | (have F := mul_succ_le (3 * u "nG" - 3) (3 * u "nG")
         (u "n" + 2 * u "kap" + u "del" + u "tau" - 2) (by omega)
       arith)
    | (have F := mul_succ_le (3 * u "nG" - 2) (3 * u "nG")
         (u "n" + 2 * u "kap" + u "del" + u "tau" - 2) (by omega)
       arith)
    | (rename_i k1 h1 k h
       have F := mul_succ_le (3 * (1 + k1) + k) (3 * u "nG")
         (u "n" + 2 * u "kap" + u "del" + u "tau" - 2) (by omega)
       arith))

#verify_clean mul_succ_le
#verify_clean mul_step_le
#verify_clean ok_gcdStep
#verify_clean ok_gcdUnstep
#verify_clean ok_halveMod
#verify_clean ok_doubleMod
#verify_clean ok_zeroPSwap
#verify_clean ok_gcdDivAdd
#verify_clean ok_gcdDivStep
#verify_clean ok_gcdMulStep
#verify_clean ok_gcdGroup
#verify_clean ok_gcdUngroup
#verify_clean ok_gcdRecord
#verify_clean ok_gcdUnrecord
#verify_clean ok_gcdDiv
#verify_clean ok_gcdMul

end FormalRV.Audit.IonQ.Compilation.Admission
