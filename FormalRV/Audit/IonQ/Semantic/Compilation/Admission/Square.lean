import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.SquareParts
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring

/-!
# IonQ admission: the square and the square-subtract

The square of `n` bits and its inverse write `n·(n + 3)/2 − 1` records, step `i` at an offset
quadratic in `i`; `sq_step_records`, `sq_inv_records` and `sq_last_records` are the arithmetic of
those offsets.  Above them the three parts of the square-subtract (`iqSqLow`, `iqSqHigh`,
`iqSqCross`) and `iqSquareSub`.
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

/-! ## The offsets of the square's records -/

theorem even_mul_add_three (n : Nat) : n * (n + 3) % 2 = 0 := by
  have h := Nat.even_mul_succ_self n
  rw [Nat.even_iff] at h
  have e : n * (n + 3) = n * (n + 1) + 2 * n := by ring
  omega

/-- Step `k` of the square: its offset does not truncate, and its records end within the
square's. -/
theorem sq_step_records (n k : Nat) (h : k + 2 ≤ n) :
    k * (k - 1) % 2 = 0 ∧ n * (n + 3) % 2 = 0 ∧ k * (k - 1) ≤ 2 * (k * n) ∧
      4 * n + 2 * (k * n) + 2 ≤ n * (n + 3) + k * (k - 1) + 2 * k := by
  refine ⟨Nat.even_iff.mp (Nat.even_mul_pred_self k), even_mul_add_three n, ?_, ?_⟩
  · have h1 : k * (k - 1) ≤ k * (2 * n) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (2 * n) = 2 * (k * n) := by ring
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 2 + m := ⟨n - k - 2, by omega⟩
    rcases k with _ | j
    · have e : (0 + 2 + m) * (0 + 2 + m + 3) = 4 * (0 + 2 + m) + 2 + (m * m + 3 * m) := by ring
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
      omega
    · have e : (j + 1 + 2 + m) * (j + 1 + 2 + m + 3) + (j + 1) * j + 2 * (j + 1) =
          4 * (j + 1 + 2 + m) + 2 * ((j + 1) * (j + 1 + 2 + m)) + 2 + (m * m + 3 * m) := by ring
      simp only [Nat.add_sub_cancel]
      omega

/-- Step `1 + k` of the inverse square. -/
theorem sq_inv_records (n k : Nat) (h : k + 3 ≤ n) :
    (1 + k) * (1 + k + 3) % 2 = 0 ∧ n * (n + 3) % 2 = 0 ∧
      (1 + k) * (1 + k + 3) + 2 * k + 8 ≤ n * (n + 3) := by
  refine ⟨even_mul_add_three (1 + k), even_mul_add_three n, ?_⟩
  have h1 : (k + 3) * (k + 4) ≤ n * (n + 3) := Nat.mul_le_mul h (by omega)
  have h2 : (1 + k) * (1 + k + 3) + 2 * k + 8 = (k + 3) * (k + 4) := by ring
  omega

/-- The last adder of the inverse square, and the first of the square. -/
theorem sq_last_records (n : Nat) (h : 2 ≤ n) :
    (n - 1) * (n + 2) % 2 = 0 ∧ n * (n + 3) % 2 = 0 ∧
      (n - 1) * (n + 2) + 2 * n + 2 = n * (n + 3) ∧ 10 ≤ n * (n + 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : m * (m + 1 + 2) + 2 * (m + 1) + 2 = (m + 1) * (m + 1 + 3) := by ring
  have h3 := even_mul_add_three m
  have h4 : 2 * 5 ≤ (m + 1) * (m + 1 + 3) := Nat.mul_le_mul h (by omega)
  simp only [Nat.add_sub_cancel]
  exact ⟨h3, even_mul_add_three (m + 1), e, h4⟩

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_square : GadgetOK Q D ae "iqSquare" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (first
    | (obtain ⟨F1, F2, F3, F4⟩ := sq_last_records (u "n") (by omega); arith)
    | (rename_i k hk; obtain ⟨F1, F2, F3, F4⟩ := sq_step_records (u "n") k (by omega); arith))

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_squareInv : GadgetOK Q D ae "iqSquareInv" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (first
    | (obtain ⟨F1, F2, F3, F4⟩ := sq_last_records (u "n") (by omega); arith)
    | (rename_i k hk; obtain ⟨F1, F2, F3⟩ := sq_inv_records (u "n") k (by omega); arith))

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_sqLow : GadgetOK Q D ae "iqSqLow" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (obtain ⟨F1, F2, F3, F4⟩ := sq_last_records (u "n" / 2) (by omega); arith)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_sqHigh : GadgetOK Q D ae "iqSqHigh" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all
  all_goals (obtain ⟨F1, F2, F3, F4⟩ := sq_last_records (u "n" / 2) (by omega); arith)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_sqCross : GadgetOK Q D ae "iqSqCross" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_squareSub : GadgetOK Q D ae "iqSquareSub" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

#verify_clean sq_step_records
#verify_clean sq_inv_records
#verify_clean sq_last_records
#verify_clean ok_square
#verify_clean ok_squareInv
#verify_clean ok_sqLow
#verify_clean ok_sqHigh
#verify_clean ok_sqCross
#verify_clean ok_squareSub

end FormalRV.Audit.IonQ.Compilation.Admission
