/-
  FormalRV.Descent.LadderDict
  ───────────────────────────
  **THE LAST DICTIONARY ENTRY: `ladderMat`.**

  `iqftMat n k = ladderMat n k * hadSum n k * bitRevMat n (k+1) ((k+1)/2)`
  (`PauliRotation/Correctness/ShorEndToEnd.lean:158`).  Two of those three factors already have
  `uc_eval` entries — `hadSum` via `Dictionary.hadamard_dictionary`, `bitRevMat` via
  `BitRevDict.bitRevMat_dictionary`.  This module does the third, and with it every matrix factor
  in the capstone's closed form has one.

  `ladderMat n (t+1) = ladderMat n t * hadSum n t * csDagMat n t`
  (`ShorEndToEnd.lean:80`), and `Dictionary.csDag_dictionary` already gives the CS† entry
  (`csDagMat` IS the LSB controlled phase at `−π/2`).  So this is the same induction as
  `HLayerDict.hLayerMat_dictionary`, with one extra factor per step.

  The `BaseUCom` mirror `ladderU` is built so that `uc_eval (seq a b) = uc_eval b * uc_eval a`
  reproduces `ladderMat`'s own left-to-right order.
-/
import FormalRV.Descent.DictionaryLeg
import FormalRV.PauliRotation.Correctness.ShorEndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.LadderDict

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.Descent.Dictionary
  (revPerm revPerm_mul_self revPerm_conj_mul hadamard_dictionary csDag_dictionary
   uc_eval_SKIP_eq_one)

/-- `uc_eval` of a sequence, in the SQIR orientation (proved by `rfl`, so the orientation is on
the record rather than assumed).  Inlined rather than imported: the only other source pulls a
transitively-broken olean in `Arithmetic/Windowed/`. -/
theorem uc_eval_seq {n : Nat} (a b : BaseUCom n) :
    (uc_eval (UCom.seq a b) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = uc_eval b * uc_eval a := rfl

/-- `revPerm` collapses through a right-associated product. -/
theorem revPerm_revPerm_mul (n : Nat) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    revPerm n * (revPerm n * X) = X := by
  rw [← Matrix.mul_assoc, revPerm_mul_self, Matrix.one_mul]

/-- The banded ladder as a `BaseUCom`, ordered so that `uc_eval (seq a b) = uc_eval b * uc_eval a`
reproduces `ladderMat n (t+1) = ladderMat n t * hadSum n t * csDagMat n t`. -/
noncomputable def ladderU (n : Nat) : Nat → BaseUCom n
  | 0     => BaseUCom.SKIP
  | t + 1 =>
      UCom.seq (UCom.seq (BaseUCom.controlled_Rz t (t + 1) (-(Real.pi / 2))) (BaseUCom.H t))
        (ladderU n t)

/-- **★★ THE LADDER DICTIONARY ENTRY.**  The banded IQFT ladder's `uc_eval` is the rotation IR's
`ladderMat`, conjugated by bit reversal, with one `√2/2` per Hadamard. -/
theorem ladderMat_dictionary (n : Nat) (hn : 0 < n) :
    ∀ t, t + 1 < n →
      (uc_eval (ladderU n t) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ t • (revPerm n * ladderMat n t * revPerm n) := by
  intro t
  induction t with
  | zero =>
      intro _
      show (uc_eval (BaseUCom.SKIP : BaseUCom n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
      rw [uc_eval_SKIP_eq_one n hn]
      show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 0 • (revPerm n * (1 : Matrix _ _ ℂ) * revPerm n)
      rw [pow_zero, one_smul, Matrix.mul_one, revPerm_mul_self]
  | succ t ih =>
      intro ht
      show (uc_eval (UCom.seq (UCom.seq
              (BaseUCom.controlled_Rz t (t + 1) (-(Real.pi / 2))) (BaseUCom.H t))
              (ladderU n t)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
      rw [uc_eval_seq, uc_eval_seq, ih (by omega),
          hadamard_dictionary n t (by omega), csDag_dictionary n t (by omega)]
      show _ = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ (t + 1)
        • (revPerm n * (ladderMat n t * hadSum n t * csDagMat n t) * revPerm n)
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
        revPerm_revPerm_mul]
      rw [pow_succ]
      congr 1
      push_cast; ring

#verify_clean FormalRV.Descent.LadderDict.revPerm_revPerm_mul
#verify_clean FormalRV.Descent.LadderDict.uc_eval_seq
#verify_clean FormalRV.Descent.LadderDict.ladderMat_dictionary

end FormalRV.Descent.LadderDict
