/-
  FormalRV.Descent.HLayerDict
  ───────────────────────────
  **THE H-LAYER DICTIONARY ENTRY.**

  `CapstoneMSB.closedForm_msb` carries the compiled program's closed form across the MSB/LSB
  boundary and turns the ORACLE factor into a genuine `uc_eval`.  The other two factors survive as
  `revPerm`-conjugates.  This module discharges one of them: the H-layer.

  `Dictionary.hadamard_dictionary` already gives the single-qubit entry
  `uc_eval (BaseUCom.H q) = (√2/2) • (revPerm n * hadSum n q * revPerm n)`.
  `hLayerMat n k` is just the product `hadSum n (k-1) ⋯ hadSum n 0`
  (`PauliRotation/Correctness/ShorEndToEnd.lean:49`), so the layer entry is that single-qubit fact
  plus `revPerm_conj_mul` (conjugation is multiplicative), by induction on `k`.

  The remaining un-dischargedfactor is the banded IQFT (`iqftMat`); it is named in `CapstoneMSB`.
-/
import FormalRV.Descent.DictionaryLeg
import FormalRV.Descent.LadderProd
import FormalRV.PauliRotation.Correctness.ShorEndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.HLayerDict

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.Descent.Dictionary
  (revPerm revPerm_mul_self revPerm_conj_mul hadamard_dictionary)

/-- The H-layer as a `BaseUCom`, built to mirror `hLayerMat`'s own recursion:
`hLayerMat n (k+1) = hadSum n k * hLayerMat n k`, and `uc_eval (seq a b) = uc_eval b * uc_eval a`. -/
noncomputable def hLayerU (n : Nat) : Nat → BaseUCom n
  | 0     => BaseUCom.SKIP
  | k + 1 => UCom.seq (hLayerU n k) (BaseUCom.H k)

/-- **★★ THE H-LAYER DICTIONARY ENTRY.**  The `uc_eval` semantics of the H-layer is the rotation
IR's `hLayerMat`, conjugated by bit reversal, with one `√2/2` per Hadamard. -/
theorem hLayerMat_dictionary (n : Nat) (hn : 0 < n) :
    ∀ k, k ≤ n →
      (uc_eval (hLayerU n k) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ k • (revPerm n * hLayerMat n k * revPerm n) := by
  intro k
  induction k with
  | zero =>
      intro _
      show (uc_eval (BaseUCom.SKIP : BaseUCom n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
      rw [Dictionary.uc_eval_SKIP_eq_one n hn]
      show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 0 • (revPerm n * (1 : Matrix _ _ ℂ) * revPerm n)
      rw [pow_zero, one_smul, Matrix.mul_one, revPerm_mul_self]
  | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      show (uc_eval (UCom.seq (hLayerU n k) (BaseUCom.H k))
              : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
      rw [LadderProd.uc_eval_seq, hadamard_dictionary n k hkn, ih (by omega),
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, revPerm_conj_mul]
      show _ = (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ (k + 1) • (revPerm n * (hadSum n k * hLayerMat n k) * revPerm n)
      rw [pow_succ]
      congr 1
      push_cast
      ring

#verify_clean FormalRV.Descent.HLayerDict.hLayerMat_dictionary

end FormalRV.Descent.HLayerDict
