/-
  FormalRV.Descent.CapstoneMSB
  ────────────────────────────
  **THE CAPSTONE, CARRIED ACROSS THE MSB/LSB BOUNDARY.**

  `ShorCapstone.shorProgram_unitary_compiles_and_realizes` proves the compiled PPM program realises

      iqftMat 14 1 * applyMat 14 (oracleG …) * hLayerMat 14 2

  which lives in the rotation IR's LSB-first convention.  `GateDictionary` now supplies the missing
  equation `uc_eval (Gate.toUCom n g) = revPerm n * applyMat n g * revPerm n`, and
  `Dictionary.revPerm_conj_mul` says conjugation by `revPerm` is MULTIPLICATIVE.  Together they
  carry the whole closed form across the boundary factor by factor, turning the oracle factor into
  a genuine `uc_eval` — the semantics the success-probability chain is stated over.

  What this does NOT yet do: give MSB dictionary entries for `iqftMat` and `hLayerMat` themselves.
  They survive as conjugates (`revPerm * · * revPerm`).  `Dictionary.hadamard_dictionary` already
  relates `hadSum` to `uc_eval (BaseUCom.H q)`, so the H-layer entry is reachable; the banded-IQFT
  entry is the remaining one.  Both are named here rather than hidden.
-/
import FormalRV.Descent.GateDictionary
import FormalRV.Descent.ShorCapstone
import FormalRV.Descent.HLayerDict
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 40000

namespace FormalRV.Descent.CapstoneMSB

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Descent.Dictionary (revPerm revPerm_mul_self revPerm_conj_mul revPerm_conj_conj)
open FormalRV.Descent.GateDictionary (uc_eval_toUCom_eq_revPerm_conj)

/-! ## §1. Conjugation distributes over a product of three. -/

theorem conj_mul3 (n : Nat) (A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    revPerm n * (A * B * C) * revPerm n
      = (revPerm n * A * revPerm n) * (revPerm n * B * revPerm n)
          * (revPerm n * C * revPerm n) := by
  rw [revPerm_conj_mul, revPerm_conj_mul]

/-! ## §2. The oracle is well-typed at width 21. -/

theorem oracle_wellTyped :
    Gate.WellTyped 14 (ShorCapstone.shorOracleG2) :=
  FormalRV.Descent.GateDictionary.wellTyped_of_opsOK_width 14 (by omega) _
    ShorCapstone.shorOracleG2_opsOK ShorCapstone.shorOracleG2_width

/-! ## §3. THE LIFT. -/

/-- **★★★ THE COMPILED PROGRAM'S CLOSED FORM, IN THE `uc_eval` CONVENTION.**

Conjugating the rotation-IR closed form by bit reversal turns the ORACLE factor into
`uc_eval (Gate.toUCom 14 oracleG)` — literally the semantics `Shor_correct_var` is stated over.
The H-layer and banded-IQFT factors survive as `revPerm`-conjugates; their own dictionary entries
are the remaining work and are named in this module's header, not hidden. -/
theorem closedForm_msb :
    revPerm 14
        * (iqftMat 14 1 * applyMat 14 (ShorCapstone.shorOracleG2) * hLayerMat 14 2)
        * revPerm 14
      = (revPerm 14 * iqftMat 14 1 * revPerm 14)
          * uc_eval (Gate.toUCom 14 (ShorCapstone.shorOracleG2))
          * (revPerm 14 * hLayerMat 14 2 * revPerm 14) := by
  rw [conj_mul3, uc_eval_toUCom_eq_revPerm_conj 14 _ oracle_wellTyped]

/-- The same statement solved for the LSB side: the rotation-IR closed form IS the conjugate of a
product whose middle factor is a genuine `uc_eval`.  This is the form a downstream consumer that
starts from `ShorCapstone` wants. -/
theorem closedForm_lsb_eq_conj :
    iqftMat 14 1 * applyMat 14 (ShorCapstone.shorOracleG2) * hLayerMat 14 2
      = revPerm 14
          * ((revPerm 14 * iqftMat 14 1 * revPerm 14)
              * uc_eval (Gate.toUCom 14 (ShorCapstone.shorOracleG2))
              * (revPerm 14 * hLayerMat 14 2 * revPerm 14))
          * revPerm 14 := by
  rw [← closedForm_msb, revPerm_conj_conj]


/-! ## §4. Discharging the H-layer factor too. -/

/-- At `k = 2` the H-layer's scalar is `(√2/2)^2 = 1/2`, so the conjugate is `2 •` its `uc_eval`. -/
theorem hLayer_conj_eq :
    revPerm 14 * hLayerMat 14 2 * revPerm 14
      = (2 : ℂ) • uc_eval (HLayerDict.hLayerU 14 2) := by
  have h := HLayerDict.hLayerMat_dictionary 14 (by omega) 2 (by omega)
  have hr : ((Real.sqrt 2 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hs : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, hr]
    norm_num
  rw [hs] at h
  rw [h, smul_smul]
  norm_num

/-- **★★★ TWO OF THREE FACTORS IN `uc_eval` FORM.**  Only the banded inverse QFT survives as a
`revPerm`-conjugate; the oracle and the H-layer are now genuine `uc_eval`s. -/
theorem closedForm_msb_hlayer :
    revPerm 14
        * (iqftMat 14 1 * applyMat 14 (ShorCapstone.shorOracleG2) * hLayerMat 14 2)
        * revPerm 14
      = (revPerm 14 * iqftMat 14 1 * revPerm 14)
          * uc_eval (Gate.toUCom 14 (ShorCapstone.shorOracleG2))
          * ((2 : ℂ) • uc_eval (HLayerDict.hLayerU 14 2)) := by
  rw [closedForm_msb, hLayer_conj_eq]

#verify_clean FormalRV.Descent.CapstoneMSB.hLayer_conj_eq
#verify_clean FormalRV.Descent.CapstoneMSB.closedForm_msb_hlayer
#verify_clean FormalRV.Descent.CapstoneMSB.conj_mul3
#verify_clean FormalRV.Descent.CapstoneMSB.oracle_wellTyped
#verify_clean FormalRV.Descent.CapstoneMSB.closedForm_msb
#verify_clean FormalRV.Descent.CapstoneMSB.closedForm_lsb_eq_conj

end FormalRV.Descent.CapstoneMSB
