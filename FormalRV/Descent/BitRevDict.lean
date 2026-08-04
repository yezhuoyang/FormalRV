/-
  FormalRV.Descent.BitRevDict
  ───────────────────────────
  **THE BIT-REVERSAL FACTOR OF `iqftMat`, AS A `uc_eval`.**

  `iqftMat n k = ladderMat n k * hadSum n k * bitRevMat n (k+1) ((k+1)/2)`
  (`PauliRotation/Correctness/ShorEndToEnd.lean:158`).  `CapstoneMSB` has already carried the
  oracle and the H-layer across the MSB/LSB boundary; this module does the third of `iqftMat`'s
  own three factors.

  The observation that makes it short: `bitRevMat` is built ENTIRELY from `applyMat n (.CX …)`
  (`ShorEndToEnd.lean:127`), so it is `applyMat` of a single composite `Gate` — and
  `GateDictionary.uc_eval_toUCom_eq_revPerm_conj` then applies once, rather than gate by gate.

  Remaining after this: `ladderMat` (the banded CS† ladder), whose per-gate entry is
  `Dictionary.controlled_Rz_dictionary`.
-/
import FormalRV.Descent.GateDictionary
import FormalRV.PauliRotation.Correctness.ShorEndToEnd
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.BitRevDict

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Resource (width)
open FormalRV.Descent.Dictionary (revPerm)
open FormalRV.Descent.GateDictionary (uc_eval_toUCom_eq_revPerm_conj wellTyped_of_opsOK_width)

/-! ## §1. The bit-reversal cascade as a `Gate`. -/

/-- A SWAP as three CNOTs, in the association `bitRevMat` uses. -/
def swapG (a b : Nat) : Gate := .seq (.seq (.CX a b) (.CX b a)) (.CX a b)

/-- The cascade, mirroring `bitRevMat`'s own recursion. -/
def bitRevG (k : Nat) : Nat → Gate
  | 0     => .I
  | i + 1 => .seq (bitRevG k i) (swapG i (k - 1 - i))

theorem width_swapG (a b n : Nat) (ha : a < n) (hb : b < n) : width (swapG a b) ≤ n := by
  simp only [swapG, width, Nat.max_le]
  omega

theorem width_bitRevG (k n : Nat) (hk : k ≤ n) (hn : 0 < n) :
    ∀ i, i ≤ k / 2 → width (bitRevG k i) ≤ n := by
  intro i
  induction i with
  | zero => intro _; simp [bitRevG, width]
  | succ i ih =>
      intro hi
      have h1 : i < n := by omega
      have h2 : k - 1 - i < n := by omega
      simp only [bitRevG, width, Nat.max_le]
      exact ⟨ih (by omega), width_swapG i (k - 1 - i) n h1 h2⟩

/-! ## §2. `bitRevMat` IS `applyMat` of that gate. -/

theorem applyMat_swapG (n a b : Nat) (ha : a < n) (hb : b < n) :
    applyMat n (swapG a b)
      = applyMat n (.CX a b) * applyMat n (.CX b a) * applyMat n (.CX a b) := by
  simp only [swapG]
  rw [applyMat_seq n _ (.CX a b) (by simp only [width, Nat.max_le]; omega),
      applyMat_seq n (.CX a b) (.CX b a) (by simp only [width, Nat.max_le]; omega),
      Matrix.mul_assoc]

/-- **The cascade's matrix is `applyMat` of one composite gate.** -/
theorem applyMat_bitRevG (n k : Nat) (hk : k ≤ n) (hn : 0 < n) :
    ∀ i, i ≤ k / 2 → applyMat n (bitRevG k i) = bitRevMat n k i := by
  intro i
  induction i with
  | zero => intro _; simp [bitRevG, bitRevMat, applyMat_I]
  | succ i ih =>
      intro hi
      have h1 : i < n := by omega
      have h2 : k - 1 - i < n := by omega
      show applyMat n (.seq (bitRevG k i) (swapG i (k - 1 - i))) = _
      rw [applyMat_seq n _ _ (width_bitRevG k n hk hn i (by omega)),
          applyMat_swapG n i (k - 1 - i) h1 h2, ih (by omega)]
      rfl

/-! ## §3. THE DICTIONARY ENTRY. -/

theorem opsOK_swapG (a b : Nat) (hab : a ≠ b) : opsOK (swapG a b) = true := by
  simp [swapG, opsOK, hab, Ne.symm hab]

theorem opsOK_bitRevG (k : Nat) (hk : 0 < k) :
    ∀ i, i ≤ k / 2 → opsOK (bitRevG k i) = true := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
      intro hi
      have hne : i ≠ k - 1 - i := by omega
      simp only [bitRevG, opsOK, Bool.and_eq_true]
      exact ⟨ih (by omega), opsOK_swapG i (k - 1 - i) hne⟩

/-- **★★ THE BIT-REVERSAL DICTIONARY ENTRY.**  The rotation IR's `bitRevMat`, conjugated by bit
reversal, is the `uc_eval` of a genuine `Gate`. -/
theorem bitRevMat_dictionary (n k : Nat) (hk : k ≤ n) (hkpos : 0 < k) (hn : 0 < n) :
    revPerm n * bitRevMat n k (k / 2) * revPerm n
      = uc_eval (Gate.toUCom n (bitRevG k (k / 2))) := by
  rw [← applyMat_bitRevG n k hk hn (k / 2) le_rfl,
      uc_eval_toUCom_eq_revPerm_conj n _
        (wellTyped_of_opsOK_width n hn _ (opsOK_bitRevG k hkpos (k / 2) le_rfl)
          (width_bitRevG k n hk hn (k / 2) le_rfl))]

#verify_clean FormalRV.Descent.BitRevDict.width_swapG
#verify_clean FormalRV.Descent.BitRevDict.width_bitRevG
#verify_clean FormalRV.Descent.BitRevDict.applyMat_swapG
#verify_clean FormalRV.Descent.BitRevDict.applyMat_bitRevG
#verify_clean FormalRV.Descent.BitRevDict.opsOK_swapG
#verify_clean FormalRV.Descent.BitRevDict.opsOK_bitRevG
#verify_clean FormalRV.Descent.BitRevDict.bitRevMat_dictionary

end FormalRV.Descent.BitRevDict
