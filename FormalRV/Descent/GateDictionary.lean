/-
  FormalRV.Descent.GateDictionary
  ───────────────────────────────
  **THE CHOKE POINT, CLOSED.**

  The very first audit of this effort found that nothing in the lower stack could compose with
  anything in the upper stack, for one reason:

    * everything ABOVE the logic level is stated over `uc_eval`, whose basis states are encoded by
      `funbool_to_nat`, documented BIG-ENDIAN (`Core/QuantumLib.lean:27`: "f 0 is the
      most-significant bit");
    * everything BELOW is stated over `applyMat` (`PauliRotation/Semantics/BasisAction.lean:232`),
      indexed by `Nat.testBit`, i.e. LSB-first.

  and that the obvious repair `uc_eval (Gate.toUCom n g) = applyMat n g` is **FALSE** — the two
  differ by a bit-reversal conjugation.  `applyMat` occurs in 8 files, all inside
  `FormalRV/PauliRotation/`; `uc_eval` occurs there only in three docstrings, one of which
  (`Correctness/ShorEndToEnd.lean:29`) calls this bridge "unstarted".

  This module states and proves it:

      uc_eval (Gate.toUCom n g) = revPerm n * applyMat n g * revPerm n

  Everything it needs already existed and had never been put together:
  `uc_eval_toUCom_acts_on_basis` (Arithmetic/Correctness.lean:229),
  `f_to_vec_lsb_testBit_eq_basis_bitReverse` and `bitReverseVal_involutive`
  (Arithmetic/BitReverseVal.lean — LIVE, gated, and never used for this),
  `revPerm_mul_basis` (Descent/DictionaryLeg.lean:416), and `matrix_eq_of_basis_action`.
-/
import FormalRV.Descent.DictionaryLeg
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.PauliRotation.Semantics.BasisAction
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.GateDictionary

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Descent.Dictionary (revPerm revPerm_mul_basis)

/-! ## §1. The LSB index of a bit function. -/

/-- The value in `[0, 2^n)` whose LOW bits are `f 0, f 1, …` — the index `applyMat` uses.
Defined through the MSB reader so that `bitReverseVal_involutive` applies directly. -/
def lsbIdx (n : Nat) (f : Nat → Bool) : Nat := bitReverseVal n (funbool_to_nat n f)

theorem lsbIdx_lt (n : Nat) (f : Nat → Bool) : lsbIdx n f < 2 ^ n := bitReverseVal_lt n _

theorem lsbIdx_testBit (n : Nat) (f : Nat → Bool) (j : Nat) (hj : j < n) :
    (lsbIdx n f).testBit j = f j := by
  unfold lsbIdx
  rw [bitReverseVal_testBit n _ j hj, funbool_to_nat_testBit n f (n - 1 - j) (by omega)]
  congr 1; omega

/-- Reversing the LSB index recovers the MSB index — the involution, in the form §3 consumes. -/
theorem bitReverseVal_lsbIdx (n : Nat) (f : Nat → Bool) :
    bitReverseVal n (lsbIdx n f) = funbool_to_nat n f :=
  bitReverseVal_involutive n _ (funbool_to_nat_lt n f)

/-- Two indices below `2^n` agreeing on every bit below `n` are equal. -/
theorem eq_of_testBit_lt (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ k, k < n → a.testBit k = b.testBit k) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## §2. `applyMat` is the LSB permutation matrix. -/

theorem applyMat_mul_basis (n : Nat) (g : Gate) (w : Nat) (hw : w < 2 ^ n) :
    applyMat n g * basis_vector (2 ^ n) w
      = basis_vector (2 ^ n) (lsbIdx n (Gate.applyNat g (fun b => w.testBit b))) := by
  ext i j
  rw [show j = (0 : Fin 1) from Subsingleton.elim _ _,
      mul_basis_vector_apply _ w hw i]
  have hiff : (∀ k, k < n → (i : Nat).testBit k
        = Gate.applyNat g (fun b => w.testBit b) k)
      ↔ (i : Nat) = lsbIdx n (Gate.applyNat g (fun b => w.testBit b)) := by
    constructor
    · intro hall
      exact eq_of_testBit_lt n _ _ i.isLt (lsbIdx_lt n _)
        (fun k hk => by rw [hall k hk, lsbIdx_testBit n _ k hk])
    · intro h k hk
      rw [h, lsbIdx_testBit n _ k hk]
  simp only [applyMat, basis_vector, hiff]

/-! ## §3. THE DICTIONARY. -/

/-- **★★★ THE MSB/LSB DICTIONARY FOR THE GATE IR.**  The `uc_eval` semantics of a well-typed
`Gate` is the `applyMat` semantics conjugated by bit reversal.

This is the equation the first audit of this effort identified as the single reason no theorem in
the lower stack could compose with any theorem in the upper stack — and which it also showed is
FALSE without the conjugation (`Dictionary.dictionary_needs_conjugation`). -/
theorem uc_eval_toUCom_eq_revPerm_conj (n : Nat) (g : Gate) (h_wt : Gate.WellTyped n g) :
    (uc_eval (Gate.toUCom n g) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      = revPerm n * applyMat n g * revPerm n := by
  refine matrix_eq_of_basis_action _ _ (fun k => ?_)
  -- name the LSB pre-image of `k`
  set e : Nat := bitReverseVal n (k : Nat) with he
  have hek : bitReverseVal n e = (k : Nat) := bitReverseVal_involutive n _ k.isLt
  have helt : e < 2 ^ n := bitReverseVal_lt n _
  have hbk : basis_vector (2 ^ n) (k : Nat) = f_to_vec n (fun j => e.testBit j) := by
    rw [f_to_vec_lsb_testBit_eq_basis_bitReverse n e, hek]
  -- LEFT: the repo's own basis action, on the LSB reading of `k`
  have hL : uc_eval (Gate.toUCom n g) * basis_vector (2 ^ n) (k : Nat)
      = basis_vector (2 ^ n) (funbool_to_nat n (Gate.applyNat g (fun j => e.testBit j))) := by
    rw [hbk, uc_eval_toUCom_acts_on_basis n g h_wt]
    rfl
  -- RIGHT: revPerm, then the LSB permutation, then revPerm
  have hR : (revPerm n * applyMat n g * revPerm n) * basis_vector (2 ^ n) (k : Nat)
      = basis_vector (2 ^ n) (funbool_to_nat n (Gate.applyNat g (fun j => e.testBit j))) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, revPerm_mul_basis n (k : Nat) k.isLt, ← he,
        applyMat_mul_basis n g e helt,
        revPerm_mul_basis n _ (lsbIdx_lt n _), bitReverseVal_lsbIdx]
  rw [hL, hR]

/-! ## §4. Discharging `Gate.WellTyped` from the two Bool guards.

`Gate.WellTyped` has no `Decidable` instance, so a consumer cannot `decide` it — and on a
width-21 gate that would be undesirable anyway.  But it IS exactly `opsOK` (operand distinctness)
plus `width ≤ n` (wires in range), with `0 < n` for the identity.  Proving that once means every
downstream user discharges it from facts they already have. -/

theorem wellTyped_of_opsOK_width (n : Nat) (hn : 0 < n) : ∀ (g : Gate),
    opsOK g = true → FormalRV.Resource.width g ≤ n → Gate.WellTyped n g := by
  intro g
  induction g with
  | I => intro _ _; exact hn
  | X q =>
      intro _ h
      simp only [FormalRV.Resource.width] at h
      exact (by omega : q < n)
  | CX a b =>
      intro ho h
      simp only [opsOK, decide_eq_true_eq] at ho
      simp only [FormalRV.Resource.width, Nat.max_le] at h
      exact ⟨by omega, by omega, ho⟩
  | CCX a b c =>
      intro ho h
      simp only [opsOK, Bool.and_eq_true, decide_eq_true_eq] at ho
      simp only [FormalRV.Resource.width, Nat.max_le] at h
      exact ⟨by omega, by omega, by omega, ho.1.1, ho.1.2, ho.2⟩
  | seq g₁ g₂ ih₁ ih₂ =>
      intro ho h
      simp only [opsOK, Bool.and_eq_true] at ho
      simp only [FormalRV.Resource.width, Nat.max_le] at h
      exact ⟨ih₁ ho.1 h.1, ih₂ ho.2 h.2⟩

#verify_clean FormalRV.Descent.GateDictionary.wellTyped_of_opsOK_width

#verify_clean FormalRV.Descent.GateDictionary.lsbIdx_lt
#verify_clean FormalRV.Descent.GateDictionary.lsbIdx_testBit
#verify_clean FormalRV.Descent.GateDictionary.bitReverseVal_lsbIdx
#verify_clean FormalRV.Descent.GateDictionary.eq_of_testBit_lt
#verify_clean FormalRV.Descent.GateDictionary.applyMat_mul_basis
#verify_clean FormalRV.Descent.GateDictionary.uc_eval_toUCom_eq_revPerm_conj

end FormalRV.Descent.GateDictionary
