import FormalRV.Core.QuantumLib
import FormalRV.Verifier.ProofGate

/-!
# Finite-width bit-reversal value bridge

This module makes explicit the bit-order convention between the MSB-first `funbool_to_nat` and the
LSB-first `Nat.testBit` encoding: reading an LSB-encoded register `fun j => e.testBit j` through
`f_to_vec` gives the basis state at the bit-reversed value `bitReverseVal n e`, not at `e`
(`f_to_vec_lsb_testBit_eq_basis_bitReverse`). It proves `funbool_to_nat_testBit` (bit `i` of
`funbool_to_nat n f` is `f (n-1-i)`), `bitReverseVal_testBit`, `bitReverseVal_lt` and
`bitReverseVal_involutive`, which recovers `e` from a bit-reversed index. `funbool_to_nat_testBit`
restates `RunwayPrepCore.fbn_testBit` here so that the bridge needs no Shor import.
-/

namespace FormalRV.Framework

/-- **Bit `i` of `funbool_to_nat n f` is `f (n-1-i)`** (MSB-first: `f 0` is the top bit). -/
theorem funbool_to_nat_testBit (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (funbool_to_nat n f).testBit i = f (n - 1 - i) := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [funbool_to_nat_succ]
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · subst hi0
      rw [show 2 * funbool_to_nat m f + (if f m then 1 else 0)
            = (if f m then 1 else 0) + 2 * funbool_to_nat m f from by ring, Nat.testBit_zero]
      simp only [Nat.add_mul_mod_self_left]
      rcases hfm : f m with _ | _ <;> simp [hfm]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [show 2 * funbool_to_nat m f + (if f m then 1 else 0)
            = (if f m then 1 else 0) + 2 * funbool_to_nat m f from by ring,
          Nat.testBit_add_one, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2),
          show (if f m then 1 else 0) / 2 = 0 from by rcases f m <;> simp, Nat.zero_add,
          ih j (by omega)]
      congr 1; omega

/-- **Finite-width bit-reversal value** — the MSB-first read of the LSB bits of `e`.  This is the
    numeric index an LSB-encoded `n`-bit register lands on under the project's MSB
    `funbool_to_nat`/`basis_vector` convention. -/
def bitReverseVal (n e : Nat) : Nat := funbool_to_nat n (fun j => e.testBit j)

theorem bitReverseVal_lt (n e : Nat) : bitReverseVal n e < 2 ^ n := funbool_to_nat_lt n _

/-- **The honest bit-order bridge.**  `f_to_vec n (fun j => e.testBit j) = |bitReverseVal n e⟩` —
    the LSB-encoded register is the basis vector at the bit-reversed value, explicitly not
    `basis_vector … e`. -/
theorem f_to_vec_lsb_testBit_eq_basis_bitReverse (n e : Nat) :
    f_to_vec n (fun j => e.testBit j) = basis_vector (2 ^ n) (bitReverseVal n e) := rfl

/-- Bit `j` of `bitReverseVal n e` is `e.testBit (n-1-j)`. -/
theorem bitReverseVal_testBit (n e j : Nat) (hj : j < n) :
    (bitReverseVal n e).testBit j = e.testBit (n - 1 - j) := by
  unfold bitReverseVal; rw [funbool_to_nat_testBit n _ j hj]

/-- **`bitReverseVal` is an involution on `[0, 2^n)`** — reversing twice recovers `e`.  This is the
    exact inverse fact needed to translate a bit-reversed control index back to the intended value
    `e`. -/
theorem bitReverseVal_involutive (n e : Nat) (he : e < 2 ^ n) :
    bitReverseVal n (bitReverseVal n e) = e := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [bitReverseVal_testBit n _ i hi, bitReverseVal_testBit n e (n - 1 - i) (by omega)]
    congr 1; omega
  · rw [Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (bitReverseVal_lt n _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega)))]

#verify_clean FormalRV.Framework.funbool_to_nat_testBit
#verify_clean FormalRV.Framework.bitReverseVal_lt
#verify_clean FormalRV.Framework.f_to_vec_lsb_testBit_eq_basis_bitReverse
#verify_clean FormalRV.Framework.bitReverseVal_testBit
#verify_clean FormalRV.Framework.bitReverseVal_involutive

end FormalRV.Framework
