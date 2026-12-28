import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Arithmetic.Cuccaro.CuccaroDecoded

/-!
# Semantic correctness of the Cuccaro n-bit adder

This module states the correctness theorem for the adder `cuccaro_n_bit_adder_full` defined in
`CuccaroAdderDef`. `cuccaro_adder_correct` shows that on the input encoding
`cuccaro_input_F q_start false a b` with `a, b < 2^bits` the target register decodes to
`(a + b) mod 2^bits`, and `cuccaro_adder_correct_full` adds well-typedness on the `2*bits + 1`
qubit budget, preservation of the read register `a` and restoration of the carry-in to 0. The proofs
delegate to the supporting lemmas in `CuccaroDecoded`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Framework.Boolean

/-- **Cuccaro adder — semantic correctness (the headline).**

Running `cuccaro_n_bit_adder_full bits q_start` on the standard input
encoding `cuccaro_input_F q_start false a b` (carry-in 0, target register
= b, read register = a, with `a, b < 2^bits`) leaves the **target register
decoding to `(a + b) mod 2^bits`**.

The companion facts — read register restored to `a`, carry-in restored to
0, and WellTyped on the `2*bits + 1` qubit budget — are bundled in
`cuccaro_adder_correct_full` below. -/
theorem cuccaro_adder_correct (bits q_start a b : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    cuccaro_target_val bits q_start
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b))
      = (a + b) % 2 ^ bits := by
  have := cuccaro_n_bit_adder_full_target_decode_carry bits q_start a b false ha hb
  simpa [Bool.toNat] using! this

/-- **Cuccaro adder — full correctness bundle.** The adder is WellTyped on
the `2*bits + 1` qubit budget, writes `(a+b) % 2^bits` to the target
register, preserves the read register `a`, and restores the carry-in to 0. -/
theorem cuccaro_adder_correct_full (bits q_start a b : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    Gate.WellTyped (q_start + (2 * bits + 1)) (cuccaro_n_bit_adder_full bits q_start)
    ∧ cuccaro_target_val bits q_start
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (cuccaro_input_F q_start false a b)) = (a + b) % 2 ^ bits
    ∧ cuccaro_read_val bits q_start
          (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
            (cuccaro_input_F q_start false a b)) = a
    ∧ Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b) q_start = false :=
  ⟨cuccaro_n_bit_adder_full_wellTyped bits q_start _ (by omega),
   cuccaro_adder_correct bits q_start a b ha hb,
   cuccaro_n_bit_adder_full_read_decode bits q_start a b false ha,
   cuccaro_n_bit_adder_full_carry_in_decode bits q_start a b false⟩

end FormalRV.Arithmetic
