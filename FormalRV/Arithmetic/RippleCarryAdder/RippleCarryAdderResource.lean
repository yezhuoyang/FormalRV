import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderForwardAndCost
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderCorrectness

/-!
# Resource theorems for the Gidney ripple-carry adder

This module states the resource theorems of the Gidney adder as thin wrappers over the supporting
proofs. `gidney_adder_tcount` gives the T-count `14 * (n + 2)` of the gate-explicit no-measurement
adder (one forward and one reverse Toffoli per bit at 7 T each), and
`gidney_adder_tcount_vs_measurement` shows it is twice the measurement-uncomputation figure of
qianxu Eq. E3. `gidney_adder_RSA2048_tcount` gives 462 T at the RSA-2048 adder size `q_A = 33`,
matching `gidney_adder_RSA2048_T_count_verified`. The patched adder's qubit budget, well-typedness
on `adder_n_qubits bits = 3 * bits + 2` qubits, is
`gidney_adder_full_faithful_no_measurement_patched_wellTyped`. `gidney_adder_verified` states sum
correctness, read preservation and the T-count for the same circuit `gidney_adder (n + 2)`; semantic
correctness is in `RippleCarryAdderCorrectness`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.PaperClaims

/-! ## T-count -/

/-- **Gidney adder — T-count (the headline).** The full gate-explicit
no-measurement n-bit adder uses exactly `14·n` T-gates (`n` forward + `n`
reverse Toffolis at 7 T each; the final-CX cascade is T-free). -/
theorem gidney_adder_tcount (n : Nat) :
    tcount (gidney_adder (n + 2)) = 14 * (n + 2) := by
  unfold gidney_adder
  exact tcount_gidney_adder_full_faithful_no_measurement n

/-- **The unitary adder against measurement-based uncomputation.** The T-count `14·n` of the adder
without measurement is twice the formula `7·n` for Gidney's measurement-based uncomputation (qianxu
Eq. E3). The right side is a formula, not the count of a circuit; `MeasuredAdder` defines a measured
adder and proves its Toffoli count. -/
theorem gidney_adder_tcount_vs_measurement (n : Nat) :
    tcount (gidney_adder (n + 2))
      = 2 * gidney_adder_full_with_measurement_uncompute_tcount (n + 2) := by
  unfold gidney_adder
  exact gidney_adder_full_faithful_no_measurement_vs_measurement_factor n

/-! ## RSA-2048 instantiation -/

/-- **RSA-2048 adder T-count = 462.** At the maximum adder size in the
RSA-2048 Shor circuit (`q_A = 33`, qianxu p. 22), the gate-explicit adder has
T-count `14·33 = 462`, matching the verified paper-claim anchor
`gidney_adder_RSA2048_T_count_verified`. -/
theorem gidney_adder_RSA2048_tcount :
    tcount (gidney_adder qianxu_q_A_RSA2048) = gidney_adder_RSA2048_T_count_verified := by
  unfold gidney_adder qianxu_q_A_RSA2048 gidney_adder_RSA2048_T_count_verified
  exact tcount_gidney_adder_full_faithful_no_measurement 31

/-! ## Resource after correctness -/

/-- **Gidney adder — verified-with-resource (resource after correctness).**

The single object `gidney_adder (n+2)` is simultaneously:
  1. sum-correct — `target_i = (a+b).testBit i` for all `i < n+2`;
  2. read-preserving — `read_i = a.testBit i` for all `i < n+2`;
  3. `14·(n+2)` T-gates.

The resource bound is stated about *exactly* the circuit the correctness
theorem verifies, so "resource" is established only after "correctness". (For
clean carries + WellTyped, use the patched bundle `gidney_adder_correct_full`.) -/
theorem gidney_adder_verified (n a b : Nat)
    (ha : a < 2 ^ (n + 2)) (hb : b < 2 ^ (n + 2)) :
    (∀ i, i < n + 2 →
        Gate.applyNat (gidney_adder (n + 2)) (adder_input_F (n + 2) a b) (target_idx i)
          = adder_sum_bit_classical a b i)
    ∧ (∀ i, i < n + 2 →
        Gate.applyNat (gidney_adder (n + 2)) (adder_input_F (n + 2) a b) (read_idx i)
          = a.testBit i)
    ∧ tcount (gidney_adder (n + 2)) = 14 * (n + 2) :=
  ⟨gidney_adder_correct (n + 2) a b (by omega) ha hb,
   gidney_adder_read_preserved (n + 2) a b (by omega) ha hb,
   gidney_adder_tcount n⟩

end FormalRV.Arithmetic
