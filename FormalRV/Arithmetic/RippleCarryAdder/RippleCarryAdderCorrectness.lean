import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderPropagationReverse
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderUncomputeCascade

/-!
# Semantic correctness of the Gidney ripple-carry adder

This module states the semantic-correctness theorems of the Gidney ripple-carry adder, with proofs in
the supporting modules. For the base adder `gidney_adder n` on `adder_input_F n a b`,
`gidney_adder_correct` shows that the target register holds the sum bits `(a + b).testBit i` and
`gidney_adder_read_preserved` that the read register still holds `a`; its carries are left dirty. For the
carry-clearing patched adder, `gidney_adder_correct_full` (in `UncomputeCascade.WellTypedBackbone`, the
primitive the modular-adder layer calls) bundles well-typedness on `adder_n_qubits bits` qubits, the
target decoding to `(a + b) % 2 ^ bits`, the preserved read register and the cleared carry register.
Resource counts are in `RippleCarryAdderResource`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## The base adder `gidney_adder` -/

/-- **Gidney adder — semantic correctness (the headline).**

Running `gidney_adder n` (the canonical no-measurement faithful adder) on the
standard input encoding `adder_input_F n a b` (read register = `a`, target
register = `b`, carries 0, with `a, b < 2^n` and `1 < n`) leaves the **target
register holding the sum bits** `(a + b).testBit i` for every `i < n`.

The read register is restored to `a` (`gidney_adder_read_preserved`). The carry
register is **left dirty** in this base adder — use the patched adder
(`gidney_adder_correct_full`) when clean carries are required. -/
theorem gidney_adder_correct (n a b : Nat)
    (hn : 1 < n) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∀ i, i < n →
      Gate.applyNat (gidney_adder n) (adder_input_F n a b) (target_idx i)
        = adder_sum_bit_classical a b i := by
  unfold gidney_adder
  exact gidney_adder_full_faithful_no_measurement_target_correct n a b hn ha hb

/-- **Gidney adder — read register preserved.** `gidney_adder n` leaves the
read register holding `a` (bit `i` = `a.testBit i`) for every `i < n`. -/
theorem gidney_adder_read_preserved (n a b : Nat)
    (hn : 1 < n) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∀ i, i < n →
      Gate.applyNat (gidney_adder n) (adder_input_F n a b) (read_idx i)
        = a.testBit i := by
  unfold gidney_adder
  exact gidney_adder_full_faithful_no_measurement_read_correct n a b hn ha hb

end FormalRV.Arithmetic
