import FormalRV.Verifier.ProofGate
import Mathlib.Data.Nat.ModEq

/-!
# Overflow guard for machine resource products

This module states the nonnegative multiplication guard used by the OCaml Gexpr.checked_mul as the
predicate `admitted`; the three local measurement products must pass it before machine
multiplication. `exact_bound` proves that an admitted product stays within the limit, and `no_wrap`
that its machine-word residue is the natural product. `parent_width_wraps_to_zero` and
`reservation_wraps_to_zero` give products that wrap to zero on the host's 63-bit OCaml payload, and
`guard_rejects_both` shows the guard rejects them. The module proves the arithmetic obligation, not
the execution of OCaml or its parser.
-/

namespace FormalRV.Compile.MachineResourceProduct

def admitted (limit x y : Nat) : Prop := x ≤ limit ∧ y ≤ limit ∧ (y = 0 ∨ x ≤ limit / y)

theorem exact_bound (accepted : admitted limit x y) : x * y ≤ limit := by
  rcases accepted.2.2 with zero | bound
  · simp [zero]
  · exact (Nat.mul_le_mul_right y bound).trans (Nat.div_mul_le_self limit y)

/-- Under the actual guard, a machine-word residue is the natural product. -/
theorem no_wrap (accepted : admitted limit x y) (word : limit < modulus) :
    (x * y) % modulus = x * y :=
  Nat.mod_eq_of_lt ((exact_bound accepted).trans_lt word)

/-- On the host's 63-bit OCaml payload, eight checks times these rounds wrap to zero. -/
theorem parent_width_wraps_to_zero :
    (8 * (1152921504606846976 : Nat)) % 9223372036854775808 = 0 ∧
      0 < 8 * (1152921504606846976 : Nat) := by decide +kernel

/-- Four symbolic parents also overflow even when one parent's width fits. -/
theorem reservation_wraps_to_zero :
    (4 * (2305843009213693952 : Nat)) % 9223372036854775808 = 0 ∧
      2305843009213693952 ≤ (4611686018427387903 : Nat) := by decide +kernel

theorem guard_rejects_both :
    ¬ admitted 4611686018427387903 1152921504606846976 8 ∧
    ¬ admitted 4611686018427387903 4 2305843009213693952 := by
  unfold admitted
  decide +kernel

#verify_clean exact_bound
#verify_clean no_wrap
#verify_clean parent_width_wraps_to_zero
#verify_clean reservation_wraps_to_zero
#verify_clean guard_rejects_both

end FormalRV.Compile.MachineResourceProduct
