import FormalRV.Verifier.ProofGate
import Mathlib.Data.Nat.ModEq

/-! The nonnegative multiplication guard used by OCaml Gexpr.checked_mul. The three local
measurement products must pass this guard before machine multiplication. This proves the
arithmetic obligation, not the execution of OCaml or its parser. -/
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

/-- On the host's 63-bit OCaml payload, eight checks times these rounds used to wrap to zero. -/
theorem old_parent_width_zero :
    (8 * (1152921504606846976 : Nat)) % 9223372036854775808 = 0 ∧
      0 < 8 * (1152921504606846976 : Nat) := by decide +kernel

/-- Four symbolic parents also overflow even when one parent's width fits. -/
theorem old_reservation_zero :
    (4 * (2305843009213693952 : Nat)) % 9223372036854775808 = 0 ∧
      2305843009213693952 ≤ (4611686018427387903 : Nat) := by decide +kernel

theorem guard_rejects_both :
    ¬ admitted 4611686018427387903 1152921504606846976 8 ∧
    ¬ admitted 4611686018427387903 4 2305843009213693952 := by
  unfold admitted
  decide +kernel

#verify_clean exact_bound
#verify_clean no_wrap
#verify_clean old_parent_width_zero
#verify_clean old_reservation_zero
#verify_clean guard_rejects_both

end FormalRV.Compile.MachineResourceProduct
