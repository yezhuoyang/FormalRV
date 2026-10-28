/-!
# Boolean helpers for arithmetic correctness proofs

This module names the small Boolean operations that the arithmetic correctness proofs use, so each proof can
refer to a named function instead of an inlined expression. It defines `majority`, true iff at least two of its
three inputs are true (the carry-out of a full adder), and proves `majority_eq_cuccaro_form`, the identity
`majority a b c = c ⊕ ((a ⊕ c) ∧ (b ⊕ c))` that makes the Cuccaro MAJ gate implementable as 2 CX + 1 CCX. It
also proves `parity_succ`: adding one flips the parity bit.
-/

namespace FormalRV.Framework.Boolean

/-- Majority of three Boolean values: true iff at least two are true.
    Equivalently: the carry-out of a full adder. -/
def majority (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- Smoke checks: all 8 cases. -/
example : majority false false false = false := by decide
example : majority true  false false = false := by decide
example : majority false true  false = false := by decide
example : majority false false true  = false := by decide
example : majority true  true  false = true  := by decide
example : majority true  false true  = true  := by decide
example : majority false true  true  = true  := by decide
example : majority true  true  true  = true  := by decide

/-- The Cuccaro MAJ gate replaces qubit `c` with the majority of
    its three inputs. Algebraically:
      majority(a,b,c) = c ⊕ ((a ⊕ c) ∧ (b ⊕ c))
    This is what makes MAJ implementable as 2 CX + 1 CCX. -/
theorem majority_eq_cuccaro_form (a b c : Bool) :
    majority a b c = (xor c ((xor a c) && (xor b c))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Adding one flips the parity bit. -/
theorem parity_succ (k : Nat) : decide ((k + 1) % 2 = 1) = ! decide (k % 2 = 1) := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h1, hk]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h1, hk]

end FormalRV.Framework.Boolean
