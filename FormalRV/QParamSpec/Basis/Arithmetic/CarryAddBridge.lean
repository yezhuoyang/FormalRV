import FormalRV.QParamSpec.Basis.Arithmetic.CarryTreeBasis
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.SumfbTestBit

/-!
# The (p, g) carry is the ripple-carry adder's carry

This module connects the `Bool` carry `carryAtB` of `CarryTreeBasis` to the ripple-carry adder of
`FormalRV/Arithmetic/`: `maj3B_is_the_adder_carry_step` and `carryAtB_eq_adder_carry` identify the two
recursions, and `testBit_add_eq_carry_xor` reads bit `i` of `u + v` as the XOR of the operand bits and
the carry. It proves no new arithmetic, and keeps the dependency on `FormalRV.Arithmetic` out of
`CarryTreeBasis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisCarryTree

open FormalRV.Arithmetic

/-- `maj3B` is written `z ⊕ ((c ⊕ z)(b ⊕ z))` — the artifact's spelling — and `Adder.carry`'s
step is `(a∧b) ⊕ (b∧c) ⊕ (a∧c)`.  THE SAME FUNCTION, NOT THE SAME TERM, so `rfl` does not close
it; eight cases do.  `CorpusArithGidney.gid_majority_is_the_carry_step` is the identical step for
the `Boolean.majority` spelling — a THIRD way to write it, which is why this is worth naming. -/
theorem maj3B_is_the_adder_carry_step (c b a : Bool) :
    maj3B c b a = xor (xor (a && b) (b && c)) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **THE (p,g) TREE'S CARRY IS THE RIPPLE-CARRY ADDER'S CARRY.** -/
theorem carryAtB_eq_adder_carry (u v : Nat) : ∀ k,
    carryAtB u v k = Adder.carry false k (Nat.testBit u) (Nat.testBit v) := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      show maj3B (carryAtB u v m) (Nat.testBit v m) (Nat.testBit u m) = _
      rw [ih, maj3B_is_the_adder_carry_step]
      rfl

/-- **AND THEREFORE THE SUM BIT IS `testBit (u + v)`.**  `Adder.sumfb_eq_testBit_add` does
the arithmetic; this only re-spells it. -/
theorem testBit_add_eq_carry_xor (u v i : Nat) :
    Nat.testBit (u + v) i
      = xor (xor (carryAtB u v i) (Nat.testBit u i)) (Nat.testBit v i) := by
  rw [carryAtB_eq_adder_carry u v i]
  exact (Adder.sumfb_eq_testBit_add u v i).symm

/-- **THE TOP BIT OF THE SUM IS THE CARRY-OUT**, which is what makes an `n`-bit adder's target
band `n + 1` wires wide.  It needs `u, v < 2^n`: above the operands both bit `n`s vanish and the
xor collapses to the carry alone. -/
theorem testBit_add_top (u v n : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    Nat.testBit (u + v) n = carryAtB u v n := by
  rw [testBit_add_eq_carry_xor u v n, Nat.testBit_lt_two_pow hu, Nat.testBit_lt_two_pow hv]
  simp

/-- **THE CARRY OUT OF A `w`-BIT ADDITION IS ITS OVERFLOW.** -/
theorem carryAtB_iff {u v w : Nat} (hu : u < 2 ^ w) (hv : v < 2 ^ w) :
    carryAtB u v w = decide (2 ^ w ≤ u + v) := by
  rw [← testBit_add_top u v w hu hv]
  by_cases h : 2 ^ w ≤ u + v
  · obtain ⟨r, hr⟩ : ∃ r, u + v = 2 ^ w + r := ⟨u + v - 2 ^ w, by omega⟩
    have hr' : r < 2 ^ w := by omega
    rw [hr, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr']
    simp
  · rw [Nat.testBit_lt_two_pow (by omega), decide_eq_false h]

/-- …and `u + v` really does fit in `n + 1` wires. -/
theorem add_lt_two_pow_succ (u v n : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    u + v < 2 ^ (n + 1) := by
  have : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  omega

/-- ANTI-VACUITY: the bridge COMPUTES, at a carry that crosses three positions.
`0b0111 + 0b0001 = 0b1000`, and bit 3 of the sum is the carry into 3. -/
theorem carryAtB_add_bridge_is_not_vacuous :
    (Nat.testBit (7 + 1) 3 = true ∧ carryAtB 7 1 3 = true)
      ∧ (Nat.testBit (7 + 1) 0 = false ∧ carryAtB 7 1 0 = false) := by
  decide

end FormalRV.QParamSpec.BasisCarryTree
