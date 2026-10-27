/-
  FormalRV.QParamSpec.Basis.CarryAddBridge — `CarryTreeBasis`'s carry IS the ripple-carry adder's — and therefore IS addition

⚠⚠ **THIS FILE PROVES NO ARITHMETIC.**  `Adder.carry` / `Adder.sumfb` and the bridge
`Adder.sumfb_eq_testBit_add` have been on the `FormalRV/Arithmetic/` rail for a long time, and
`Audit/Vanilla/Proof.lean`'s `carryAtN_eq_adder_carry` is the same reconciliation for the **Nat**
spelling of the same recursion.  All that is missing is the `Bool` spelling — which is the one a
`BasisFn` row speaks, because a wire holds a `Bool` — so this file is TWO inductions and an
eight-case `decide`, and then `Nat.testBit (u + v)`.

★ WHY A SEPARATE FILE.  The bridge is the only thing in the `Corpus` carry lane that needs
`FormalRV.Arithmetic`, and `CarryTreeBasis` is imported by every QCLA row.  Keeping the dependency
here means a row that only needs the (p,g) monoid does not pull the adder in.

⚠ THE DUPLICATION IS REAL AND IS NAMED: `BasisCarryTree.carryAtB` (Bool) and
`Audit/Vanilla/Proof.lean`'s `carryAtN` (Nat) are the same recursion twice, and `Boolean.majority` is a third
spelling of its step.  AFTER THIS FILE THEY ALL MEET AT `Adder.carry` — `carryAtN` through
`CorpusArithGidney.carryAtN_eq_adder_carry`, `carryAtB` through `carryAtB_eq_adder_carry` below.
★ A FOURTH SPELLING SHOULD BE A BRIDGE TO `Adder.carry`, NOT A NEW DEFINITION.
-/
import FormalRV.QParamSpec.Basis.Arithmetic.CarryTreeBasis
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.SumfbTestBit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisCarryTree

open FormalRV.BQAlgo

/-- ⚠ `maj3B` is written `z ⊕ ((c ⊕ z)(b ⊕ z))` — the artifact's spelling — and `Adder.carry`'s
step is `(a∧b) ⊕ (b∧c) ⊕ (a∧c)`.  THE SAME FUNCTION, NOT THE SAME TERM, so `rfl` does not close
it; eight cases do.  `CorpusArithGidney.gid_majority_is_the_carry_step` is the identical step for
the `Boolean.majority` spelling — a THIRD way to write it, which is why this is worth naming. -/
theorem maj3B_is_the_adder_carry_step (c b a : Bool) :
    maj3B c b a = xor (xor (a && b) (b && c)) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- ★★★★★★ **THE (p,g) TREE'S CARRY IS THE RIPPLE-CARRY ADDER'S CARRY.** -/
theorem carryAtB_eq_adder_carry (u v : Nat) : ∀ k,
    carryAtB u v k = Adder.carry false k (Nat.testBit u) (Nat.testBit v) := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      show maj3B (carryAtB u v m) (Nat.testBit v m) (Nat.testBit u m) = _
      rw [ih, maj3B_is_the_adder_carry_step]
      rfl

/-- ★★★★★★ **AND THEREFORE THE SUM BIT IS `testBit (u + v)`.**  `Adder.sumfb_eq_testBit_add` does
the arithmetic; this only re-spells it. -/
theorem testBit_add_eq_carry_xor (u v i : Nat) :
    Nat.testBit (u + v) i
      = xor (xor (carryAtB u v i) (Nat.testBit u i)) (Nat.testBit v i) := by
  rw [carryAtB_eq_adder_carry u v i]
  exact (Adder.sumfb_eq_testBit_add u v i).symm

/-- ★ **THE TOP BIT OF THE SUM IS THE CARRY-OUT**, which is what makes an `n`-bit adder's target
band `n + 1` wires wide.  ⚠ It needs `u, v < 2^n`: above the operands both bit `n`s vanish and the
xor collapses to the carry alone. -/
theorem testBit_add_top (u v n : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    Nat.testBit (u + v) n = carryAtB u v n := by
  rw [testBit_add_eq_carry_xor u v n, Nat.testBit_lt_two_pow hu, Nat.testBit_lt_two_pow hv]
  simp

/-- ★ …and `u + v` really does fit in `n + 1` wires. -/
theorem add_lt_two_pow_succ (u v n : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) :
    u + v < 2 ^ (n + 1) := by
  have : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  omega

/-- ⚠⚠ ANTI-VACUITY: the bridge COMPUTES, at a carry that crosses three positions.
`0b0111 + 0b0001 = 0b1000`, and bit 3 of the sum is the carry into 3. -/
theorem carryAtB_add_bridge_is_not_vacuous :
    (Nat.testBit (7 + 1) 3 = true ∧ carryAtB 7 1 3 = true)
      ∧ (Nat.testBit (7 + 1) 0 = false ∧ carryAtB 7 1 0 = false) := by
  decide

end FormalRV.QParamSpec.BasisCarryTree
