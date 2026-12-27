import FormalRV.Verifier.ProofGate

/-!
# Tests of the `#verify_clean` proof gate

The gate accepts a proof that rests on the standard axioms only. It rejects a claim asserted as an axiom,
a theorem proved from that axiom, an unfinished proof, and a proof by `native_decide`.
-/

namespace FormalRVTest.Verifier.ProofGate

theorem clean_example : 1 + 1 = 2 := rfl

#verify_clean clean_example

/-- A claim asserted as an axiom, not proved. -/
axiom unproven_fixture : (2 : Nat) + 2 = 4

/-- A theorem proved from the axiom: the gate reads the axioms under a proof, not only its last step. -/
theorem rests_on_fixture : (2 : Nat) + 2 = 4 ∧ True := ⟨unproven_fixture, trivial⟩

set_option warn.sorry false in
/-- An unfinished proof. -/
theorem unfinished : (2 : Nat) + 2 = 5 := sorry

/-- A proof that trusts the compiler: `native_decide` adds an axiom of its own. -/
theorem by_native_decide : (2 : Nat) + 2 = 4 := by native_decide

#verify_rejects unproven_fixture
#verify_rejects rests_on_fixture
#verify_rejects unfinished
#verify_rejects by_native_decide

/--
error: ✗ verifier rejects `FormalRVTest.Verifier.ProofGate.rests_on_fixture`: it depends on [FormalRVTest.Verifier.ProofGate.unproven_fixture].
A proof may rest only on [propext, Classical.choice, Quot.sound]: no `sorry` and no other axiom.
-/
#guard_msgs in
#verify_clean rests_on_fixture

/-- info: ✓ verifier accepts `FormalRVTest.Verifier.ProofGate.clean_example` (axioms: []) -/
#guard_msgs in
set_option verify_clean.verbose true in
#verify_clean clean_example

end FormalRVTest.Verifier.ProofGate
