/-
  FormalRV.Shor.Verification.OrderFindingCorrect — vanilla Shor correctness, THROUGH the
  frozen program.

  The headline success bound κ/(log₂N)⁴ is re-established about `programSuccessProb …
  (orderFindingProgram m)` — the frozen, pretty-printable, audited AST — with:
    * NO new axioms (it rides `Shor_correct_parametric_modmult`, whose axioms are the SQIR set),
    * NO re-derivation of the QPE skeleton (the frozen-program anchor
      `programSuccessProb_orderFinding` reduces it to the existing `probability_of_success`),
    * the ancilla pinned to the headline instance `anc = sqir_modmult_rev_anc bits = 3·bits+11`.

  This is the B1.9 strangler adapter at the `f`-family / `ModMulImpl` seam.
-/
import FormalRV.Shor.Backend.Interface
import FormalRV.Shor.VerifiedShor.ShorFromVerifiedModMulFamily

namespace FormalRV.Shor.Verification

open FormalRV.ShorLanguage FormalRV.SQIRPort FormalRV.BQAlgo
open FormalRV.Shor.Program FormalRV.Shor.Backend

/-- The verified-Cuccaro backend: the SQIR-faithful modular-multiplier family
    `f_modmult_circuit_verified_bits`, at the headline ancilla dimension
    `anc = sqir_modmult_rev_anc bits = 3·bits + 11`. -/
noncomputable def verifiedBackend (a ainv N bits : Nat) :
    ShorBackend bits (sqir_modmult_rev_anc bits) :=
  { family := f_modmult_circuit_verified_bits a ainv N bits }

/-- **Vanilla Shor order finding is correct — stated about the FROZEN program.**
    Success ≥ κ/(log₂N)⁴ for `orderFindingProgram m` on the verified backend, derived from the
    existing parametric theorem with no new axioms and no look-alike circuit. -/
theorem orderFindingProgram_correct
    (a ainv r N m bits : Nat)
    (h_basic : BasicSetting a r N m bits)
    (hbits : 1 ≤ bits) (hN2 : 2 ≤ N) (hNb : N ≤ 2 ^ bits) (hN2b : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1)
    (h_wt : ∀ i, i < m →
      uc_well_typed (f_modmult_circuit_verified_bits a ainv N bits i)) :
    programSuccessProb a r N m bits (sqir_modmult_rev_anc bits)
        (verifiedBackend a ainv N bits) (orderFindingProgram m)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 := by
  rw [programSuccessProb_orderFinding]
  exact Shor_correct_parametric_modmult a r N m bits (sqir_modmult_rev_anc bits)
    (f_modmult_circuit_verified_bits a ainv N bits) h_basic
    (f_modmult_circuit_verified_bits_MMI a ainv N bits hbits hN2 hNb hN2b h_inv) h_wt

end FormalRV.Shor.Verification

-- Axiom-cleanliness gate: the frozen-program restatement introduces NO new axioms —
-- it depends on exactly {propext, Classical.choice, Quot.sound} (the SQIR/standard set).
#print axioms FormalRV.Shor.Verification.orderFindingProgram_correct
