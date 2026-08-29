/-
  FormalRV.Audit.Gidney2025.GoldenCriterion —
  ★★★★★★★ **THE SUCCESS PROBABILITY OF FACTORING `N`, FOR A MODEXP BUILT ON GIDNEY'S ADDER.**

  The criterion this lane should be judged against is not a row count: it is whether the paper's
  circuit is shown to FACTOR `N` with a proved probability.  This file states that theorem for the
  half of Gidney's construction the tree already reaches, and says exactly which half that is.

  ## §0 WHAT IS PROVED HERE

      gidney_adder_modexp_factors_N :
        factoringSuccessProb a N m multBits (adder_n_qubits (bits+1) + 1)
            (our_modmult_family bits N a ainv multBits)
          ≥ κ / (log₂ N)^4
        ∧ ∃ d, d ∣ N ∧ 1 < d ∧ d < N

  — the probability that the algorithm outputs a NONTRIVIAL FACTOR of `N`, not merely the order.

  ★★ AND THE ARITHMETIC IS GIDNEY'S.  Chase the definition:

      our_modmult_family → modMultInPlaceShor → modMultInPlace → modMultConstGate → …
        → addConstGate  =  prepareConstRead ; **gidney_adder_full_faithful_no_measurement_patched**
                           ; prepareConstRead

  So the oracle QPE consumes is built from Gidney's adder, and the bound above is a statement about
  THAT circuit.  Nothing here is axiomatised: every input is `#print axioms`-clean.

  ## §V ⚠⚠⚠ WHAT IS **NOT** PROVED — the three gaps, named so no one over-reads §0

  1. **THE MEASUREMENT-BASED AND-UNCOMPUTE — Gidney's actual saving — IS NOT IN THIS THEOREM.**
     `MultiplyCircuitProperty` is stated for a `BaseUCom`, and the adder above is the
     `no_measurement` variant.  The measured circuit is a CHANNEL.
     ⚠ AND THE `MxLC` LEDGERS IN THIS LANE DO NOT CLOSE THAT GAP AS THEY STAND: `MxLC dim base k C F`
     says `c_eval C (pureOf f) = bandMix … (F f)` — a statement about BASIS states.  `c_eval` is
     linear in the density matrix, but `pureOf (Σ αₓ|x⟩)` is NOT a sum of `pureOf`s, so the basis
     ledger does not imply the action on a SUPERPOSITION, which is what QPE feeds it.  Coherence is
     a separate obligation (`Audit/Gidney2025/Modexp/Loop4Coh/`, `unaryQROMSegCoh` are the shapes).
  2. **THE WINDOWED / LOOKUP OPTIMISATIONS ARE NOT IN IT** — `lookupPP`, `gLoop1`…`gLoop4` are the
     `.prog`'s own structure and none of them feeds this theorem.
  3. **THE EKERÅ–HÅSTAD SHORT-DLOG VARIANT IS NOT IN IT.**  This is VANILLA order-finding plus
     continued fractions; EH is a qubit-COUNT optimisation whose success analysis rests on a
     heuristic ("Assumption 1") that is not a theorem here.  `70_Gidney2025.prog`'s own `outcomes`
     line is the EH claim (`Pr[ehGoodPair(…)] ≥ 1/8`), and it is NOT what is proved below.

  ⇒ READ §0 AS: *Gidney's modular arithmetic, run in the vanilla order-finding wrapper, factors `N`
  with the proved probability.*  Not as: *the paper's circuit is verified.*

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.ModExp.ModExpCorrectness
import FormalRV.NumberTheory.ShorFactoringEndToEnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.GoldenCriterion

open FormalRV.BQAlgo
open FormalRV.SQIRPort
open FormalRV.NumberTheory.ShorFactoring

/-- ★★★★★★★ **GIDNEY'S ADDER, IN THE ORDER-FINDING WRAPPER, FACTORS `N`.**

For a GOOD base `a` (even order, `a^(r/2) ≢ −1`), the algorithm whose modular-multiplication
oracle is `our_modmult_family` — built from `gidney_adder_full_faithful_no_measurement_patched` —
outputs a nontrivial factor of `N` with probability at least `κ / (log₂ N)^4`.

⚠ SCOPE: the UNMEASURED adder, vanilla order-finding.  See §V of this file's header for the three
things this does NOT say. -/
theorem gidney_adder_modexp_factors_N
    (bits N a ainv multBits m r : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits)
    (h_multBits_le : multBits ≤ bits + 1) (h_multBits_pos : 0 < multBits)
    (h_N_le_pow_multBits : N ≤ 2 ^ multBits)
    (h_inv_pow : ∀ i, (a ^ (2 ^ i) % N) * (ainv ^ (2 ^ i) % N) % N = 1)
    (h_pow_a_pos : ∀ i, 0 < a ^ (2 ^ i) % N)
    (h_pow_ainv_pos : ∀ i, 0 < ainv ^ (2 ^ i) % N)
    (h_const_pos_a_iter : ∀ i j, j < multBits → 0 < (a ^ (2 ^ i) % N * 2 ^ j) % N)
    (h_const_pos_inv_iter :
      ∀ i j, j < multBits → 0 < ((N - ainv ^ (2 ^ i) % N) % N * 2 ^ j) % N)
    (h_setting : BasicSettingRelaxed a r N m multBits)
    (hN1 : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProb a N m multBits (adder_n_qubits (bits + 1) + 1)
        (our_modmult_family bits N a ainv multBits)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_good_base h_setting
    (our_modmult_family_ModMulImpl bits N a ainv multBits hbits hN_pos hN
      h_multBits_le h_multBits_pos h_N_le_pow_multBits
      h_inv_pow h_pow_a_pos h_pow_ainv_pos h_const_pos_a_iter h_const_pos_inv_iter)
    (fun i _ => our_modmult_family_uc_well_typed bits N a ainv multBits
      hbits h_multBits_le h_multBits_pos i)
    hN1 hr_even hgood

end FormalRV.Audit.Gidney2025.GoldenCriterion
