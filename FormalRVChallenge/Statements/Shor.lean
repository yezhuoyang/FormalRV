import FormalRV.Shor.PostQFT.PostQFTCompletion
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem
import FormalRV.Shor.EkeraHastad.Normalization
import FormalRV.Shor.DiscreteLog.TwoRegister

/-!
# Shor mathematics: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Shor.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Shor`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Shor

section

open FormalRV.SQIRPort
open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-- **`Shor_correct_var`** (Coq: `Shor.v:1193`), from the proved
`QPE_MMI_correct` theorem. -/
theorem Shor_correct_var
    (a r N m n anc : Nat) (u : Nat → FormalRV.SQIRPort.BaseUCom (n + anc))
    (h_basic : BasicSetting a r N m n)
    (h_modmul : ModMulImpl a N n anc u)
    (h_wt : ∀ i, i < m → uc_well_typed (u i)) :
    probability_of_success a r N m n anc u ≥ κ / (Nat.log2 N : ℝ)^4 := sorry

end

section

open FormalRV.Arithmetic
open FormalRV.Framework
open FormalRV.Framework.Gate

/-- **Verified Shor's algorithm correctness theorem (the oracle
discharged).**  Alias for `Shor_correct_with_sqir_verified_modmult_canonical_bits`
under a name that signals its axiom-free status. -/
theorem Shor_correct_verified_no_modmult_axioms
    (a r N m ainv : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m (Nat.log2 (2*N) + 1))
    (h_inv : a * ainv % N = 1) :
    FormalRV.SQIRPort.probability_of_success a r N m (Nat.log2 (2*N) + 1)
      (sqir_modmult_rev_anc (Nat.log2 (2*N) + 1))
      (f_modmult_circuit_verified_bits a ainv N (Nat.log2 (2*N) + 1))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ)^4 := sorry

end

section

open FormalRV.Shor.EkeraHastad.Normalization FormalRV.Shor.EkeraHastad FormalRV.Shor
open scoped BigOperators
open Classical
open FormalRV.CFS.EkeraLemma7 (ehE ehBe)
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.Shor.EkeraHastad.ModularFourier (phase_eq_phase_bmod)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail eh_unrecoverable_le)

/-- **The recoverable event's ideal mass.** Under the hypotheses of
`Recover.eh_unrecoverable_le`, the Ekerå–Håstad distribution gives the recoverable event mass at
least `1 − ehTail ℓ m A r₀`. -/
theorem recoverable_mass_ge (ℓ m d A r₀ : ℕ) (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀)
    (hr : r₀ ≤ 2 ^ m) (hd : d < 2 ^ m) :
    1 - ehTail ℓ m A r₀ ≤
      ∑ j ∈ Finset.range (2 ^ (ℓ + m)), ∑ k ∈ Finset.range (2 ^ ℓ),
        if Recoverable ℓ m d A r₀ j k then ehProb ℓ m d j k else 0 := sorry

end

section

open FormalRV.Shor.DiscreteLog FormalRV.Shor
open FormalRV.Framework
open scoped BigOperators

/-- **Mosca's bound.**  A good pair is read with probability at least `((r − 1)/r)·(8/π²)²`. -/
theorem dlog_good_prob (r d n1 n2 : ℕ) (hr : 0 < r) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) :
    ((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2 ≤
      ∑ y ∈ goodSet r d n1 n2, dlogProb r d n1 n2 y.1 y.2 := sorry

end

end FormalRV.Headline.Shor
