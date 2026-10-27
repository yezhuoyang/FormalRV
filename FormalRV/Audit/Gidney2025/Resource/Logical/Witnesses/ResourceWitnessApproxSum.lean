import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessApprox

/-!
# Gidney 2025 control: the prime-indexed sum is not a product

This module proves `gApproxModexp_sum_is_not_a_product`: the two per-prime `clifford` numbers of the
`gApproxModexp` witness differ, so the prime-indexed `Σ` is not `P` copies of one term. It prices two primes
at `W3a = W3b = 8` and is kept in its own module because of the per-process memory cap, like
`ResourceWitness`. No column depends on it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
set_option maxHeartbeats 8000000 in
/-- **THE `Σ` REALLY VARIES WITH `i` — AND THIS IS THE CONTROL `P = 1` COULD NOT BE.**

`cliffOnePrime(i)` reads `pAt(i)` in four places and three `i·primeStride + off…` cube offsets. At
the witness the two primes cost **133578** and **133870** Cliffords (re-measured 2026-10-09):
DIFFERENT numbers. A ledger that had collapsed `Σ i < P . cliffOnePrime(i)` to `P ·
cliffOnePrime(0)` — the single most likely way to get a prime-indexed sum wrong, and the shape
`toffApprox` and `measApprox` genuinely DO have — would give `267156` here and fail.

The `toffoli` and `meas` keys are NOT protected by this: `toffOnePrime` and `measOnePrime` do not
read `i` at all, so for those two keys the collapse is CORRECT and this control says nothing.
That asymmetry is the artifact's, not ours, and it is why the control is stated on `clifford`. -/
theorem gApproxModexp_sum_is_not_a_product :
    (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff = 133578
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff = 133870
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff
      ≠ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
           (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [onePrimeAt_witness_0, onePrimeAt_witness_1, onePrimeCost,
        FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]
      decide

#print axioms gApproxModexp_sum_is_not_a_product


#print axioms gApproxModexp_sum_is_not_a_product

end FormalRV.Audit.Gidney2025.ResourceProof
