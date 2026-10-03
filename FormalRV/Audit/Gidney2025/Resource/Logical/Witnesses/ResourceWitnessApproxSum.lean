/-
  FormalRV.Audit.Gidney2025.ResourceWitnessApproxSum — ★★★★★ **THE ONE CONTROL `P = 1` COULD NOT BE, IN A FOURTH
  MODULE FOR THE SAME MEASURED REASON.**

  ⚠⚠ THIS SPLIT IS A MEASUREMENT, NOT A PREFERENCE.  See `ResourceWitness.lean`'s header: all
  five controls in `ResourceProof.lean` failed in the KERNEL, all five in one separate module failed
  in the INTERPRETER, and two modules is where it fits.  These two are the expensive pair — they
  price TWO primes at `W3a = W3b = 8`, roughly double §31's.

  ★ NOTHING HERE IS LOAD-BEARING FOR A COLUMN.  Every `*_column_is_satisfiable` and every
  `*_R_count_parsed_holds` lives in `ResourceProof.lean` and does NOT depend on this file.  These
  are the ANTI-VACUITY controls: what the witness actually prices, whether both table channels are
  load-bearing, and whether the prime-indexed `Σ` really varies with `i`.  Deleting this file would
  leave every column true and every column untested.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessApprox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **THE `Σ` REALLY VARIES WITH `i` — AND THIS IS THE CONTROL `P = 1` COULD NOT BE.**

`cliffOnePrime(i)` reads `pAt(i)` in four places and three `i·primeStride + off…` cube offsets. At
the witness the two primes cost **183963** and **184255** Cliffords (re-measured 2026-09-30):
DIFFERENT numbers. A ledger that had collapsed `Σ i < P . cliffOnePrime(i)` to `P ·
cliffOnePrime(0)` — the single most likely way to get a prime-indexed sum wrong, and the shape
`toffApprox` and `measApprox` genuinely DO have — would give `367926` here and fail.

⚠ The `toffoli` and `meas` keys are NOT protected by this: `toffOnePrime` and `measOnePrime` do not
read `i` at all, so for those two keys the collapse is CORRECT and this control says nothing.
That asymmetry is the artifact's, not ours, and it is why the control is stated on `clifford`. -/
theorem gApproxModexp_sum_is_not_a_product :
    (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0).cliff = 183963
  ∧ (onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1).cliff = 184255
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
