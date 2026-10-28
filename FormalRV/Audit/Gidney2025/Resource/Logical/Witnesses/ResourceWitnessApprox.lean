import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

/-!
# Gidney 2025 numeric controls for `gApproxModexp`

This module holds the numeric controls of the `gApproxModexp` column (§32) that need no ledger evaluation
and no rewrite chain over one: `onePrimeAt_witness_0` and `onePrimeAt_witness_1`, the two primes' ledgers at
literal arguments, and `gApproxModexp_witness_rot`, symbolic over all widths and both tables.
`ResourceWitnessApproxSum` holds the control that the per-prime `clifford` numbers differ. No column depends
on this module.

## What `decide` cannot check here

The `P = 2` totals at the witness do not fit under the per-process memory cap (`-M 8000`): `decide` fails
both in the kernel and in the interpreter, also with one key per theorem, with the outer sum unfolded, with
the arguments reduced to literals first, and for the structural decompositions with the ground ledgers
generalized. So the `P = 2` totals are not asserted. Measured by `#eval`, not proved, they are `toff 18363`,
`t 128541 = 7·18363`, `meas 27391`, `rot 0`, `cliff 366326`, with per-prime clifford ledgers `182813` and
`183105` and `366326 = 1 + (182813 + 183105) + 407`; of these, `rot` is proved here and the three clifford
numbers in `ResourceWitnessApproxSum`, while `toff`, `t` and `meas` are measurements only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-- THE TWO PRIMES' LEDGERS AT LITERAL ARGUMENTS.  NOT `rfl`: kernel defeq on a `Cost` whnf's the WHOLE ledger on both sides and blows `-M 8000`.
    `simp only [onePrimeAt]` then `norm_num [pAtN]` touches only the ARGUMENTS, which is the whole point — the
    reductions `pAtN 0 = 35597` and `1 * 8192 + 3072 = 11264` happen ONCE here instead of once per
    table index inside a `decide`.  `onePrimeAt … 0` is also EXACTLY §31's subject term, which is
    what lets `ResourceWitness.lean`'s numbers be spent on this witness. -/
theorem onePrimeAt_witness_0 :
    onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0
      = onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) := by
  simp only [onePrimeAt]
  norm_num [pAtN]

/-- AND THE SECOND PRIME IS A DIFFERENT TERM, NOT A COPY: `44070 44071 8192 11264 10240 12288`
    against `35596 35597 0 3072 2048 4096`.  Six of the eighteen arguments differ. -/
theorem onePrimeAt_witness_1 :
    onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1
      = onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 44070 44071 8192 11264 10240 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) := by
  simp only [onePrimeAt]
  norm_num [pAtN]

/-- `rot = 0` ON EVERY PRIME AND ON THE TAIL.  THE VENTS ARE PHASE-ONLY CZs; a non-zero `rot`
    here would mean the vent ledger had leaked into the rotation column.  NO `decide`:
    `approxCost_rot` is symbolic, over ALL widths and BOTH tables — which is strictly more than the
    four totals this file could not check. -/
theorem gApproxModexp_witness_rot :
    (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).rot = 0 :=
  approxCost_rot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


#print axioms onePrimeAt_witness_0
#print axioms onePrimeAt_witness_1
#print axioms gApproxModexp_witness_rot

end FormalRV.Audit.Gidney2025.ResourceProof
