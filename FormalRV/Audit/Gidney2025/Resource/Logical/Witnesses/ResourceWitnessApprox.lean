/-
  FormalRV.Audit.Gidney2025.ResourceWitnessApprox — ★★★★★ **§32's NUMERIC CONTROLS, AND A MEASURED
  LIMIT ON WHAT `decide` CAN CHECK IN THIS TREE.**

  ⚠⚠⚠ **`decide` ON A `P = 2` TOTAL DOES NOT FIT UNDER `-M 8000`.  THAT IS A MEASUREMENT, TAKEN
  FIVE TIMES, AND THE FIVE ATTEMPTS ARE WORTH MORE THAN THE THEOREM THEY FAILED TO PROVE:**
    (1) all five §31/§32 controls inside `ResourceProof.lean` → `(kernel) excessive memory
        consumption detected` at three of them;
    (2) all five in ONE separate module → the same words but at `'interpreter'`, i.e. `decide`'s
        ELABORATION, not the kernel replay;
    (3) split two ways, ONE KEY PER THEOREM → still red;
    (4) with the outer `Σ k ∈ range 2` unfolded by `Finset.sum_range_succ` /
        `Finset.sum_range_zero` before `decide` → still red;
    (5) with `onePrimeAt`'s arguments reduced to LITERALS first (`onePrimeAt_witness_0/1` below,
        which is a real improvement — `pAtN k` and `k*8192 + off…` were being re-reduced inside
        every one of ~2300 table indices) and `onePrimeCost` unfolded → **still red.**

    (6) and even the STRUCTURAL decompositions — "the `P = 2` total IS mask + prime 0 + prime 1 +
        tail", `omega` after `Finset.sum_range_succ`, NO evaluation intended — went red too, at all
        three keys, and stayed red after `generalize`-ing the two ground ledgers into opaque atoms.
        ⚠ `omega` NORMALISES GROUND `Nat` SUBTERMS, and a `Cost` projection of a closed ledger is
        one; but making them opaque did not save it either, so the cost is in the `simp only`
        rewrite chain the kernel must replay, not only in `omega`'s arithmetic.

  ★ SO THE `P = 2` TOTALS ARE NOT ASSERTED HERE AT ALL.  What IS here is only what needs no ledger
  evaluation and no rewrite chain over one:
    * `onePrimeAt_witness_0` / `_1` — the two primes' ledgers at LITERAL arguments;
    * `gApproxModexp_witness_rot` — SYMBOLIC, over all widths and both tables, no `decide`.
  `ResourceWitnessApproxSum.lean` holds the control that actually matters: the two per-prime
  `clifford` numbers are DIFFERENT (182813 vs 183105), which is what says the prime-indexed `Σ` is
  not `P` copies of one term.

  ⚠⚠ THE `P = 2` TOTALS AT THE WITNESS WERE **MEASURED BY `#eval`, NOT PROVED**:
  `toff 18363`, `t 128541 = 7·18363`, `meas 27391`, `rot 0`, `cliff 366326`, and the two per-prime
  clifford ledgers `182813` / `183105` with `366326 = 1 + (182813 + 183105) + 407`.  Four of those
  seven ARE proved — `rot` here, and the three clifford ones in `ResourceWitnessApproxSum.lean`.
  **`toff`, `t` and `meas` are MEASUREMENTS, and are labelled as such.**  A number in a docstring
  is not a theorem, and saying otherwise is the exact failure mode this file exists to prevent.

  `lakefile.toml`'s `moreLeanArgs = ["-M", "8000"]` is a deliberate PER-PROCESS cap added after two
  Lean OOM crashes on this machine.  ★ NOTHING HERE IS LOAD-BEARING FOR A COLUMN: every
  `*_column_is_satisfiable` is in `ResourceProof.lean` and does not depend on this file.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-- ★ THE TWO PRIMES' LEDGERS AT LITERAL ARGUMENTS.  ⚠ NOT `rfl`: kernel defeq on a `Cost` whnf's the WHOLE ledger on both sides and blows `-M 8000`.
    `simp only [onePrimeAt]` then `norm_num [pAtN]` touches only the ARGUMENTS, which is the whole point — the
    reductions `pAtN 0 = 35597` and `1 * 8192 + 3072 = 11264` happen ONCE here instead of once per
    table index inside a `decide`.  ★ `onePrimeAt … 0` is also EXACTLY §31's subject term, which is
    what lets `ResourceWitness.lean`'s numbers be spent on this witness. -/
theorem onePrimeAt_witness_0 :
    onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 0
      = onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) := by
  simp only [onePrimeAt]
  norm_num [pAtN]

/-- ⚠ AND THE SECOND PRIME IS A DIFFERENT TERM, NOT A COPY: `44070 44071 8192 11264 10240 12288`
    against `35596 35597 0 3072 2048 4096`.  Six of the eighteen arguments differ. -/
theorem onePrimeAt_witness_1 :
    onePrimeAt 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) 1
      = onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 44070 44071 8192 11264 10240 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) := by
  simp only [onePrimeAt]
  norm_num [pAtN]

/-- ★ `rot = 0` ON EVERY PRIME AND ON THE TAIL.  ⚠ THE VENTS ARE PHASE-ONLY CZs; a non-zero `rot`
    here would mean the vent ledger had leaked into the rotation column.  ★ NO `decide`:
    `approxCost_rot` is symbolic, over ALL widths and BOTH tables — which is strictly more than the
    four totals this file could not check. -/
theorem gApproxModexp_witness_rot :
    (approxCost 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 2048 3072 4096 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).rot = 0 :=
  approxCost_rot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


#print axioms onePrimeAt_witness_0
#print axioms onePrimeAt_witness_1
#print axioms gApproxModexp_witness_rot

end FormalRV.Audit.Gidney2025.ResourceProof
