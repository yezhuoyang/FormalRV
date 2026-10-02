# Fourth-loop caller admission

The repaired source and final proof passed **`Audit.Hoare`: 4,579 jobs, exit 0**
(`loop4-admission-final-aggregate-2.log`). All 19 clean-proof checks and five
dependency gates pass. All 37 affected source readers were freshly rebuilt, and
all 1,155 frozen local Lean/source inputs match. The checked parser survey is
unchanged. The complete evidence is `loop4-admission-validation-status.json`
and `FullChainValidation.json`; earlier draft failures remain in their logs.
The preceding verified checkpoint is
[third-loop caller storage](Loop3CallerStorage_2026_09_10.md).

## Source repairs

The canonical `Gidney2025.prog` is the proof target. Changes are confined to
`requires` in the existing `gLoop4` and `gLoop4Step` rows.

- Both rows now put the accumulator before the residue region, with complete
  accumulator and residue spacing. The former `resBase ≤ accBase` contradicts
  the actual parent requirement `accBase + 3*(f+2) ≤ resBase`.
- The loop row no longer demands `P*W4*(Mtrunc(...) - 1) < trunc`. Its own
  accumulator reserve already budgets all windows of this single prime.
  The global prime budget remains in the enclosing arithmetic specifications.
- A step now demands `acc + (Mtrunc(...) - 1) < trunc`, instead of charging
  all `W4` windows again. The existing source-lookup theorem bounds each
  increment by 730294; a prefix of `j` windows costs at most `j*730294`.
- The step explicitly requires `trunc ≤ 2^f`. The loop already required it.
- The loop explicitly bounds the lookup workspace below `top` and the local
  record allocation above `top`, so it can supply the existing step guards.

These are specification-admission repairs. They do not prove a defect in the
paper's mathematical algorithm. Circuit bodies, source quantum assertions and
resource columns are unchanged by this checkpoint.

## Proof path

`HoareLoop4Admission` relates the complete parsed guards to numeric conditions,
derives the loop guard from `gOnePrime`, and derives each step guard from the
loop's reserve and running-prefix bound. `step_requires_of_primes` composes the
existing `gPrimes` admission with both new boundaries. Its accumulator is the
existing evaluator applied to the lookup sum extracted from the actual `gLoop4`
ensures; the bridge is used by the caller theorem, not merely checked separately.
Source call expressions, callee formal parameters and evaluated offsets are
pinned to the parsed gadgets. The existing
prime-record prefix proof is generalized to include the fourth allocation; the
old three-call theorem becomes a consequence of it, avoiding a duplicate proof.
Two unused budget lemmas from the initial draft were removed after the actual
source-sum path was established.

`guards_have_witness` proves the complete loop guard and every step guard for
nine windows at `w4=2, f=24, ell=16, trunc=14000000`, with disjoint register
regions and record intervals. It is a scalar-guard witness; no semantic table
construction or quantum execution is claimed.

Two certified regressions explain the repair. `former_layout_impossible` proves
the previous child register ordering contradicts the parent. The other regression
shows that the old full-budget step condition need not survive one bounded
increment. It does not assert that a specific source lookup reaches that maximum.

This result establishes guard admission; it is not a gadget implementation or application of
its quantum `Block`. It does not assume a state handoff, but neither does a
scalar running-sum inequality establish that handoff.

## Further review findings

1. The fourth-loop quantum assertions still lack several premises needed by its
   implementation: accumulator work rails, the modular-fixup flag, fresh record
   slots, and real lookup/phase table equations. The existing resource examples
   supply none of these semantic guarantees.
2. The source copies every fourth-loop window at full width, including the last
   window. `ell+1 ≤ W4*w4` alone does not constrain how many additional residue
   cells it reads. The current standalone assertion describes only `ell+1`
   residue data bits. The proof must establish zero extension and bounds for
   every copied cell, or repair the actual copy to clip its last window.
   Changing only register order does not solve this separate issue.
3. `Resource/Loop3.lean` calls `gLoop4Step_column_is_satisfiable` an example
   inside its own requires, but its type is `SpecCost`, which checks resource
   equality without requiring the guard. Its displayed context uses overlapping
   bases and a truncation value larger than the stated accumulator width.
   `Resource/Tail.lean` has an analogous resource-only fourth-loop example.
   These declarations are not evidence that the quantum row is satisfiable.
4. The earlier caller report documented potential third/fourth lookup table
   overlap at address 4112. Consistency of actual table coefficients remains
   unproved. This guard repair does not construct those tables.
5. Actual enclosing command lowering and coherent data/measurement correlations
   remain distinct from argument evaluation and guard admission. The final
   Gidney outcome cannot be reported proved from these admission results.

Missing source rows remain Gidney2025 5, CainXu2026 22, GE2021 0; the current
checkpoint adds no source rows or standalone gadget implementations.

## Validation and ownership

The first source-refresh aggregate found arithmetic-cast errors in the draft
record-prefix refactor. A later target check caught the remaining width cast
and finite witness proof errors. They are repaired; the final aggregate contains
none of those failures. The first successful aggregate was followed by one
cleanup: removing the unused budget lemmas and making the caller consume the
source-sum evaluation bridge. The final aggregate rechecked that exact version.

The source hash is
`8589EB0D7253CE9E4DF2DA31D3F1BB2B6586978095BDF4AAACCBEF0F947A5B30`.
`loop4-admission-source-preservation.json` verifies that reversing only the two
recorded requires edits recovers every previous source byte. The input manifest
covers the local Lean dependency closure of `Audit.Hoare` and the five canonical
paper source files, not unrelated compiler/QPPM work. Four temporary diagnostic
Lean files were removed; their check logs remain available.
