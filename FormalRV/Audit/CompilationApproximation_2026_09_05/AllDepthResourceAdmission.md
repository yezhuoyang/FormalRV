# All-depth allocation and resource admission for the actual Lookup target

The saved `Examples/Lookup/Lookup.qppm` gadget `unaryQROMSegCoh` now has
constructed allocation, public/private record SSA, and ancilla preparation SSA proofs
at every natural recursion depth. Explicit parameter inequalities admit the record
capacity and ancilla preparation addresses. This removes resource premises needed by
the recursive compiler proof; it does not yet establish its all-depth quantum certificate
or a whole-program Examples/Shor target specification.

## Actual artifacts and quantified scope

The proofs use the independently parsed saved target and the existing production scoper
and allocator. `QromAllDepthRecords.constructed` constructs a certificate containing both
an equation for `ClosedProductionCompile.stage` and an equation for `allocCircAt` on that
stage's actual output. `Certificate.fresh` connects this circuit to `toCircFresh`.
Allocation success and the resource conclusions are proved, rather than assumed.

The theorem is universal over natural recursion depth `d`, closed parameter expressions,
and arbitrary table arrays. Let `W` be the value of the closed width argument. A sufficient
scoper fuel bound remains `95*d + 512`; this is interpreter fuel, not a physical resource.
The result includes `d = 0` and `W = 0`. It does not assert a successful scoping run with
an unresolved recursive depth. The parametric source and target files are unchanged.

The actual reservations, starting with zero local allocation counters, are:

| Resource | Reserved interval or width |
| --- | --- |
| Public classical writes | Within `[cb, cb + (2^d - 1))`, with no duplicates |
| Ancilla preparations | Within `[0, A)`, with no duplicates |
| Private records | Within `[mBase, mBase + R)`, with no duplicates |
| Ancilla reservation `A` | `3*W*2^d + 39*(2^d - 1)` |
| Private record reservation `R` | `9*W*2^d + 117*(2^d - 1) = 3*A` |

These are reservation bounds, including space reserved for measured conditional bodies.
The record width includes preparation-reset records; counting only the printed
measurement width would omit those records. Public `cb` is an explicit caller placement,
while the fresh allocator's private and ancilla counters start at zero. Data qubits are
not included in the ancilla preparation SSA claim.

## Admission from explicit arithmetic

`QromAllDepthRecords.Certificate.admitted` proves that every classical record written by
the actual allocated circuit is distinct and below `recordCapacity`, assuming a closed
private record base and the explicit inequalities

```
cb + (2^d - 1) <= mBase
mBase + R <= recordCapacity.
```

The first inequality separates public and private outputs. Private SSA follows from the
existing generic allocator theorem after proving its layout checks for this actual
recursive target. No expanded-circuit uniqueness proof is requested from a caller.

`QromAllDepthAncillas.admitted` proves distinct preparation reservations and bounds every
translated preparation address below `ancillaLimit`, assuming

```
ancBase + A <= ancillaLimit.
```

This is an ancilla preparation bound, not admission of every quantum operand or a proof
that an existing saved source precondition implies the displayed capacity inequalities.

## Reusable local encapsulation

Four generic modules provide the reusable steps:

- `ClosedScopeContinuation.shape` reconstructs the actual output of a scoped prefix
  followed by a continuation, preserving the returned counters and maps.
- `RecordAllocationCapsule` packages actual allocator success, a closed reset-inclusive
  width and checked record layout. Its sequence, conditional and continuation rules
  compose local capsules; its loop rule covers the saved forward leaf loop.
- `ScopedContinuationWrites.plug_writes` composes exact write lists across that same
  continuation structure.
- `ClosedStageRealization.Stage.realized` turns a production-stage receipt into an
  equation for the actual stage function.

The saved recursive node is cut at its two recursive calls. Kernel checks establish the
intervening blocks' private widths `63`, `9`, and `45`, and ancilla preparation counts
`21`, `3`, and `15`. The leaf contributes `9` private records and `3` ancilla preparations
per loop position. `QromTargetOutput` checks the common actual output reconstruction,
which the allocation, public-write and ancilla-write proofs reuse.

The public-write proof checks that the high child starts at `cb`, the low child starts
at `cb + (2^d - 1)`, and the parent writes after both child intervals. The ancilla proof
threads the actual returned counters across the same child calls. Natural-number
induction then derives all-depth results from these checked local blocks. The proof
adds no axioms, `sorry`, alternative target program, or assumed parent SSA conclusion.

## Remaining compiler obligations

The next semantic step still needs an all-depth compiler draft and recursive quantum
certificate agreeing with this actual target and allocated circuit. Source-spec transport
can then use the existing compiler theorem, retaining both inherited source approximation
and compiler approximation. The checked aggregate retains those transport theorems and
the regression with symbolic nonzero error. This resource result supplies no new quantum
error bound and does not replace a semantic obligation with a resource count.

Read-before-write/classical support, quantum wire bounds, data/ancilla separation, parity
workspace admission, and quantum cleanliness remain separate obligations. In particular,
allocation success does not prove that a conditional frame reads only definitely written
outcomes.

Coverage here is the selected `Lookup` gadget, not its wrappers, a whole `.qppm` file,
or all three Shor algorithms. Other saved Lookup copies have different syntax and require
their own checked bindings. Corpus-wide admission and remaining saved resource/specification
rows are still unfinished. No additional whole `.qppm` program is counted as fully proved.

## Validation

The integrated `AllDepthResourceAdmission` aggregate passed **4,119 jobs**. The validator
accepted **193 tracked guarded exports**, including **47 additional exports** from this
milestone. All **19 Python tests** passed. All **789 recorded target inputs** match the
working tree and private build snapshot. There are no missing/rejected exports, unresolved
paths, unrecorded inputs, or hash mismatches, and the build follows the recorded snapshot.

Canonical evidence is in
`AllDepthResourceAdmissionEvidence/AllDepthResourceAdmission.validation.json`, alongside
the build log, source manifest, source check and test log. The validated aggregate is
`FormalRV.Audit.CompilationApproximation_2026_09_05.AllDepthResourceAdmission`, built in
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
