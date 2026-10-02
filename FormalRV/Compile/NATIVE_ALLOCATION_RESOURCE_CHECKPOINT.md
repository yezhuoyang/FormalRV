# Native allocation checkpoint — 2026-09-17

Resource deliverable: R3 (ordered reservations, family capacity and loop separation).

## Concrete compiler defect

The actual compiler accepted `anc[n+1,n)` for a symbolic rotation, even though this interval
is reversed for every natural `n`. The emitted file declared only `ancilla: n`. Its exported
source, target and native plans passed every preceding gate, including record selection.
`RotationSymbolicReversedBefore.lean/.qec` preserves that output as a frozen negative control.
It must not be regenerated. The source is `RotationSymbolicReversed.qppm`.

`compiler/lib/qec_rotation_resources.ml` now normalizes both endpoints and rejects a provably
positive difference `lo-hi`. This protects both QPPM lowering and QEC-to-system admission.
The native regression covers physical and record bands, direct and nested programs, gadgets,
and print/parse input. Ordered symbolic bands and empty bands remain accepted. Unknown
symbolic ordering still requires a certificate; native acceptance alone is not a proof.

## Independent Lean check

`NativePlanAllocation.checkFile` extends the preceding source/record/resource gates:

- Every finite plan node has nondecreasing physical, logical, syndrome and record cursors.
- Each direct rotation's physical and record intervals start after the entry cursor, have
  ordered endpoints and end within the corresponding exit cursor.
- Normalization, common-offset cancellation and constant lower bounds justify these checks
  for every natural parameter environment and table environment. Unknown inequalities fail.

The exporter emits `allocation_checked` and `source_allocation_checked`; previous exported
theorem interfaces are preserved as projections. The source AST equality is still mandatory.
Parser, serializer and text/AST association remain explicit trusted boundaries.

The generic `data_contained` theorem combines checked quotient/remainder addressing with
declared capacity and **explicit source-wire validity**. It does not reprove QPPM validity.
`loop_intervals` reuses the accepted native pitch to bound every trip and separate distinct
trip reservations. `old_new_separated` requires an old-address-below-cursor premise; this
checkpoint does not derive that premise globally.

## Actual examples and validation

`AllocationBounds.qppm` uses a [[4,2,2]] code, source width `2*n+1`, a measurement of wire
`2*n`, and a symbolic rotation after it. Its emitted data family has `(2*n+2)/2` blocks.
`NativePlanAllocationControls.emitted_factor_in_declared_family` proves the actual emitted
factor fits that actual declaration for every parameter environment. No numerical witness
is selected. Separate controls require the frozen bad output to fail the new whole-file
gate while retaining its earlier acceptance, and reject unconstrained interval ordering.

Validation logs for this checkpoint:

- `compiler/_scratch/native-allocation-native.log`: native rotation admission regression.
- `compiler/_scratch/native-allocation-plan.log`: native plan regression, including the
  new example and its three finite plan nodes.
- `compiler/_scratch/native-allocation-build.log`: generic Lean proofs and clean-axiom checks.
- `compiler/_scratch/native-allocation-fresh.log`: 16 freshly exported source/target plans.
- `compiler/_scratch/native-allocation-controls.log`: eight native-plan control suites and
  their saved generated dependencies, including the frozen pre-fix output.

Final validation: both native regressions exit 0; all 16 fresh source-linked certificates
pass with no errors. The eight-suite Lean build exits 0 (4076 jobs, including cached
dependencies). The generic allocation proofs and all six new concrete control theorems pass
the clean-axiom gate. No `sorry`, custom axiom or `native_decide` was introduced.

The review script includes the new positive example in regeneration, freshness comparison,
fresh certificate checking and the normal Lean control suite. The frozen output is imported
only as a negative control.

## Remaining limits

This is not a whole-execution allocation theorem. Scoped/addressed prepared-port injection,
global reservation freshness and recursive source admission/local-probe adequacy still need
connection. Source wire validity is an input assumption; it is not implied by the new gate.
Unknown orderings are refused rather than assumed. Opaque rotation implementation/workspace
adequacy still needs its separate service contract when making physical resource claims.
No new algorithmic semantics or fault-tolerance proof is required.
