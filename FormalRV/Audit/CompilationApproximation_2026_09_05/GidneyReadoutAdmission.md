# Gidney2025 readout compiler admission

This checkpoint extends the existing QParam-to-QParamPPM compiler proof to the
actual `mxDescending` and `mzDescending` bodies and specification rows in
`Audit/Gidney2025/Gidney2025.prog` and `.qppm`. Despite their retained names,
both authored bodies iterate upwards, preserving the public word's bit order.

The family has arbitrary natural width `n`, including zero, with `W=n`,
`base=0`, `stride=1`, `cb=n`, and `14*n < dim`. It does not yet quantify over
every legal strided placement or establish the enclosing Shor root.

## Source theorem to saved artifact

`GidneyReadoutOutcomes.original_source` takes the original QParam `specTriple`
and `specOutcomesOf` proofs. These are precisely source hypotheses; no target
quantum theorem, continuity estimate, SSA theorem or resource-count witness
is a client premise. The theorem returns one actual saved execution with:

- The parsed target quantum assertion, evaluated with its own definition table.
- The parsed target outcome predicate, including `mzDescending`'s word readout.
- The saved legacy operation-count bound and zero compiler synthesis error.
- Actual scoping/allocation/interpreter pins, distinct physical record writes,
  physical capacity, path-sensitive read-before-write, and distinct admitted VM handles.

The quantum and outcome results are joined by uniqueness of the saved
interpreter's result. They cannot refer to different target executions.
`GidneyReadoutProduction.generated` is built by the existing compiler
producer from the actual reflected source and saved target bodies.
The proof retains the parametric loop; it does not enumerate widths.

## Explicit placement and resources

| Resource | `mxDescending` | `mzDescending` |
|---|---:|---:|
| Reusable data wires | `[0,n)` | `[0,n)` |
| Public output placement | `[n,2*n)` | `[n,2*n)` |
| Ancilla handle capacity | `3*n` | `0` |
| Printed private outcome capacity | `6*n` | `0` |
| Private physical record consumption, including resets | `9*n` | `0` |
| Saved measurement upper bound | `7*n` | `n` |
| Saved frame upper bound | `7*n` | `n` |
| Magic T consumption / compiler error | `0 / 0` | `0 / 0` |

Ancilla placement starts at `2*n`, private physical records at `5*n`, and
the interpreter's syndrome workspace is `14*n`. The admitted physical
record writes are below `14*n`. The saved rows omit `bound`; the existing
legacy interpretation proves an upper bound, rather than treating skipped
conditional frames as executed instructions.

`public_zero_origin` proves that subtracting the explicit public placement
offset gives distinct indices in `[0,n)`, and that restoring the offset
recovers the original addresses. Ancilla and private VM reservations already
start at zero. This does not claim that every corpus file's printable names
already satisfy a global zero-origin convention.

## Reused proof boundaries

The existing retained-frame rule handles the conditional reset locally;
the completed producer's external guard list is empty. No unresolved
software-frame obligation is delegated to the enclosing gadget.

The source precondition explicitly writes zeros into the public record
band, while the target precondition leaves that band at the canonical zero
background. `SpecInputCongruence.prepend_zero` proves equality of those
input states. The quantum and outcome congruence lemmas preserve the actual
input density and approximation annotations. Different helper-definition
tables are handled by the existing definition-reachability theory and
the absence of helper calls in these rows.

`ExactResolvedSpec` bridges a row without an error annotation to the original
QParam quantum meaning. It explicitly requires the missing-error condition;
it is not a conversion for nonzero approximation. These two compiled gadgets
have zero compiler error. `GidneyReadoutTransport.approximate_source` retains
the standard continuity-times-inherited-error expression for other source
annotations, with its scalar/spatial obligations still required. An automatic
nonzero-error continuity certificate for this new family remains separate work.

## Remaining scope

This is coverage of two actual gadget families, not complete verification of
`Gidney2025.qppm` or all Examples/Shor files. Whole-program integration for
the three Shor artifacts, arbitrary placement coverage, corpus-wide printable
SSA/capacity declarations, and remaining unconnected saved columns are still
open. QEC and system-program lowering are outside this compiler checkpoint.

The cumulative target is `GidneyReadoutAdmission`. Validation results and
source hashes are recorded in `GidneyReadoutAdmissionEvidence/`.

## Validation

The cumulative build completed successfully with 4,274 jobs. The checked
export audit accepted all 623 tracked declarations, including 43 added for
this checkpoint, with no missing or rejected exports. All 21 audit tests pass.
The manifest records 953 inputs (932 Lean modules and 20 stamped readers),
including all 952 target dependencies. Both checkout and isolated-build
hashes match, with no unresolved literal paths or unrecorded target inputs.

Source verification completed at `2026-09-10T22:50:02Z`; validation completed
at `2026-09-10T22:50:05Z`. The report is
`GidneyReadoutAdmissionEvidence/GidneyReadoutAdmission.validation.json`.
No CLI build remains active in the isolated workspace.
