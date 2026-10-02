# Saved quantum specifications and guarded loop compilation

This milestone concerns QParam `.prog` to QParamPPM `.qppm` compilation. It assumes the
source quantum specification has been proved, as required by the compiler interface.
It does not prove the source lookup algorithm again.

## Saved specification repair

`Examples/Lookup/Lookup.qppm` had omitted quantum preconditions and postconditions in
three rows despite corresponding authored source triples. `GenerateRestoredLookupSpecs.lean`
uses the existing checked `SpecErrorSurface` emitter to restore the segment, wrapper, and
program rows. The repair preserves executable text and resource rows. The before/after
hashes and a reversible record of the three replacements are in
`CompilerClosureEvidence/RestoredLookupSpecs.repair.json`.

`RestoredLookupSpecs.lean` independently parses both files. It proves equality of the
three target quantum columns with the existing source-error transformation, equality of
their definition environments, presence of all three quantum triples, and presence of
the eight review obligations. Re-emission is not a proof of all three rows' semantics.

`ClosedQromSavedSpec.saved_quantum` proves the actual saved segment quantum column at
depth one, for arbitrary positive width, table environment, and amplitude family. Its
only quantum-semantic premise is the actual source-spec theorem. The invocation's explicit
placement and sufficient dimension are retained. Its compiler conditions, input cleanliness,
wire support, and avoidance of measured frame guards are discharged. The theorem does not
claim every placement, arbitrary recursion depth, or the whole lookup program.
`saved_quantum_of_source` accepts the original QParam `Meaning.specTriple` theorem directly,
using the reusable `Generated.spatial_original_source` endpoint. That endpoint reuses
`approxSpecTriple_no_error_iff` and `SpecErrorResolved.spec_of_old` for the interface conversion.
Clients do not need to restate an exact source theorem in the compiler's approximate-specification
interface.

## Reusable transport and loops

`ExactSourceSpec` specializes the existing additive error transformation when the source
error is proved zero. It removes the unnecessary amplification estimate for a zero inherited
error; it retains the compiler discrepancy bound and local frame checks. A spatial interface
derives temporary-resource cleanliness from source-wire bounds using `InputLocality`.
`ClosedProductionExactSpec` applies this interface to an actual generated compiler certificate.
Approximate sources still use the general transport, including their inherited error.

`ScopedGuardedLoopH` and `GuardedProductionLoopH` reuse the existing ascending-loop capsule
and the proved equality of left- and right-associated execution. The guarded and recursive
frontends now dispatch `.forRangeH` through these proofs. Iteration order, symbolic bounds,
zero-trip layout checks, guard read-only conditions, and the approximation recurrence are
retained. `GeneratedLoopH` exercises retained calls containing approximate rotations,
measured controls, and rejection of a changed loop bound with the body preserved.
The read-only solver now tries a complete direct structural proof before the stronger
prefix-bound rule. This admits control 0 acting on qubit 1, while a conditional that
writes control 0 still fails the read-only check.

## Build evidence

The focused target is `FormalRV.Audit.CompilationApproximation_2026_09_05.CompilerClosure`.
It also imports the existing approximate recursive phase saved-spec proof and the actual
depth-one lookup record-SSA/capacity proofs. `CompilerClosureEvidence` contains the isolated
input manifest, build logs, and validation reports. The snapshot tool now includes separate
`.spec` inputs and their transitive `use` dependencies in reader cache invalidation and in
the validator's target closure.

The integrated build passes **4,088 jobs** and all **55 guarded exports** selected by the
milestone validator. The **758 target inputs match the current checkout**, and all **770
private snapshot inputs** match their recorded hashes. No export is missing or rejected,
and no target input is unrecorded or unresolved. The Python regression suite passes **19 tests**.
The three repaired rows reproduce exactly, including their saved resource rows.

`CompilerClosureEvidence/CompilerClosure.validation.json` records the successful current-target
validation. The broader source check separately records concurrent changes to the Cain/Xu and
Gidney 2025 source files. Both are supplementary routing-table inputs of the repair generator,
outside this proof target's dependency closure; neither change is suppressed in the reports.
The standalone development probes and earlier failed logs are diagnostic history, not the
final build evidence. `CompilerClosureEvidence/ReusableCompilation.build.log` is the successful
integrated log pinned by the validation report.

## Remaining scope

All-depth lookup quantum certificates, whole-program Examples/Shor semantic coverage,
corpus-wide SSA/capacity admission, and remaining resource/specification columns are still
open. The saved quantum result above does not certify resource rows or readout probabilities.
Other source rows without authored quantum triples cannot acquire a quantum theorem merely
by re-emission. No missing source theorem is replaced with a target assumption.
