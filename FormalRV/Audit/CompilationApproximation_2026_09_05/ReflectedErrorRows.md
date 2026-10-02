`SpecErrorReflection.qppm_error_reannotation_def` reads an actual `.qppm` row using the
existing parser, runs the error emitter, reparses its result, and reflects only the resulting
data. The caller proves `Reviewed`: exact quantum and probability budget transformations plus
the complete list of written compilation checks. Kernel proofs then establish clause
preservation and the equation `targetError = compilerError + continuity * sourceError`.

The frontend trust boundary is the parser and `ToExpr` reflection, as for the repository's
existing `qppm_compilation_def`. We do not claim a kernel equation about executing the partial
parser. In particular, the earlier runtime `annotate.isOk` checks do not construct a concrete
kernel-proved `SpecErrorSurface.Emission` by themselves. That original API is unchanged.
`ScopedReflectedSpecTransport` supplies parallel exact-source and approximate-source endpoints
from `Reviewed` rows. Both retain actual compilation/scoping pins; approximate transport uses
the clean comparison witness and its explicit continuity amplification. No universal semantic
postcondition-preservation premise is required.

`InheritedMeasurementError.lean` exercises this boundary on the genuine checked
`ApproximateMeasurement.qppm` artifact. Its separate generated `InheritedMeasurementError.qppm`
contains the same executable and a quantum budget of `1/8 + 2 * sourceError`. The proof pins
the saved program, parsed row, definitions, probability syntax and check list, reuses the
original artifact's quantum proof, and proves that the inherited error is positive when
`n > 0`. This is a reannotation/reuse regression, not another physical compiler pass. It does
not prove the new probability or resource columns, and a positive error allowance does not
claim that a particular input realizes the worst-case discrepancy.

To reproduce only the separate audit artifact, run from the Lake root:

```powershell
lake env lean --run FormalRV/Audit/CompilationApproximation_2026_09_05/EmitInheritedMeasurementError.lean
```

The original artifact and all `.prog` specifications remain unchanged. The eight written
check names are reviewable obligations; their presence never substitutes for semantic proofs.

The source assertion reader now retains `within ||.|| <= E` on `ensures` in `Assertion.err`.
Both source readers reject approximate `assumes`, whose existing input preparation has no
approximate meaning. The target reader validates placement before extracting suffixes, so it
also refuses a bound on `assumes`, `requires` or `resource` instead of moving it onto `ensures`.
`SourceApproximationParsing.lean` and `TargetApproximationPlacement.lean` cover those refusals,
valid wrapped suffixes, malformed or duplicated bounds, and preservation of classical conjuncts.
