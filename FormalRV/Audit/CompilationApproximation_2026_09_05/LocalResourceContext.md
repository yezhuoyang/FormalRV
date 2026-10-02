# Resource proofs reuse the semantic specification context

This checkpoint closes the global index-context restriction identified in `ResourceSSA.md`.
It does not close full Examples/Shor semantic and specification coverage.

## Reusable proof path

`ResourceIndexSoundness.index_value_local` proves the existing index translation using exact
agreement only on the original expression's reads. An array read constrains its selected
element. Unrelated dimension entries, real errors, and complex specification data are allowed.
The translation still preserves natural subtraction, zero-divisor behavior, and conditionals;
record-dependent bounds are still refused by the emitter.

`ResourceDerivationSoundness.derive_value_local` lifts this result through every supported
resource-count constructor, including both ascending forms, descending loops, branches and
conditional reservations. Loop bounds use the outside context; bodies use the shadowed binder.
Prefix-sum emission requires body input agreement at every natural binder value. The separate
compiler budget is not inferred from the resolved body's zero residual request error.

`ResourceInputScope.derive_value_contextFor` reuses the semantic compilation proof's existing
`ApproximateObligation.ContextFor`. The remaining client obligation is syntactic `CountScope`,
built using the language's own `GExpr.freeVars` and `GExpr.arrSyms` collectors. This supplies
the local input agreement under nested binders automatically. No target count or evaluator
correctness premise is supplied by the client. `column_inputs_contextFor` does the same for
the ancilla, record, and data-layout expressions.

`GeneratedResourceColumn.correctAt_local` proves all generated numerical resource fields.
`Stage.resource_column_local` attaches these fields, execution bounds and namespace write
uniqueness to the actual saved synthesis/scoping stage used by the semantic compiler proof.
`compiler_expression`, `total_error_local`, and `Stage.reviewed_resource_error_local` connect
compiler and inherited errors without any natural-valued context restriction.

Existing public theorem statements remain unchanged and continue to compile. The new context
path is an extension; its assumptions do not assert the desired resource or semantic conclusion.

## Actual artifact and regression clients

`LocalResourceContext.lean` uses the saved Cain/Xu `cxExpMeasure` selected by the existing
reader. It proves its generated counts directly from the semantic context certificate, with
the implicit dimension and real `synthEps`/`sourceEps` arrays present. A negative theorem shows
that this valid context cannot satisfy the previous global `IndexContext` requirement.

The column and SSA client inspect the actual scoper output, which need not be syntactically
identical to the saved body. The stage is proved equal to the existing generated semantic
stage. Its ancilla width comes from that stage. Closed syntax reduction uses definitional
equality checked by the kernel; it does not replace the program with a handwritten AST or
use a native decision procedure to certify a proposition.

The zero-origin source-record case sets `cb=0`; it is a resource/write certificate, not a
replacement for the earlier semantic admission witness using `cb=4`. Numerical column
correctness does not assert capacity fit or successful quantum execution at every valuation.

The positive compiler-budget check uses the previously proved zero compilation error, not
the residual resource count. Compiler error `1/64` and inherited error `1/32` with continuity
`2` evaluate to total target error `5/64` using real-valued arrays in that same context. This
checks error propagation; a complete transported semantic specification must also discharge
its continuity and semantic admission requirements.

`ResourceScopeRegression.lean` proves a symbolic array-dependent descending loop inside a
head-associated outer loop whose bounds mention the same binder name. The actual reserved
count is `j+1`, and the generated expression has that value for every `j` and evaluator fuel.
Negative proofs reject a misspelled loop-bound parameter and using a fractional error as a
natural index. The actual Cain/Xu client also rejects an incorrectly bound count parameter.

## Validation

Validated at **2026-09-09 02:17:45 UTC**: the coherent aggregate passed all 9,165 jobs and all
47 tracked exports were accepted with standard axioms only. All 2,306 snapshot inputs matched
both the checkout and private workspace, including all 952 actual target dependencies. There
were no missing/rejected exports, unresolved paths, unrecorded inputs, or hash mismatches.
See `LocalResourceContext.validation.json`, `LocalResourceContext.freshness.log`, and the
canonical `ReusableCompilation.build.log` / source manifest. The prior resource/SSA checkpoint
is preserved under `ReusableCompilation.before-local-resource-context.*`.

## Remaining full-coverage work

The follow-up in [AccessFullSpec.md](AccessFullSpec.md) adds definite-assignment and capacity
admission for actual execution paths, plus joint quantum/classical approximation transport.
It instantiates these interfaces on the saved Cain/Xu readout. Whole-corpus instantiation and
retained-call/legacy-row resource proofs remain; the checkpoint below records the earlier scope.

The semantic producer still needs missing guarded branch/loop, descending/embedding, prepass
and synthesis-in-merged-run paths, plus actual whole-program source-spec instantiations.
SSA write uniqueness does not prove read-before-write or full classical-support obligations.
Resource functions over retained gadget calls still need their definition/fuel correspondence
connected to the resolved counter. Capacity admission and migration/verification of legacy
four/five-field saved resource rows remain separate. No original `.prog` or `.qppm` was
rewritten, and no new whole-Shor semantic theorem is claimed by this checkpoint.
