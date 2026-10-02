# Retained resource functions and saved legacy rows

This checkpoint adds reusable proofs and binds them to actual saved examples. It does **not**
establish full Examples or whole-Shor coverage. No original `.prog` or `.qppm` was rewritten.

## What is established

| Actual saved input | Result in this checkpoint | Boundary |
| --- | --- | --- |
| `Examples/PauliCall/PauliCall.qppm`, program | One endpoint combines the generic compiler producer, original source-specification proof, full target assertion, outcomes, written operation counts, zero compiler error, and VM access/SSA admission. | The theorem explicitly requires `n ≤ D` and `D < dim` for the general interpreter's parity reservation. This is not inferred from the legacy row. |
| `Audit/CainXu2026/CainXu2026.qppm`, `cPrepConst` | Actual saved legacy operation row is proved against its actual body and tied to the existing compiled semantic body. | Selected gadget, not the complete Shor program. |
| `Audit/Gidney2025/Gidney2025.qppm`, `prepConst` | Actual operation row is proved against its actual body and tied to the existing compiled semantic body. | This gadget has verification labels and a resource row, but no quantum specification clauses. It is explicitly selected as a resource-only contract. |
| `Examples/Shor/Shor.qppm`, `prepConst` | Actual saved legacy operation row is proved against its actual body and tied to the existing compiled semantic body. | Selected gadget, not the complete Shor program. |
| `Audit/GidneyEkera2021/GE2021.qppm`, `cPrepConst` | Actual named measurement/frame/T functions and all nine numerical resource fields are proved. The body is pinned to the existing semantic body. | Selected gadget. Layout parameters require explicit bindings to actual reservations; merely declaring them is insufficient. |

PauliCall already had an older program-specific semantic proof. The new contribution is its
use of the generic producer and the assembly of the checked columns for **one saved target**;
this is not an additional previously unproved algorithm. The four constant-preparation
semantic proofs also predate this checkpoint. Their new resource results use body equality
pins to attach to those existing proofs.

## Reusable function encapsulation

`QParamSpecPPM/ResourceFunctionCalls.lean` reuses `derive_value_local` instead of repeating
the resource induction for each function. Its definition pins inspect the first matching
entry of the actual specification definition environment. The bodies and formal parameter
lists must equal the existing emitter's output for the actual resolved PPM body.

`arguments_value` proves that the emitted arguments evaluate to the natural gate-language
arguments. `Functions.apply_value` then unfolds those definitions, binds the argument values
in formal-parameter order, accounts for one unit of function-evaluation fuel, and obtains
the actual reserved measurement/frame/T counts. `apply_operation_value` handles the existing
emitter's literal-zero residual-synthesis branch without demanding a nonexistent fourth
function. `derive_call` connects this application to the emitter's existing retained-call
branch, including its arity check.

The agreement premise concerns the inputs actually read by the body, in the bound local
context. It does not demand integer values for unrelated specification variables or error
arrays. The theorem does not assume the numerical result of a called function, accept a
replacement resource trace, or silently accept fuel zero. Operand addresses do not affect
these reserved operation counts; their semantic placement and capacity obligations remain
separate.

This closes the function-definition, argument-binding, and one-call fuel bridge for a proved
resolved body. **It does not yet prove the recursive resource-function hierarchy** when a
function body contains further retained calls. That extension must connect the actual
hierarchy and its sufficient fuel to the same scoper output used by the semantic proof.

`EkeraNamedResources.saved_function_values` is an actual saved-file client: it checks
`ppm0_Meas_cPrepConst`, `ppm0_Frame_cPrepConst`, and `ppm0_MagicT_cPrepConst` from the
Gidney/Ekera file. The frame expression is the emitted prefix-sum difference, not a numerical
value supplied as a premise. `all_numerical_fields` additionally checks the saved ancillary,
record, parity, and embedding expressions. It requires the actual layout bindings
`AncillaReservation = 0`, `RecordReservation = 0`, and `DataEnd = addBase + n`.

## Strict legacy resource interpretation

`QParamSpecPPM/LegacyOperationResources.lean` accepts exactly the four operation fields
`meas`, `frame`, `magicT`, `synthEps`, with an optional `bound`. Missing, duplicate, unknown,
or malformed fields fail. A nine-field physical row must use the existing physical-row
reader; the legacy reader does not discard the extra fields.

The parser preserves whether `bound` was omitted, `upper`, or `exact`. Its proof meaning is:

- The first three values are exact casts of natural numbers, without flooring or truncating
  fractional values into counts.
- An upper or omitted bound dominates the actual reserved counter, which in turn bounds
  every execution's cost.
- An exact bound agrees with **every actual execution**, including skipped measured branches
  and parameter-selected branches. Equality to a reservation alone is insufficient.
- The written synthesis-error value is real and dominates a nonnegative compiler error.

The full contract reader binds the body, specification, definitions, verification labels,
and row through the existing `BoundContract` selection. A separate resource-only gadget
reader accommodates actual gadgets with no quantum clauses, without inventing those clauses.
Neither reader turns `verify ...` labels into semantic proofs.

## Source-specification reuse and approximation

`PauliCallSpecification.verified_program` uses the original `.prog` specification proof as
the source premise, as requested. The actual producer supplies the compiler theorem and
target execution; the client does not supply target correctness. The endpoint contains the
full target assertion, outcome clause, saved resource row, and access/SSA admission for the
same actual scoped stage. Its classical assertion and outcomes are empty in this example;
this endpoint does not by itself demonstrate a nonempty-outcome algorithm.

The source and compilation here are exact, so the written zero-error row is appropriate.
For the count-function bridge, zero is only the **residual synthesis-request error of an
already resolved body**. It is not evidence that preceding synthesis incurred zero error.
Approximate compilations must still use the existing transport bound
`compilerError + continuity * sourceError` and prove that it is covered by the reviewed
target error clause. The existing positive-error and joint-classical-witness regressions
remain in the aggregate; no error premise or public theorem contract was weakened here.

The access analysis also retains its prior rule: a measured conditional cannot promise
that its writes are available afterward. PauliCall's new access endpoint creates no VM
handles and starts from the empty handle environment; it does not bypass that rule.

## Negative and positive checks

`ResourceFunctionRegression.lean` derives a regression function environment from the actual
saved PauliCall body. Its checks establish positive argument binding and fuel stability,
reject an earlier shadowing definition and wrong arity, and expose why zero evaluator fuel
is not a resource proof. These generated regression definitions are distinguished from the
actual saved Gidney/Ekera definitions checked above.

`LegacyResourceRegression.lean` checks missing, duplicate, unknown, and malformed fields,
preservation of omitted/exact bounds, rejection of a negative error budget, and the actual
saved PauliCall branch whose frame is skipped. Relabelling its reservation as an exact
execution count is refuted. `positive_admission` supplies a positive source-precondition
and compiler-admission instance at `dim=5`, `n=4`, `cst=5`.

Successful file parsing uses the repository's existing elaborator/reflection mechanism;
kernel-checked theorems pin the resulting actual syntax. The successful generic-reader
bound-preservation tests are conditional on parsing, rather than treating an opaque parser
implementation as a reducible kernel computation.

## Validation

Validated at **2026-09-09 04:55:02 UTC**: the coherent aggregate passed all **9,181 jobs** and
all **52 new exports** were accepted using only `propext`, `Quot.sound`, and `Classical.choice`.
All **970 actual target inputs** matched both the
checkout and private snapshot. There were no missing/rejected exports, unrecorded target
inputs, unresolved literal paths, or private/target input mismatches.

The broader **2,358-input** inventory records three concurrent checkout changes outside
this target's dependency closure: `FormalRV.lean`, `FormalRV/Audit/Semantic/Shared/Composition/Hoare.lean`, and
`FormalRV/Compile/PhysicalActionRequirements.lean`. The whole-inventory freshness command
therefore exits with a mismatch, while the target validator passes. These changes remain
in both reports; they were not removed or waived.

See `RetainedResourceRows.validation.json`, `RetainedResourceRows.validation.stdout.json`,
`RetainedResourceRows.freshness.log`, and the canonical `ReusableCompilation.build.log` and
source manifest. The preceding successful checkpoint is preserved as
`ReusableCompilation.before-retained-resource-rows.*`. The validator now also refuses an
unresolved literal input path, in addition to its existing proof and source-binding checks.

## Remaining requested coverage

- Whole-program semantic producer/prepass/synthesis coverage and source-specification
  instantiation for all Examples and all three Shor audits.
- Recursive retained-call resource-function correctness, with actual definition hierarchy,
  sufficient fuel, and correspondence to the semantic scoper's output.
- Full-corpus saved-row proofs or reviewed migrations, including physical capacity fields
  absent from legacy operation-only rows and inherited approximation error.
- Assembly of nonempty outcome, classical-support, access/SSA, and capacity columns for each
  whole program. Existing generic interfaces and selected clients are not that census.

The remaining work is explicit. The selected gadget proofs and the PauliCall endpoint must
not be reported as full Examples/Shor certification.
