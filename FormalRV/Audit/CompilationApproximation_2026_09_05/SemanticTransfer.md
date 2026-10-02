# Deriving compiled specifications from source proofs

The semantic proof now transports quantum postconditions, classical equations inside
`ensures`, and outcome probabilities. This extends the existing compiler certificates and
source-specification semantics. Resource costs and VM lifetime/SSA validity remain separate.

## The combined theorem

`QParamSpecPPM/SemanticCompilationWithRecords.lean`, theorem `Verified.sound`, consumes the
eight same-file demands, existing source quantum/outcome/classical proofs, execution pins,
and local compiler certificates. It concludes successful actual target denotation and:

- `ClassicalTransfer.approxFullTriple`: one comparison state satisfies **both** the quantum
  predicate and classical equations inside `ensures`, with the explicit bound
  `‖actualOutput − σ‖ ≤ stateBudget * ‖inputDensity‖`.
- `ApproximateOutcomes.approxSpecOutcomesOf`: every original outcome comparison holds within
  the written absolute probability budget, under the source's binders and guards.

Classical support is preserved through explicit commutation of the resource map with the
actual record-band projectors. At zero state error, `approxCregHolds_zero` recovers exact
support. Quantum and classical postconditions do not use unrelated comparison states.

The source proof is an input, as requested. The compiled postcondition and the whole-program
error estimate are conclusions. `Certificate.sound` derives the latter by induction over local
rules and the actual compiler graph. The local-frame checks account for applied corrections
and require the retained data and outcome records to be invisible to resource junk.

```mermaid
flowchart TD
  L[Local gate certificates with applied frames] --> C[Compiler graph induction]
  C --> E[Derived whole-program compiler error]
  S[Proved source specification] --> T[Specification transfer]
  E --> T
  P[Parameter, execution, resource and budget obligations] --> T
  T --> Q[Compiled quantum and classical postcondition]
  T --> O[Compiled outcome probability bounds]
```

To instantiate another example, pin its parsed source and target bodies and environments,
assemble the local certificate tree along its existing program structure, reuse its source
proof, and discharge the written resource/frame/budget obligations. Calling `Verified.sound`
then supplies the target proof. Neither the target postcondition nor a whole-program channel
estimate is an additional input to that final step.

## The approximation annotation

```text
ensures  {{ targetKet }} within ||.|| <= quantumBudget
outcomes Pr[ event ] >= sourceBound within probability <= probabilityBudget
```

The probability annotation means each actual probability is within `probabilityBudget` of
a value satisfying the original comparison. Equality becomes an absolute-error bound;
`Pr[event] >= p` yields `Pr[event] >= p - probabilityBudget`. Omitting the annotation means
exactness, proved by `approxSpecOutcomesOf_none`.

The parser rejects malformed, duplicate, misplaced, and empty annotations and annotations
on `outcomes none`. For a multiline conjunction, one suffix may appear on the header or final
continuation and applies to the whole conjunction. The existing `qppm_compilation_def` macro
also exposes `name_outcomeError`; existing generated constant names are preserved.

The probability bound is **absolute**. The state bound uses the existing full-register matrix
L2 operator norm and is scaled by the input-density norm. These conventions are different
deliberately: the language admits unnormalized inputs, so normalization cannot be assumed.

## Why the probability bound is proved

`OutcomeError` proves continuity for the actual `bandReadsProb` and `eventProb` interpreters.
A band read has factor at most `2^dim`; an event uses at most
`2^eventWidth * 2^dim`. `OutcomeForget` proves readout invariance when the read wires are retained.
`OutcomeBudget` combines these with local frame closure and `Certificate.sound`.

For a parsed basis-writer input, the density norm is at most one. If every event width is at
most `dim`, the following is a proved conservative budget:

```text
probabilityBudget = 2^(2*dim) * quantumBudget
```

Both emitters now write it for approximate rows with nonempty outcomes and a basis-writer
input. An explicitly supplied valid probability expression can replace the automatic one.
Automatic emission refuses unsupported normalization. `ProbabilityBudgetExpression` proves
evaluation of this exact expression through the existing `SExpr` interpreter and validates
the explicit `dim` binding. A large bound may be uninformative; validity is the present claim.

The error-input guard still refuses function applications without definition/fuel coverage
certificates. The surface parser can retain their spelling; parsing alone does not discharge
their error well-formedness obligation.

Four canonical program rows acquire probability annotations: `Examples/Shor/Shor.qppm`
and the three `Audit/{CainXu2026,Gidney2025,GidneyEkera2021}` artifacts. The emission change
preserves source clauses after removing the validated target-only suffix. The latest corpus
check nevertheless finds five source/target clause mismatches in the concurrently edited
GE2021 artifact; see the validation snapshot below. The source-inheritance emitter does not
load hand edits from a prior `.qppm` when regenerating it.

`Examples/Shor/OutcomeCompilationBudget.printed_budget_covers` proves the numerical coverage
for the actual parsed Shor input writer, event predicate, and written expressions. This is
budget coverage, not a completed whole-Shor compiler certificate.

## Approximation already present in the source

`ApproximateSourceCompilation.compiler_correct` reuses an already approximate source
quantum proof under the preserved binders and derives the target quantum specification when
the written budget satisfies the explicit obligation:

```text
targetStateError >= compilationError + resourceMapLipschitz * sourceStateError
```

For the identity resource map, source and compiler errors add. The source approximate
specification is an input; the compiler error follows from local certificate induction.
Resource-map continuity and preservation of the source comparison-state predicate are
explicit. This endpoint concerns the quantum column; the combined exact-source theorem
above also handles classical equations and outcomes.

## Concrete proof clients and checks

- `RzLadderSemanticCompilation.artifact_full_spec`: actual parsed Primer ladder, symbolic
  loop, reused source proof, nonzero state budget, all eight visible checks. The explicit
  truncation policy supplies the local Rz implementation; its outcome clause is `none`.
- `MzArtifactCheckedCompilation.semantic_spec`: actual source and printed target measurement,
  clean syndrome from the parsed input, address bounds from `requires`, source quantum proof
  reused, and exact cos²/sin² outcome transfer assuming the source outcome proof.
- `NparHCompiledSpec.artifact_spec`: the actual parsed parametric Hadamard-loop postcondition,
  obtained from the source proof and locally assembled quarter/H/loop certificates. The proof
  no longer takes the whole loop's lowering as a premise. A concrete admitted placement is
  supplied, and local corrections are included in the H cells.
- `ApproximateMeasurementArtifact.checked_semantic_spec`: an actual parsed program containing
  an approximate Rz loop followed by measurement, its actual printed compilation, and both
  state and probability tolerances derived assuming the source state and outcome proofs.
  Its logical source `c[0]` is
  placed by the existing program parser at the declared record origin; the proof pins that
  origin to `blockCtx`. The comparison uses the current PPM physical-wire embedding.
  `exists_informative_probability_budget` proves that every positive loop count admits a
  precision parameter `j >= 3` with probability budget strictly between zero and `1/2`.
- `OutcomeSemanticsControls`: a changed probability fails a zero or insufficient tolerance;
  the sufficient written tolerance passes; a positive lower bound cannot become zero when
  the budget is too small.
- `OutcomeSpecParsing`: positive and negative surface/parameter controls.

The combined reproducible build is the existing
`FormalRV.Audit.CompilationApproximation_2026_09_05.Verification` target, run from the Lake
root one directory above this workspace. Public endpoints use only Lean's standard axioms.

Validation snapshot, 2026-09-05:

- `semantic-verification-final-build.log`: the combined verification target passed all
  **3963 jobs**, exit 0, including the source-transfer theorems and all concrete clients.
  Public endpoint axiom checks accept only `propext`, `Quot.sound`, and `Classical.choice`.
- `semantic-final-outcome-budgets.log`: Lean and OCaml outcome emission agree for 395 spec
  blocks, including four explicit probability annotations.
- `semantic-final-clause-transfer.log`: 21 artifacts pass; GE2021 has five mismatched rows
  (`gModExpIdealLoaded`, `gMultiplicationRwLoaded`, `gMultiplyAddRwLoaded`,
  `gLaRwAtLoaded`, and `program`). There are 215 complete source triples among the 395 rows;
  the other 180 rows have no complete triple to transport.
- `loop-allocation-corpus-check.log`: 21 regenerated artifacts are byte-identical, one
  GE2021 artifact differs, and no compilation is refused. Concurrent GE2021 work was not
  overwritten. This supersedes the earlier all-22-agree snapshot.
- The OCaml outcome-emission and loop-allocation regressions pass. Lean's legacy successful
  compilation theorems also check after the allocation guard repair
  (`loop-pitch-denote-check.log`).

The loop repair uses iteration ordinals for nonzero lower bounds and retains symbolic
footprints when parameters remain free. It rejects binder-varying pitches and captured
address parameters unless supported by the current rules. `LoopOrdinal.lean` checks actual
allocated sites and nonoverlap, including nested loops. OCaml has broader endpoint-bound
logic; a formal equivalence theorem for that additional logic is still absent.

This does **not** certify every example. The eight `verify` declarations are demands, not
proofs. Large programs still need their concrete local-certificate trees and execution/resource
placements instantiated. The known DJ raw-artifact pin and dimension/resource-contract issue,
the LP2 variant's unbound budget indices, and complete VM SSA/resource-cost verification are
not erased by this semantic theorem.
