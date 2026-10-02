# Checked descending loops and saved specifications

The new path constructs a descending loop's compilation certificate from the existing
checked coherent-run rules. It reuses a proved source quantum specification to prove the
generated saved `.qppm` quantum row. It accepts no target correctness premise, per-iteration
packet, matrix equality, or aggregate frame-preservation assumption.

## Reused proof components

- `ScopedCheckedRunBackward.packet` strengthens the checked compact-run producer with
  preservation of earlier unused record intervals. Its proof uses the existing actual item
  positions, local resource support, and source freshness. Preparation sites may lie before
  the record floor; they are not incorrectly treated as members of the record interval.
- `ScopedCheckedRunLoops.forRangeDown` constructs every child packet under the actual loop
  binder and folds them in descending order. The body allocator equation is constructed
  independently of whether the loop executes. An empty loop cannot hide an invalid symbolic
  allocator equation. The preparation and record cursors remain distinct.
- `BodySyntax` permits the original run or its actual printer normalization. The existing
  `AllocatedNormalization.normApp` proves this reassociation preserves allocation. The loop
  uses the actual chosen body's `recordPitch`; it does not assume that two equivalent width
  expressions are the same syntax.
- `ScopedCheckedLoopSpec` has exact and approximate source endpoints for both the raw compiler
  output and the saved normalized artifact. Compiler, artifact, and scoper equations are
  computational syntax checks. Quantum and local-frame facts come from the producer.

These modules extend the existing semantics and packet interfaces. They do not add another
compiler or unroll the emitted parametric program.

## Approximation

The new body's supported backend is an exact merged coherent run: every surviving rotation
must pass `backendCheck` (closed exponent, primitive depth at most three). Its compiler error
is zero. A previously approximate source still contributes its full written allowance.

For merged body length `N`, iteration count `n`, and record pitch `p`, the proved inherited
continuity ceiling is

```text
C = (576^N)^n * 2^(1 + p*n)
target allowance = Ec + C*Es
```

Here `Ec=0` for this producer and `Es` is the source allowance. The factor includes the actual
resource-map continuity and the reset used to construct a clean source comparison witness.
That reset is part of the proof witness, not an instruction added to the compiled execution.
The ceiling is deliberately conservative. The existing `ScopedInheritedRz` regression
separately covers a nonzero compiler error together with a nonzero inherited source allowance.
This new producer does not yet handle unresolved synthesis inside an arbitrary merged run.

## Saved regression

`GenerateDescendingH.lean` compiles `DescendingH.prog`, retains its definitions and source
clauses, generates the proof demands and resource expressions, and checks render/parse
stability. Resource validation uses `BoundContract.authoredResourceOf`: the legacy
`QppmFile.resource?` extraction splits at commas inside `max(...)` and cannot read this row
correctly. The delimiter-aware contract reader already handles it and is reused here.

`DescendingH.source_spec` reuses the Primer's existing `hLayer_correct` theorem after proving
the source interpreter pin. The gate is repeated on the same data qubit, so reversing the
list of identical source operations preserves that source theorem. The target still allocates
and executes each iteration's separate resource band in descending order.

`DescendingH.compiled_spec` applies the generic saved-file theorem once. The remaining client
checks are scalar bounds and input/postcondition wire support under the parsed binders.
`DescendingHResources` proves the nine saved resource fields using the actual scoped body and
the existing authored-expression semantics:

```text
meas = 6*n       frame = 6*n       magicT = 0       synthEps = 0
ancilla = 3*n    record = 9*n      parity = 1
embedding = base + 1 + 12*n + 1    bound = upper
```

The resource endpoint derives the quantum theorem's fit condition from this saved embedding
expression. It proves an upper count for every outcome-choice function, not just one branch.
The parity field is restored interpreter workspace; it is not a reusable user-owned VM handle.
Generated local measurement handles start at zero and are freshened by the actual scoper.

The regression also checks a positive source-precondition instance, zero-trip producer
admission, an insufficient dimension, and rejection of a claimed record pitch of eight when
the actual body requires nine. These are meaningful rejection controls for parameter errors.

## Remaining boundary

This is a generic producer for descending loops with checked coherent bodies, not a full AST
dispatcher. Nested structural bodies, open runs across structural sequences, gadget-call
provenance, retained-classical invariants, and synthesis-aware merged runs still need to be
orchestrated. The three full Shor audits are not certified by this extension. Quantum,
resource, probability, and classical columns remain separate obligations; printed `verify`
labels alone are not semantic proofs. This regression has no nontrivial outcome claim.

The aggregate validation and input hashes are recorded in `ReusableCompilation.md` and its
linked build artifacts. Build-job and input counts are not counts of certified programs.
