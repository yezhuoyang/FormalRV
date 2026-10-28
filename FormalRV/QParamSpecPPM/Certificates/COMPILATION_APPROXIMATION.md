# Compilation approximation: checked proof path

This work extends the existing proof infrastructure. It does not introduce another quantum
language, another `BaseCom` interpreter, or a replacement for the existing compiler.

## What the statements mean

`Approximation.lean` extends `CleanLowering.LowersUpToJunkOn`:

```text
for every input ρ clean on W,
  ‖eval compiled ρ − J (eval source ρ)‖ ≤ ε · ‖ρ‖.
```

Here the norm is the existing matrix L2 operator norm. `J` accounts for the gadget's resource
outputs. The input-norm factor matters: the specification language permits unnormalized
inputs, including Primer's `|0⟩ + |1⟩`. This is a density-channel estimate, not a statement
that a scalar phase bound, unitary matrix bound, and state bound have the same value.

Zero error is proved equivalent to the existing exact clean-input relation. Existing exact
quarter-rotation and Hadamard capsules therefore remain usable. Those capsules include the
conditional Pauli corrections in their local denotation; their conclusion has no outstanding
data-frame correction for the caller to discharge. The existing `ToCirc` interpretation of
`frameP` is used. An uninterpretable frame is not treated as an identity.

Composition reuses the existing cleanliness and junk-commutation conditions. If a compiled
prefix amplifies input norms by at most `K₁`, and the second ideal channel with its junk has
Lipschitz bound `L₂`, the two local errors compose as

```text
L₂ · ε₁ + ε₂ · K₁.
```

The loop theorem applies this recurrence to a symbolic family of local capsules. The additive
corollary requires proved bounds `K = L = 1`; it does not silently assume that measurement or
reset channels are contractions in this norm. Data wires may recur across iterations. Required
fresh-resource cleanliness and its preservation are explicit premises.

## From local rules to the actual pending compiler

`PendingApproximation.lean` supplies the invariant for the existing pending-run compiler:

```text
‖ideal(pout)(eval prefix ρ) − J(eval source (ideal(pin) ρ))‖ ≤ ε · ‖ρ‖.
```

The intermediate residual remains ideal when two recursive steps compose. It is not flushed
at a sequence boundary and is not charged twice. `ideal` uses the existing `RotN.denoteSeq`
and `Dictionary.revPerm` basis conversion, because the rotation and `BaseCom` representations
order their basis bits differently. Physical wire labels are unchanged.

The checked proof path has four parts:

1. `RunDictionary.lean` encapsulates local source-gate identities. A gate extends the pending
   ideal rotation list and emits no physical command. `RotMergeSoundness.lean` proves the
   actual `mergeCliffords` implementation preserves that list's matrix from its local algebraic
   laws and the grounded commutation obligations for symbolic distinct-wire decisions.
2. `FlushCertificate.lean` derives the emitted run's approximation from individual surviving
   rotation implementations. Its bound includes the local software-frame correction. The
   merger theorem connects that bound to the unoptimized residual at the flush boundary.
3. `PendingDerivation.lean` is an exact graph of `Circ.toPPMPending`, with soundness and
   completeness for successful compiler execution. `PendingCertificate.Certificate.graph`
   and `.sound` prove, by induction, that local certificates follow this actual graph and
   compose their error bounds. The constructors cover sequence, measurement, conditional,
   embedding, parameter branch, all three loops, and calls. Calls carry finite closed proof
   subtrees; no numerical approximation of a complete call is supplied as an oracle. Both
   loop compilation passes are recorded, including for zero-trip loops.
4. `PendingCertifiedSpec.compiler_correct` connects this induction to the actual execution
   adapters. It derives successful compilation and the completed approximation; neither is
   a whole-program hypothesis. It requires a source `SourceAt` pin through the existing
   elaborator and `Circ.toBaseCom`, and a target `Realizes` pin through existing synthesis,
   call inlining, and allocation. These compare each interpreter with its own command model,
   rather than assuming the source channel approximates the target channel.

`ContextualAllocation.lean` supplies the target pins while threading the allocator's exact
record counter and classical binding map. It also accounts for call-inlining fuel: a real
sequence node consumes a level, while a `nop` removed by `appS` does not. Successful allocation
does not itself establish disjoint resource lifetimes or SSA.

This is certificate soundness. It is not certificate completeness for every successful
compilation. In particular, a call proof subtree is not linked to a name merely by being
present: the source and target execution pins must validate its instantiated command models.
The call-capture regression below demonstrates why those pins are necessary.

## Reusing the source specification

`ApproximateSpec.lean` reads the existing `SpecBlock`, `Assertion.err`, `SExpr.evalF`, and
`underBinders`. It does not restate the target assertion in a second specification language.

The approximate quantum postcondition asks for proximity to an exact output satisfying the
existing writer/general-ket predicate. The transfer theorem supplies the actual proved source
output as that witness, optionally after a resource-junk map proved invisible to the assertion.
`SameClauses` checks the preserved binders, precondition, input, output ket, classical clauses,
and outcome clauses. Its equality of classical/outcome clauses is not itself a proof of those
separate columns.

The target file's `within` expression supplies the budget. Its context supplies real-valued
error arrays explicitly. The error-input guard checks the supported bound expression's scalar,
array, amplitude and index inputs; imaginary and negative bounds are rejected. `ErrorInputs.lean`
reuses the existing expression syntax. Bounds involving function calls are conservatively
refused until definition-resolution and fuel-coverage certificates are available. This guard
does not establish well-formedness of every pre/postcondition or transitive specification
definition: those use the existing source/specification semantics and require their own checks.
Absence of `within` is proved equivalent to the
existing exact quantum predicate, so the old exact proofs are reused unchanged.

The original quantum-only theorem does not certify resource counts, outcome probabilities, or
classical-register equations. Those remain the existing separately stated spec columns.

`ApproximateObligation.lean` connects these transfer rules to successful `Circ.toBaseCom` and
`ppmDenote` results, with a policy variant using the same existing interpreter. Its parameter
context must agree with execution and cover referenced program arrays. Refusal controls prove
that `none` cannot certify a program at an admitted parameter point. These general transfer
rules take local/composed capsules as premises; the examples below discharge their own capsules.

`PendingCertifiedSpec.spec_of_certificates` discharges the approximation component by the
pending-certificate induction and reuses the already proved source quantum row. Its
`conditions` retains the target's parsed binders, error expression, clean-input obligation,
and junk invisibility. The certificate's derived error must fit that parsed budget. An arbitrary
map called `J` cannot justify a data-frame error invisible to no one: invisibility to the
specified postcondition remains an explicit obligation. A stronger statement about every
data observable requires the corresponding resource-only junk condition.

The quantum assertion and budget remain in the original `.qppm` file, written as specification
clauses only. A spec block carries no `verify` lines: `verify` is not specification syntax, and the
reader rejects it (`CompilationChecks.read`).

The verifier fixes the compilation obligations itself: every compilation proof demands all eight
of `CompilationChecks.all`, whatever the artifact says. Their meanings are
`CheckedCompilation.meaning`, using the existing definitions above. In order, they demand:

1. the proved source row;
2. agreement and coverage of execution parameters;
3. successful actual compilation and source/target interpretation;
4. an inductive local certificate under the parsed binders;
5. clean quantum resources at entry;
6. resource-only junk and an applied data frame at exit;
7. a well-formed parsed budget bounding the certificate error;
8. preservation of the source clauses.

The properties these obligations establish about the program are the spec's explicit clauses:

- the `assumes` state, which covers the ancilla pool;
- the `ensures … within ||Tr_anc(.)||_1 <= E` bound;
- the `outcomes` bound.

The frame clause uses the existing `forgetRest` operation to require preservation of the complete
data register declared by the placement contract. It also checks cleanliness of the source output
and the existing row-specific junk invisibility. Calling a map `junk` is not sufficient.

`SpecParse.checkedBlockOf` refuses a spec block that contains a `verify` line. `qppm_compilation_def` reflects the row, its definitions, and its obligations
from one file. `CheckedCompilation.Verified.sound` consumes proofs of all eight meanings and
derives the target quantum specification from certificate induction and the source proof.
Actual proof terms and their symbolic resource/allocator witnesses remain Lean terms; the
declarations are their explicit QParamSpecPPM interface, not serialized Lean proof terms.

Both emitters write these clauses. `scripts/lean_checks/CheckQppmCompilationChecks.lean --write` adds them
to existing artifacts without recompiling bodies or respelling parameters. This matters because
the Lean emitter and OCaml compiler still differ in resource-layout fixes. The migration checks
every unchanged AST/resource column and every unchanged source assertion and budget. It added
394 sets across 22 artifacts. The subsequently materialized `!rev!andChain` adds one more set,
for 395 total. Only 215 rows carry source `assumes` and `ensures`; compilation does not invent
a source proof for the other 180 rows. The strict same-file parser accepts 233 rows and refuses
the 162 resource-only rows lacking `requires`. These are parsing/declaration checks, not 233
completed quantum proofs.

## Concrete example: Primer `rzLadder`

The demonstrator uses the truncation policy already discussed in `Surface/SynthError.lean`: implement
an opaque requested rotation by `nop`. `QParamPPM/Synthesis.lean` supplies only these opaque
leaf implementations and then calls the existing `ppmDenote`. It preserves the enclosing
loop, calls, bounds, and parameter expressions. It is an explicit policy-relative
interpretation; this does not assert that an external production synthesizer uses truncation.

`Examples/Primer/RzDropApproximation.lean` proves the local estimate from the actual `BaseUCom.Rz` matrix and
the existing `Descent.ApproxError.rotationMat_sub_one_norm_le`, proves the necessary channel
contraction, and composes it with the clean-loop theorem. The full-register estimate and
contraction (`dropRz_error_at`, `rz_channel_lipschitz_at`, from `rz_matrix_at`) are in
`GateDictionary/RzDictionary.lean`, beside the Rz lowering rule that also uses them. The source
command in the result is the existing `ExB.rzChainCom`, so `CorpusPrimer.rzLadder_correct` is used
directly.

For source angle `−π/2^j`, the density-channel budget is `n · 2|−π/2^j|`. The explicit binding
`synthEps[k] = 2|−π/2^(k−1)|` makes the parsed `j+1` access give exactly that budget. The factor
two and the exponent shift are checked in Lean. This binding should not be confused with the
older scalar/unitary `SynthError.synthEps` bound.

## Reverse calls

`Surface/ReverseGadgets.lean` materializes each demanded inverse from the reversed **source** body
before local lowering. The PPM inliner resolves its exact `!rev!` name; reversing a lowered
measurement/preparation sequence is not a source inverse. The Lean reader now parses
`uncompute g(...)` as that marked name, retaining placement and subsequent instructions.
The OCaml emitter follows the same construction and refuses unsupported reverse bodies.
The emitted inverse receives its own obligations; a forward state contract is not inherited
as an inverse contract. The Grover artifact regression checks that the original program and
gadgets remain unchanged and every emitted inverse call resolves.

## Checked local rule library

`GateDictionary.certified_run` covers every supported production run leaf: `skip`, X, H,
Rz, CX, CCX and controlled Rz. Its hypotheses are evaluated address bounds and distinctness,
not a supplied semantic identity. The proof handles symbolic environments, arbitrary register
dimensions, unsorted CCX operands and full input matrices. The only errors enter when pending
rotations are physically implemented. `MeasurementCapsule` adds the ordinary measurement leaf,
with actual source elaboration and target allocator pins and zero error.

`GateDictionaryPauli` connects arbitrary distinct X/Y/Z products to the existing rotation
matrix representation. `FrameDictionary` proves the actual emitted Pauli frame channel,
including cancellation of the Y implementation's global phase. `BuiltinRotationCapsules`
provides phase deletion, Z frame and both signs of Z quarter rotation; `XRotationCapsules`
provides the positive X quarter rotation. Their allocation statements thread the actual cursor.

`GenericFrameCapsule` closes the frame rule for every distinct data-Pauli product and either
sign. Its `idealRotation_data` is the shared arbitrary-angle dictionary for frame, quarter and
T capsules: it uses the actual symbolic evaluator and sorter and returns the rotation about
the actual full-register frame matrix. No ideal interpreter is added.

`PauliLadderConjugation`, `PauliBasisConjugation`, their production circuit pins and
`PauliMeasurementChannel` prove arbitrary mixed X/Y/Z measurement through the existing
basis changes, CNOT ladder, recorded measurement and inverse traversal. The parity helper is
required clean; arbitrary spectator entanglement is allowed.

`GenericQuarterPhysical` and `GenericTPhysical` reuse the old local operator identities and
the old `qrJunk` witness, lifting the complete recorded branch sums to full input matrices.
Reset and magic-state preparation are included. `ConditionalCapsule` accounts for the
conditional quarter's resource output in a T injection: the untaken branch keeps its original
resources. Its conditional-junk locality theorem lets a later data rotation pass that resource
channel without assuming an enclosing T-circuit equality.

`QuarterFrameClosure.quarter_frameClosed` proves the stronger data-marginal condition for
any declared data list disjoint from the gadget's resource wires. Its reset ancilla may start
dirty or entangled; only the reset record must start clean. This matches the actual emitted
reset and avoids imposing an unnecessary clean-ancilla assumption.

`GenericQuarterCapsule.quarter` and `quarter_allocated` connect the completed physical proof
to the actual `RotSym`, `rotToPPM`, symbolic allocator and `FlushCertificate` for either sign.
Their remaining inputs are address bounds, wire separation and clean-resource requirements;
no quantum correctness premise is left for the enclosing quarter gadget. The generic frame
and quarter libraries are integrated, including arbitrary parameters and full input matrices.

`ConditionalFrameClosure.frameClosed` proves the corresponding retained-data result for a
conditional child resource map. Its `preserves_clean` theorem keeps future resources clean;
the guard record is excluded from the data and future resource pool explicitly.

`GenericTCapsule.positive`, `.negative` and `.t_allocated` complete the depth-three library.
They connect the actual symbolic ±π/8 rotation to the production injection, including its
nested physical quarter gadgets and exact allocator cursor. The positive resource map is
`conditionalJ firstOutcome quarterJunk ∘ prefixJunk`; the negative map additionally composes
the final quarter's junk. `TFrameClosure` proves retained-data closure for both maps from
explicit data/resource separation and clean reset records. The capsule proofs derive every
quantum channel identity; their remaining inputs are parameter/address and clean-resource
conditions, not the correctness of the enclosing T gadget.

`TInjectionPin` checks the complete symbolic allocator expansion of both signs of injection.
The positive injection allocates six internal records. The negative injection allocates nine,
including its additional negative quarter rotation. These statements include the conditional
physical quarter gadget, not a fictitious zero-resource software correction. Internal symbolic
measurement names and physical record slots are deliberately distinguished.
`TRecordAllocation` additionally proves the parametric arithmetic: local records are distinct,
the first record has relative index zero, every local slot is below the next cursor, and the
cursor advances by six or nine for the two injection signs. These local facts do not certify
the disjointness of every allocation across an arbitrary program's loops and calls.

## Scope and remaining compiler obligations

These are compositional proof rules and completed concrete compiler/spec instantiations.
They are not a theorem that every result of `Circ.toQParamPPMAST` is correct. In particular:

* Arbitrary synthesis implementations still need their local semantic and resource proofs.
* The general pending invariant, structural certificate induction and complete supported source
  gate dictionary are checked. Physical rotation implementations additionally require their
  local capsule, resource placement and interpretation pins.
* Successful call resolution, placement, resource disjointness, and real budget interpretation
  remain necessary at each applicable boundary; syntax preservation alone proves none of them.
  The legacy capture examples explain why these checks cannot be inferred from gate correctness.
* `Verified` is relative to its supplied source, target, specification and retained-data list.
  The strict macro binds checks/spec/definitions to a single file block; separate artifact pins
  must identify its program body and complete data region. `Witness.data` is not automatically
  checked against every declared data wire. The Primer proof supplies actual artifact pins and
  retains the entire register, so its frame claim cannot omit a data wire.
* The eight clauses do not comprehensively validate all specification inputs, transitive
  definition dependencies or evaluation fuel. Source-gadget input coverage beyond raw syntax
  also needs separate validation. The theorem assumes the source specification as proved;
  it does not establish universal nonvacuity or eliminate every implicit-zero interpretation
  in the older specification evaluator.
* The old `DJ.ArtifactIsTheCompilation.dj_artifact_is_the_compilation` raw-syntax statement is
  false for the current fresh-record artifact. It was left unchanged. Its parsed data was moved
  to `DJ/ParsedArtifacts.lean`, retaining the exact declaration names, so data consumers can
  build without relying on that false statement.

The new proof modules use no `sorry`, custom axioms, or `native_decide`. Entry-point axiom
checks are included in the Lean files. Rebuild the targeted example modules after refreshing
external-file parse dependencies: Lake does not automatically track `.prog`/`.qppm` reads.

Start at `PendingCertifiedSpec.compiler_correct` for the general compiler endpoint and
`PendingCertifiedSpec.spec_of_certificates` for source-spec reuse. The same-file obligation
interpretation is `CheckedCompilation.Verified.sound`.
