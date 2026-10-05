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

## Concrete examples

### Primer `nparH`

`Examples/Primer/NparHPin.lean` now reads the current SSA artifact and also pins the parsed
source gadget through the existing compiler and `toCircFresh` normalization to the existing
physical-cell proof. The symbolic loop is retained. `NparHApproximateSpec.lean` checks the
source/target clauses and obtains the target's zero-error quantum row from the existing exact
encapsulation proof, including successful lowering and a satisfiable source precondition.

The underlying exact proof models a shared measurement-ladder helper. This work does not turn
that semantic helper into a proof that every non-data VM allocation follows a fresh SSA policy.
That resource-allocation obligation must not be inferred from the quantum theorem.

### Primer `rzLadder`

`Examples/Primer/RzLadderCheckedCompilation.lean` is the strict same-file endpoint. Its
`qppm_compilation_def` reads the target specification and all eight declared obligations from
`primer.qppm`. `verified` proves their fixed interpretations using the existing source
theorem, local Rz rule and loop certificate. `artifact_spec` concludes the approximation row
for the printed target's actual interpretation. `Verified.frame_applied` separately states
that forgetting the resource wires leaves the corrected source data unchanged.

`Examples/Primer/RzLadderApproximation.lean` reads the actual source gadget and target gadget,
checks the existing compiler on the symbolic body, and reads the target spec directly from
`Examples/Primer/primer.qppm`. Its existing obligation is:

```text
ensures ... within ||.|| <= (n·synthEps[j+1])
```

The demonstrator uses the truncation policy already discussed in `SynthError.lean`: implement
an opaque requested rotation by `nop`. `QParamPPM/Synthesis.lean` supplies only these opaque
leaf implementations and then calls the existing `ppmDenote`. It preserves the enclosing
loop, calls, bounds, and parameter expressions. It is an explicit policy-relative
interpretation; this does not assert that an external production synthesizer uses truncation.

`RzDropApproximation.lean` proves the local estimate from the actual `BaseUCom.Rz` matrix and
the existing `Descent.ApproxError.rotationMat_sub_one_norm_le`, proves the necessary channel
contraction, and composes it with the clean-loop theorem. The source command in the result is
the existing `ExB.rzChainCom`, so `CorpusPrimer.rzLadder_correct` is used directly.

For source angle `−π/2^j`, the density-channel budget is `n · 2|−π/2^j|`. The explicit binding
`synthEps[k] = 2|−π/2^(k−1)|` makes the parsed `j+1` access give exactly that budget. The factor
two and the exponent shift are checked in Lean. This binding should not be confused with the
older scalar/unitary `SynthError.synthEps` bound.

The final theorem has successful source and policy-relative target denotations as conclusions,
together with source and target quantum specifications. It is parametric in `n`, `j`, the
data-wire address, and register dimension. The local channel theorem covers every full-register
input matrix, including entangled spectators. The parsed precondition is separately exhibited
at `n=1, j=3`, with a positive error budget. A further control proves that this admitted instance
changes the plus-state density, so it has nonzero semantic error. The policy consumes no auxiliary
resources.

`Examples/Primer/RzLadderCertificate.lean` additionally derives the actual parsed target row
through `StructuralCertificate.Derivation.sound`: its only semantic leaves are single
`Rz`-to-`skip` rules, and its loop case constructs the parent error from those leaves. It
does not assume the completed ladder bound.

`Examples/Primer/RzLadderPendingCertificate.lean` now instantiates the production pending
compiler endpoint itself. `RzDictionary.ideal_rz` proves the actual symbolic gate recipe,
including basis reversal and cancellation of its global phase. Its single-rotation truncation
certificate closes each body run. `Certificate.forRange` derives the ladder's error with both
actual compiler passes present; empty incoming and outgoing runs add no error. The combined
`certified_compilation` theorem invokes `PendingCertifiedSpec.compiler_correct`, supplies the
actual source and allocator pins, and concludes both raw and printed target denotations, the
derived full-register approximation, the reused source row, and the parsed target row. No
whole-ladder approximation theorem is used. Parameters `dim`, `q`, `n`, and `j` remain arbitrary
subject to `q < dim`; in particular the proof includes zero-trip loops.

### Repaired call capture and its negative control

`Audit/CompilationApproximation_2026_09_05/CallCapture.lean` retains the former defect as an
explicitly named legacy fixture:

```text
g(k) := for i in [0,2) { X(k) }
caller environment: i = 3
call g(i)

source elaboration: X(3); X(3)
legacy target:      X(0); X(1)
repaired target:    X(3); X(3)
```

The repaired production substitution avoids capture and preserves binder shadowing. The existing
inliner also protects symbolic placement offsets. A further source bug was repaired:
`Circ.instantiate` froze arguments but not a caller's placement map, so a callee's loop could
capture that offset. It now freezes free map parameters in the caller environment too.

The negative fixture proves the old quantum channels differ. Separate positive regressions pin
the repaired source elaborator, target inliner, allocator and `BaseCom` interpretations, then
prove channel equality for arbitrary caller wire values and dimensions. The concrete zero-error
identity-junk obligation now succeeds. `QParamPPM/Substitution.lean` checks all three loop forms,
nested binders and call maps, and proves freshness of generated binders.

This example has no ancillas, records, measurements, or synthesis. The `X` frame is actually
applied by the allocator. Freshness constraints and local frame correction therefore do not
remove the mismatch. Local gate correctness alone cannot prove an unrestricted call theorem.

The second substitution discrepancy, `g(k) := for k in [0,2) { X(k) }` called with `g(3)`, is
also repaired. See `Audit/CompilationApproximation_2026_09_05/CallRepair.md` for the exact source
call-step theorem migration: their placement equations now name the frozen map instead of
reasserting the demonstrated bug.

### Reverse calls

`ReverseGadgets.lean` materializes each demanded inverse from the reversed **source** body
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

## Earlier capsule validation on 2026-09-05

This section records the earlier checkpoint. The semantic extension and later corpus checks
supersede it; current results and scope are in
[SemanticTransfer.md](../Audit/CompilationApproximation_2026_09_05/SemanticTransfer.md) and
[PROGRESS.md](../Audit/CompilationApproximation_2026_09_05/PROGRESS.md).

The combined audit entry point is:

```text
lake build FormalRV.Audit.CompilationApproximation_2026_09_05.Verification
```

It imports the compiler and local-rule proofs, both signs of generic quarter/T capsules,
their data-frame closure theorems, the strict same-file Primer proof, substitution regressions,
and parser refusal controls. The final integrated build passed **3921 jobs**
(`verification-final-build.log`), with standard-axiom checks at the public proof endpoints.
The preceding 3913-job checkpoint is retained in `verification-build.log`.

Targeted Lake builds pass with `LEAN_NUM_THREADS=2`. The strict same-file specification proof,
source dictionary and initial physical library were checked together (3879 jobs):

```text
lake build FormalRV.Examples.Primer.RzLadderCheckedCompilation \
  FormalRV.QParamSpecPPM.MeasurementCapsule \
  FormalRV.QParamSpecPPM.FrameDictionary \
  FormalRV.QParamSpecPPM.XRotationCapsules FormalRV.QParamPPM.TInjectionPin
```

The log is `Audit/CompilationApproximation_2026_09_05/checked-final-build.log`. The supported
source dictionaries and general T branch/preparation/reset proofs were also integrated
(3854 jobs, `gate-t-integration-build.log`):

```text
lake build FormalRV.QParamSpecPPM.GateDictionary \
  FormalRV.QParamPPM.GenericTPhysical FormalRV.QParamPPM.FrameResourceSupport
```

The generic T capsule's four public entries passed direct main Lean checks
(`generic-t-capsule-main.log`). Its resource/prefix/allocation dependencies passed an integrated
3875-job build (`t-resource-allocation-integration-build.log`). The generic quarter library
passed 3861 jobs (`generic-quarter-capsule-main.log`). The shared
frame/conditional/record/strong-closure library passed 3859 jobs
(`local-capsule-integration-build.log`). The earlier source/call integration passed 3815 jobs
(`call-repair-main-build.log`), and the
strict parser/library integration passed 3847 jobs (`checks-library-build.log`). Direct Lean
checks additionally cover `GenericFrameCapsule`, `ConditionalCapsule`, `TRecordAllocation`
and `QuarterFrameClosure`. Exported proof gates accept only standard axioms.

`checks-artifacts-final.log` records 22 artifacts with 395 complete declaration sets.
`checks-clause-transfer-final.log` records exact preservation of source clauses for all 395
units. `checks-strict-spec-final.log` records 233 strict parses and five refused negative
controls, with 162 resource-only rows still refused. `ocaml-final-calls.log` records passing
call/reverse/substitution regressions; `ocaml-final-corpus.log` records 22 byte-identical
fresh OCaml compilations, zero differences and zero refusals.

Start at `PendingCertifiedSpec.compiler_correct` for the general compiler endpoint and
`PendingCertifiedSpec.spec_of_certificates` for source-spec reuse. For a completed parsed
example, use `RzLadderCheckedCompilation.artifact_spec`. The same-file obligation interpretation
is `CheckedCompilation.Verified.sound`, and its separate data-marginal endpoint is
`Verified.frame_applied`. These entry-point axiom audits report only `propext`,
`Classical.choice`, and `Quot.sound`.

This targeted validation does not claim that all unrelated examples or the unchanged false
DJ raw-syntax theorem build.


## Source-to-target semantic extension

The compiler now transports quantum postconditions, classical equations, and outcome probabilities with explicit approximation bounds. Start at [SemanticTransfer.md](../Audit/CompilationApproximation_2026_09_05/SemanticTransfer.md) for the combined theorem, same-file probability syntax, checked examples, and remaining scope limits.
