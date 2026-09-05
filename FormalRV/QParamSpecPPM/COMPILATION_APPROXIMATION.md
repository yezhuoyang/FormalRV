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

The target file's `within` expression supplies the budget. The context supplies real-valued
error arrays explicitly; missing scalar, array, amplitude, or index inputs, imaginary bounds,
and negative bounds are rejected. `ErrorInputs.lean` reuses the existing expression syntax and
does not evaluate numbers. Bounds involving function calls are conservatively refused until
definition-resolution and fuel-coverage certificates are available. Consequently an unknown
definition, a hidden missing array, or exhausted fuel cannot be accepted as a zero budget.
Absence of `within` is proved equivalent to the
existing exact quantum predicate, so the old exact proofs are reused unchanged.

The quantum transfer theorem does not certify resource counts, outcome probabilities, or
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

The human-readable quantum assertion and budget remain in the original `.qppm` file. The
proof certificates and their adapter/cleanliness lemmas are Lean artifacts; this work has not
implemented a printer that emits every certificate side condition into QParamSpecPPM text.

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

`Examples/Primer/RzLadderApproximation.lean` reads the actual source gadget and target gadget,
checks the existing compiler on the symbolic body, and reads the target spec directly from
`Examples/Primer/01_primer.qppm`. Its existing obligation is:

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

### Negative control: call argument capture

`Audit/CompilationApproximation_2026_09_05/CallCapture.lean` checks a real compiler defect:

```text
g(k) := for i in [0,2) { X(k) }
caller environment: i = 3
call g(i)

source elaboration: X(3); X(3)
target execution:   X(0); X(1)
```

Both the gadget and call are pinned to the actual compiler. The source evaluates the argument
in the caller's environment before substitution; the target substitutes the raw expression,
which the callee's loop captures. Actual fresh allocation and both `BaseCom` denotations are
checked. On the all-zero four-qubit input, the probability of `0000` is one in the source and
zero in the target. `quantum_channels_differ` proves the channels differ, and
`zero_error_rejected` rules out the zero-error, identity-junk lowering relation on clean `[]`.

This example has no ancillas, records, measurements, or synthesis. The `X` frame is actually
applied by the allocator. Freshness constraints and local frame correction therefore do not
remove the mismatch. Local gate correctness alone cannot prove an unrestricted call theorem.

The same file checks a second substitution discrepancy: for `g(k) := for k in [0,2) { X(k) }`,
even `call g(3)` differs. Source substitution respects the loop's shadowing of `k`; target
substitution replaces its bound uses. The source capture conditions and substitution lemmas
already in `QParam/Ex5_CallCapture.lean` can be reused when proving valid call execution pins.

## Scope and remaining compiler obligations

These are compositional proof rules and completed concrete compiler/spec instantiations.
They are not a theorem that every result of `Circ.toQParamPPMAST` is correct. In particular:

* Arbitrary synthesis implementations still need their local semantic and resource proofs.
* The general pending invariant and structural certificate induction are checked. Instantiating
  the single-gate dictionary and emitted rotation library for all required multi-qubit gadgets,
  and discharging their allocation and interpretation pins, remains necessary.
* Successful call resolution, placement, resource disjointness, and real budget interpretation
  remain necessary at each applicable boundary; syntax preservation alone proves none of them.
  The verified capture examples show that some currently successful compilations are wrong.
* The old `DJ.ArtifactIsTheCompilation.dj_artifact_is_the_compilation` raw-syntax statement is
  false for the current fresh-record artifact. It was left unchanged. Its parsed data was moved
  to `DJ/ParsedArtifacts.lean`, retaining the exact declaration names, so data consumers can
  build without relying on that false statement.

The new proof modules use no `sorry`, custom axioms, or `native_decide`. Entry-point axiom
checks are included in the Lean files. Rebuild the targeted example modules after refreshing
external-file parse dependencies: Lake does not automatically track `.prog`/`.qppm` reads.

## Validation on 2026-09-05

Targeted Lake builds passed with `LEAN_NUM_THREADS=2` for the earlier approximation endpoint,
both parsed Primer examples, and the new certificate infrastructure. The latest checked
general endpoint is:

```text
lake build FormalRV.QParamSpecPPM.PendingCertifiedSpec
```

The log is `Audit/CompilationApproximation_2026_09_05/pending-spec-build.log` (3811 jobs).
The actual pending-certificate example also passed:

```text
lake build FormalRV.Examples.Primer.RzLadderPendingCertificate
```

Its log is `pending-example-build.log` (3859 jobs); all four entry checks accept only standard
axioms. `rz-dictionary-build.log` records the five checked local dictionary/flush entries.
`structural-final-build.log` records the checked structural `RzLadderCertificate` example and
the supporting run, flush, allocator, and compiler graph modules. The earlier parsed-example
build is retained in `build.log`. The capture regression passes `lake env lean`, recorded in
`call-capture-check.log`, including thirteen clean-verifier entry checks.

Start at `PendingCertifiedSpec.compiler_correct` for the general compiler endpoint and
`PendingCertifiedSpec.spec_of_certificates` for source-spec reuse. For a completed parsed
example, use `RzLadderPendingCertificate.certified_compilation`. These entry-point axiom audits report
only `propext`, `Classical.choice`, and `Quot.sound`.

This targeted validation does not claim that all unrelated examples or the unchanged false
DJ raw-syntax theorem build.
