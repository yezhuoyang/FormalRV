# Calls containing parametric loops and approximation error

This extension supplies a reusable source-call bridge through all three loop forms and a
complete producer for calls to constant-operand Rz loops under the existing explicit
truncation policy. It reuses source substitution, local truncation, loop composition, scoped
allocation and specification emission. Existing public interfaces remain available.

## What a client supplies

`ScopedRzLoopCall.Checked` contains equations and decidable syntax obligations:

- Source and raw target lookup, matching formal parameters and exact argument count.
- Actual compilation of the source callee into the raw target callee.
- Actual synthesis-policy resolution of the target library and lookup in that library.
- Source and resolved target shapes after the real parameter substitutions.
- Absence of capture by loop binders, supported source calls and enough source fuel.

`ScopedRzLoopCall.packet` then constructs the quantum child packet itself. Its additional
inputs are free-variable checks and scalar wire/cursor bounds. A client supplies neither a
target quantum theorem nor a child packet. The source wire and exponent can be arbitrary
caller expressions, provided they do not depend on the callee's loop binder. The loop count
can also be symbolic, including zero.

`ScopedRzLoopCallSpec.exact_source` combines this packet with an already-proved source quantum
specification and the existing locality/budget inputs. `approximate_source` also retains an
inherited source allowance. Both use the ordinary `SpecErrorEmission.block` operation.

The compiler allowance in the existing density-matrix norm is

```text
compilerError = n * (2*pi / 2^k)
targetError   = compilerError + continuity * sourceError
```

The second term is omitted for an exact source row. The approximation endpoint explicitly
requires a continuity ceiling for the actual private-resource reset channel. The producer
does not silently discard either source error or the reset channel's factor.
Here `k` is the source `Rz` exponent; the compiled pending PPM rotation uses exponent `k+1`.
The saved specification therefore indexes `synthEps[k+1]`, not `synthEps[k]`.

## Actual saved example

`RzLadderCall.parsed_spec` reads both gadget libraries from the existing Primer artifacts
and uses their `rzLadder` gadget with compound symbolic arguments:

```text
rzLadder(m + 1, b + 2, h + 1)
```

It reuses `RzLadderApproximation.source_spec` for source quantum correctness. The new shared
producer supplies compilation, call substitution, policy resolution, scoping and the target
quantum proof. The conclusion is the quantum row already parsed from
`Examples/Primer/primer.qppm`, whose written tolerance is `n*synthEps[j+1]`.
The existing specification context binds that array entry to the actual channel allowance.
The raw PPM call and callee loop are preserved; policy resolution replaces each pending
rotation with the explicitly selected truncation implementation.

The example proves the compiler allowance is positive and checks an instance with three
iterations and exponent seven where it is below one. That instance satisfies the source
precondition and the full placement bound. Missing arguments and a capture-producing actual
argument are rejected by their respective checks.

This is a saved gadget quantum-row certificate under invocation. It does not certify the
Primer's whole top-level program, its independent resource/outcome columns, arbitrary
synthesis policies, or any complete Shor program. No new `.qppm` file is needed here: the
existing error-bearing row is used directly.

## Source structure and scoping

`SourceScopedSubstitution.elab_literalize` shows that symbolic substitution has the same
source elaboration as freezing the actual arguments in the caller environment. It handles
ascending, head and descending loops, and resolved forward identity-placed nested calls.
It reuses `EmbedMap.eval_cons_notFree` and `MapExpr_isId_subst` rather than reimplementing
expression or map semantics. Nested calls invoke the same callee with the same frozen
arguments and remaining fuel on both sides.

`ScopedStructuralCall.packet` and `guarded_packet` reuse this source bridge while preserving
the child packet's error, applied-frame and resource guarantees. These general composition
adapters take a produced child packet; the Rz call producer above constructs its child
internally. Actual target call scoping still uses `ScopedCallBoundary.inline_id`, with an
empty callee ancilla map and no private map escaping to the caller. VM indices start at zero.

The source hygiene check is sufficient, not complete. An argument mentioning a callee loop
binder is rejected by this proof path; that rejection alone does not establish that the
language's actual call execution is wrong. Reverse calls and nonidentity placements are
outside this source bridge. Source compatibility for nested calls is now proved, but a
general target producer recursively dispatching all nested bodies remains unfinished.

Compilation and parameter substitution can change rotation merging, so they are not assumed
to commute universally. This producer checks the actual substituted shapes and actual
policy-resolved library. General synthesis-aware merged runs need further shared machinery.

## Reproducing the check

The aggregate passed **9,091 jobs** on 2026-09-07 UTC. All **34 new theorem exports** passed
their standard-axiom guards. The final two-sided check at **20:19:06 UTC** matched all
**1,797 manifest inputs**, including **872 actual target dependencies**, with no mismatches,
unrecorded inputs or missing/rejected exports. The evidence is saved in
[LoopCalls.validation.json](LoopCalls.validation.json).

The combined target imports all seven new modules and the earlier DJ/Grover regressions.
Each new theorem export has a `#verify_clean` guard. Individual Lean logs are stored beside
this document. The prior 9,084-job checkpoint is preserved as
`ReusableCompilation.before-loop-calls.*`.

From the project root, refresh the existing private workspace with `snapshot_reusable.py`,
then run `lake --no-cache --rehash build
FormalRV.Audit.CompilationApproximation_2026_09_05.ReusableCompilation` there. After completion,
run `snapshot_reusable.py --verify` and `validate_checked_calls.py --milestone loop-calls` in
the checkout. The latter produces `LoopCalls.validation.json`, with both source hashes,
the aggregate build-log hash, accepted export names, and every detected mismatch.

The validation report distinguishes actual target dependencies from historical cache inputs.
Any private snapshot mismatch or changed actual target input fails the check. Build job and
theorem-export counts do not count certified programs.
