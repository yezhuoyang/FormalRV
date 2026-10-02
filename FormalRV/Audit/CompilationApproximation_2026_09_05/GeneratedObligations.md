Update: [CorpusDispatch.md](CorpusDispatch.md) extends this checkpoint with generated
measurement, parameter branches and `forRangeH`, plus common saved-artifact endpoints.
It certifies four actual Shor constant-preparation gadget bodies using the same infrastructure.
The historical scope and validation below describe the prior 41-export checkpoint.

# Generating the structural admission

`ProductionFrontend.build` constructs the admission tree from source syntax and the existing
compiler/scoper outputs. Its result contains the actual pending-compiler derivation, resolved
output, scalar/error summaries, generated conditions, and their assembly into the previously
proved `ScopedPacketProducer.Checked` interface. Clients no longer construct that tree.

`ProductionFrontendSpec` reuses the source-specification endpoints. Given a proved source row
and the generated conditions, it concludes the generated target quantum row for the actual
scoped interpreter. Approximate-source transfer retains compiler error plus a written
continuity ceiling times source error. This is the same existing specification emitter and
error semantics, not a second specification language.

## How the generator works

The generator reads `Circ.toPPMPending`, records its `PendingDerivation`, resolves the chosen
policy and invokes `ScopedCalls.inlineAt`. It selects a complete coherent run before trying
sequence dispatch. For structural nodes it recursively constructs drafts at the actual
resource cursors. Loop bodies remain symbolic; their generated conditions quantify over
every executed index. Counting and allocation still happen for zero-trip loops.

Calls and loops pass the enclosing target body to the recursive producer. This matters for
saved artifacts: the renderer changes statement association inside a body. Requiring that
body to equal a separately compiled intermediate would reject valid saved programs. The
frontend selects the original or normalized local run shape and proves its allocator
comparison against the actual enclosing body. An outer call's compiler/scoper equations
still pin the actual target; a preferred body is only syntax to check, never a proof premise.

Each completed region is compared with the actual parent output by running the existing
record allocator on both representations. The resulting `Circ` syntax and record bindings
must agree. The comparison is a generated syntax obligation, never an assumed quantum
equation. Failed compiler/scoper/allocator operations return `none`; successful generation
alone does not assert that the generated conditions hold.

The generated context keeps source definitions, compiled definition provenance and resolved
artifact definitions separate. Call conditions include actual lookup, matching parameters,
exact arity, compilation and capture checks. The existing local frame and fresh-resource
rules supply the semantic guarantees when these checks are proved.

The generated summaries include a Boolean marker with a proof of zero compiler error for
exact regions. It composes through sequences, loops and calls, avoiding expansion of quantum
amplification expressions merely to prove zero error. Nonzero Rz summaries retain their
parameter-dependent bound.

`qppm_reduce_conditions` unfolds only a generated condition goal before arithmetic proof.
It uses Lean expression reduction, skips proof terms and replaces the goal by a definitionally
equal expression. Final proofs still go through the kernel and standard-axiom guards.
It does not use `native_decide` or accept a reflected proposition without a proof.
`qppm_decide_true` recovers a reduced Boolean check's proposition and its existing decision
procedure, then applies `decide_eq_true`. It creates the proposition as a new proof goal;
it does not assert that the Boolean is true. This avoids instance-reconstruction problems
after reduction and leaves the arithmetic proof to the ordinary tactics.

## Client workflow

1. Supply the source, compiled and resolved libraries, synthesis policy, parameter environment
   and resource placement to `ProductionFrontend.build`.
2. Prove that construction succeeds, then prove the returned `draft.conditions`. The reduction
   helpers expose the syntax and scalar checks; the client does not assemble `Checked` nodes.
3. Invoke `generated.exact_source` or `generated.approximate_source` with the existing source
   theorem, source input-locality facts and the explicit specification budget.
4. Match the resulting emitted block against the parsed target quantum row, as demonstrated
   by `GeneratedNparHAdmission.parsed_spec`.

This reduces manual proof construction. It is not a benchmark claim about Lean runtime;
reduction of large generated terms can still take minutes.

## Scope and limits

The implemented dispatch covers skip, checked exact coherent runs, individually truncated
Rz leaves, compatible sequences, ascending loops and nested forward identity calls. Actual
output comparisons handle supported normalization and printed private-name differences.

This is conservative translation validation of closed regions. The generator records the
actual pending derivation at each region, but does not yet carry an open run across an
arbitrary split containing structural barriers. For example, a right-nested sequence can
place adjacent coherent leaves on opposite sides of a structural child boundary; independently
closed children may then differ from the parent's merged output. That comparison must fail
until open-run accumulation is integrated. Whole coherent sequences are kept together today.

Other loop forms, retained runtime controls, nonidentity/reverse calls and general synthesis
inside mixed merged runs still need dispatch. The generator returns semantic real-valued
summaries; it does not yet automatically synthesize every parametric `SExpr` ceiling needed
by the specification emitter. Source input locality and explicit error-budget inequalities
remain separate specification obligations.

Quantum-row proofs also do not replace independent printed SSA, outcome or resource-column
checks. In particular, an allocator that freshens repeated printed names is not evidence that
the saved artifact already follows the surface SSA convention. The prior corpus regression
still exposes LP2's repeated names and ShorLegacy's missing quantum contract.

## Validation

The new regressions are `GeneratedNparHAdmission`, `GeneratedRzAdmission` and
`GeneratedMergedRun`. They exercise the actual saved Primer quantum row, a nested-call
parametric error sum and a coherent sequence affected by the real merger. A zero-trip loop
with a missing callee is rejected. All **41 new exports** passed the standard-axiom guards,
and the aggregate passed **9,108 jobs** with remote caches disabled and full rehashing.

At **2026-09-08 02:59:20 UTC**, all **892 actual target inputs** matched the checkout and
private snapshot. All **1,901 private manifest inputs** matched as well. Two historical
checkout extras changed during the run: `Audit/CainXu2026/Semantic/SmallRows.lean` and
`Compile/LogicalProjectorExistence.lean`. Neither belongs to the target dependency closure.
The broad source check reports those two mismatches; the milestone validator retains them
and passes because all proof inputs match. Full evidence is in
[GeneratedObligations.validation.json](GeneratedObligations.validation.json).

The initial and first refreshed builds also passed Lean, but source freshness failed when
Cain–Xu and then Gidney source specifications changed concurrently. Both reports and their
snapshots are preserved. The final successful validation follows another snapshot and build
against the updated sources; no target-input mismatch was waived.

The prior 9,099-job checkpoint is preserved as `ReusableCompilation.before-frontend.*`.
Use the existing isolated snapshot/build/hash workflow; the new validator milestone is
`generated-obligations`. No saved `.prog` or `.qppm` artifact is rewritten by this frontend.
