Update: [RunGrouping.md](RunGrouping.md) records checked source-sequence regrouping in the
automatic frontend. It is an implemented alternative to an open-state dispatcher for mixed
exact runs: source execution, fuel sufficiency and ordered non-sequence nodes are checked,
and the actual parent allocator comparison remains mandatory. The open-state architecture
below remains a proposal; its historical status table predates this alternative.

Update: [CorpusDispatch.md](CorpusDispatch.md) records the generated measurement,
parameter-branch and `forRangeH` dispatch and shared saved-artifact/source-spec endpoints.
Four actual Shor constant-preparation gadget bodies now use these rules. The full open-run
and invariant-aware producer described below remains unfinished.

# A reusable structural compilation producer

Update: [GeneratedObligations.md](GeneratedObligations.md) records the implemented conservative
frontend. `ProductionFrontend.build` now constructs admissions automatically for its supported
closed regions, preserving whole coherent runs and using actual enclosing call/loop targets.
The clients no longer supply an admission tree. Open-run accumulation across arbitrary mixed
sequence boundaries remains unfinished; the full pending-state interface below is still a
proposal. The source-specification endpoints use the same previously proved semantic producer.

Update: [StructuralProducer.md](StructuralProducer.md) records the implemented
`ScopedPacketProducer.Checked` / `.produce` induction for exact runs, approximate Rz,
sequence, ascending loops, nested forward identity calls, normalization and checked allocator
equivalence. `ScopedProducedSpec` supplies one exact/approximate source-spec endpoint for every
admitted tree. The same generated `nparH` proof is reused across actual saved libraries;
Primer and DJ's saved quantum rows match, while the Shor variants expose explicit contract
and private-name differences. The whole `PendingDerivation` dispatcher proposed below is
still unfinished. The new frontend above now constructs the tree for its supported fragment.

Update: [LoopCalls.md](LoopCalls.md) records the implemented source-call bridge through all
three loop forms and resolved forward identity nested calls. `ScopedStructuralCall` lifts
produced ordinary/guarded body packets without a binder-free assumption. `ScopedRzLoopCall`
constructs a child packet internally for constant-operand Rz loops under explicit truncation;
its spec endpoint proves the real Primer `rzLadder` row under compound symbolic arguments.
Together with `ScopedCheckedCall`, these are completed restricted call producers. Recursive
semantic production is now shared by the structural producer above; automatic dispatch from
pending runs and synthesis-aware mixed runs remain the central next step.

Update: [GuardedCompilation.md](GuardedCompilation.md) records the implemented retained-control
contract, nonzero-error conditional rule, ascending guarded loops, structural source invariant,
and guarded writer source-spec transfer. The `cif` gap in the historical dispatcher table below
now concerns integration into the automatic producer, not the absence of generic composition
or frame rules. The full pending-run/call producer remains a proposal.

The remaining gap is orchestration of existing checked rules. It does not require another
whole-program correctness assumption or a second compiler. This note records the current
boundary; the whole-AST API below is a proposal, not an implemented theorem. Exact coherent
runs now also have a mechanical descending-loop producer in `ScopedCheckedRunLoops`: it
constructs every child packet from syntax checks and scalar bounds. `ScopedCheckedLoopSpec`
connects that producer to exact or approximate source proofs and to saved normalized files.

## Reuse the actual compiler derivation

`QParamPPM/PendingDerivation.lean:22` already defines the exact graph of
`Circ.toPPMPending`. `PendingDerivation.complete`, `.sound`, and
`toQParamPPMAST_iff_derivation` recover its structural children from successful compilation.
Both loop passes and the actual pending states are retained. Recurse on that derivation.

Do not recursively close every source `.seq` child. The real compiler
(`Descent/CoherentPPM.lean:690`) carries the open rotation run across sequence association and
flushes at a structural barrier or the final boundary. Closing individual gates would change
the merged output. The producer must retain a dictionary certificate for the open run until
the existing derivation reaches a flush.

`ScopedProgramComposition.Packet` (`:29`) already combines reader-independent source
execution, actual `AllocatedAs`, and the approximate region contract. Its constructors derive
parent quantum bounds, clean-resource preservation, frame and locality facts. However, the
packet does not contain the pending-compiler or resource-scoper provenance: `.correct` (`:103`)
and `.correct_resolved` (`:124`) still receive those syntax equations separately.

`QParamSpecPPM/ScopedPacketProducer.lean` now supplies the syntax-indexed semantic induction.
The next frontend should derive its admissions from the existing pending derivation while
tracking scoping/allocation evidence. It must not introduce a different language interpretation
or split maximal pending runs into independently compiled source gates.

## Proposed public shape

The following is an interface sketch; argument lists are abbreviated deliberately.

```lean
-- Proof-free context: environments, placement, fuel, and supported synthesis policy.
structure ProducerContext where
  -- Source and compiled gadget tables must be linked by checked compiler provenance.
  ...

-- A syntax-indexed family, with no BaseCom, density matrix, Packet, or lowering fields.
-- Includes local gate admission, backend admission, parameter/address bounds,
-- loop pitch/layout guards, call lookup/arity, and supported placement constraints.
def Obligations (ctx : ProducerContext)
    (h : PendingDerivation pin src emitted pout) : Prop := ...

-- Output only: operational provenance plus the semantic certificate constructed from rules.
structure ClosedResult (ctx : ProducerContext) (src : Circ) where
  raw scopedAST : QParamPPMAST
  width : GExpr
  after : Cursor
  Cp Cs : BaseCom ctx.dim
  J : DensityMat ctx.dim → DensityMat ctx.dim
  error targetAmp idealAmp junkAmp : ℝ
  compilation : Circ.toQParamPPMAST src = some raw
  scoping : ScopedCalls.inlineCallsScoped ... raw = some (scopedAST, width)
  packet : ScopedProgramComposition.Packet ... src scopedAST Cp Cs J
    error targetAmp idealAmp junkAmp

theorem produce_closed
    (h : PendingDerivation .empty src emitted pend)
    (ho : Obligations ctx h) : Nonempty (ClosedResult ctx src) := ...

-- Convenience wrapper computes the existing compiler and uses complete to get h.
-- A successful syntax check is an operational premise, not a correctness premise.
theorem produce_of_compile
    (hc : Circ.toQParamPPMAST src = some raw)
    (ho : ...) : Nonempty (ClosedResult ctx src) := ...
```

The internal recursion needs a pending-state version of this result. Its state must keep
separate the raw reserved-site counter, the compact preparation counter plus `ScopedCalls.AMap`,
and the record allocator `Cursor`. Positive T reserves three raw sites but prepares two;
negative T prepares three. Reuse `ScopedRunAllocation` rather than equating these counters.
`ScopedCheckedRunIntervals.layout` (`:62`) already derives the finite run obligations from
the real compact preparation count and four scalar region inequalities.

For parametric loops, `Obligations` must quantify arithmetic/admission requirements over the
bound index and source parameter precondition. A Boolean run check at one environment does
not prove all parameter instances. A frontend may reflect the syntax and generate these goals;
Lean checks their proofs. It must not reflect a whole semantic equation as trusted data.

The semantic summaries above are real-valued. To emit a reusable same-file annotation, add a
separate expression-summary result with `SExpr` error/continuity bounds and proved evaluation
inequalities. Construct sequence and loop recurrences from the packet rules and reuse the
existing ceiling/budget interfaces (`ScopedCheckedRunSpec.approximate_source_ceiling` for exact
runs with inherited source error). Returning a real bound alone is not automatic generation
of its parametric QParamSpecPPM expression.

## What can be dispatched, and what is missing

| Source constructor / boundary | Existing reusable rule | Remaining work for the producer |
| --- | --- | --- |
| Maximal exact run of skip/X/H/CX/CCX/Rz/controlled-Rz | `RunCertificateProducer.produce_uniform`; `CheckedRunCompilation.merge_inputs`; `ScopedCheckedRun.packet`; `ScopedCheckedRunIntervals.layout` | Accumulate the actual open run across `.seq`, then invoke the existing compact run rule once. Surviving merged rotations must pass `backendCheck`: closed depth at most three. No per-run matrix premise remains. |
| Sequence between completed regions | `ScopedProgramComposition.Packet.seq` | Thread provenance and exact cursors. The error is `L₂ * ε₁ + ε₂ * K₁`; amplification summaries multiply. Derive the actual `appS`/scoper equations instead of asking each client for them. |
| Ascending loop / `forRangeH` | `Packet.forRange`; `ScopedProgramLoops.Packet.forRangeH` | Produce the unconditional symbolic body allocator pin, including zero-trip loops; match compiler, scoper, and record-allocator pitches; discharge their capture/layout guards. Instantiate the child theorem under the bound environment. Preserve loop syntax. |
| Descending loop | `ScopedCheckedRunBackward.packet`; `ScopedCheckedRunLoops.forRangeDown` | Implemented for checked exact coherent bodies, with past preservation for actual command and junk derived internally. The producer constructs the unconditional allocator body pin (including zero trips), uses actual record pitches, and supports original or printer-normalized body syntax. Nested structural bodies and their automatic compiler/scoper provenance remain for the whole-AST dispatcher. |
| Parameter `ite`, data `embed` | `ScopedProgramBranches.Packet.ite` and `.embed` | Generate branch reservation/map-reset and hygienic embedding provenance. The scoper allocates disjoint branch intervals even though only one branch executes. |
| Forward gadget call | `SourceExecution.At.call_id` / `.call_placed`; corresponding Packet rules | Link actual source/target gadget lookup, arity, numeric source substitution, capture-avoiding target substitution, placement and fresh call scopes. The source rule explicitly excludes reverse names. The target scoper currently accepts identity or additive shift placement only. |
| Standalone symbolic Rz under explicit truncation policy | `RzTruncationPacket.packet`, `.compilation`, `.resolution` | Reusable now for that leaf: nonzero error and unit amplification are proved. This does not yet certify arbitrary unresolved rotations inside a mixed maximal merged run. Such runs need synthesis-aware local flush/fold production, without splitting at source-gate boundaries. |
| Measurement | `MeasurementPacket.packet` (`:39`) supplies the retained-record region/Packet adapter; `GidneyQftStagePacket.packet` (`:120`) already composes an actual H-plus-measurement stage from two packets | Mechanically dispatchable with scalar bounds: `dataOff + q.eval < D`, unshifted logical `r.eval < D`, and the private cursor between `D` and `M < dim`. It consumes no private record slot and has identity junk. Preserve the existing logical-record placement; source SSA freshness is an already-checked-source obligation, not inferred from this same-operation channel rule. |
| Runtime classical `cif` | `PendingCertificate.cif`; `RetainedConditionalFrame.frameClosed_on_classical` (`:92`) and `.conditional_retained_marginal` (`:109`) | Exact local retained-control correctness is proved, including a control correlated with retained data. The marginal theorem derives classicality of the conditional source output from branch projector locality, so it need not assume classical input. What remains missing is a generic invariant-aware whole-program Packet/producer rule: ordinary Packet demands an all-input frame contract, which conditional junk cannot satisfy on a retained coherent guard. |
| Reverse call, general quantum control, `prim`, arbitrary synthesis policy | Source/prepass and some local libraries exist | No whole dispatcher theorem links all these stages. The pending compiler itself refuses general `ctrl` and `prim`. Proving transformed-source equivalence and supplying checked synthesis rules is real work, not a frontend dispatch case. |

`PendingCertificate.Certificate` is useful internal reuse, but is not itself the wanted
automatic producer. Its `run` constructor still accepts a local dictionary equation,
`measure` accepts a local lowering fact, and `call` accepts a child certificate without binding
its body to the actual looked-up definition. The new producer must discharge these through
the existing local rule library and `SourceExecution`, rather than expose them to program users.

The smallest standalone addition would be a provenance-plus-packet sequence constructor
reusing `ScopedCalls.derives_app` and `Packet.seq`. It would remove repeated bundling but would
not close the central pending-run/loop/call orchestration gap. There is no justified one-lemma
whole-AST implementation to add at this checkpoint.

The measurement/conditional distinction is precise. `MeasurementPacket.packet` uses the source
interpreter's unshifted physical logical-record address; a program's namespace-to-physical record
resolution must already have occurred in the existing parser/placement stage. It does not prove
that this address is fresh or different from the measured qubit. Those conditions, plus a zeroed
record, are exactly the premises of `RetainedConditionalFrame.recorded_measurement_classical`
(`:50`) when classicality needs to be established. `.classical_of_fresh` preserves the invariant
through commands avoiding that record. For a conditional, `.conditional_retained_marginal_of_fresh`
already discharges branch projector locality from source freshness. The missing reusable step is
threading such supported invariants and future-resource facts through the producer's sequences,
loops, and calls, rather than assuming a whole-program classicality or correctness equation.

## Specification and reflection boundary

After producing `ClosedResult`, reuse `ScopedExactSpecTransport.compiled_spec` or
`ScopedApproximateSpecTransport.compiled_spec`. Source-spec proofs remain legitimate inputs.
The separate input/postcondition locality and written budget inequalities remain explicit
reviewable obligations; the approximation of an already-approximate source is not dropped.

`SpecErrorReflection.Reviewed` (`:18`) checks the emitted row recurrence and complete written
check labels. `ScopedReflectedSpecTransport` combines that with semantic transfer. Reflection
does not construct the compilation packet, and eight printed labels are not eight discharged
semantic columns. These endpoints establish the quantum assertion; outcomes, classical support,
and resource-column correctness require their own existing transfer/validation interfaces.

## Selected-gadget emission

A small selection wrapper is worthwhile, but a new emitter is not. The production script
`scripts/EmitQppmExamples.lean` already has `reachableUnits` (`:120`), `resourceFile` (`:129`),
reverse-gadget materialization, actual local compilation, transitive retained-call closure
checks (`:380–388`), shared source-clause extraction, and parser/renderer fixpoint checks.

Factor that shared assembly into a helper parameterized by source text/parsed file, selected
root gadget, per-unit explicit error annotations, and output selection. Preserve the selected
gadget plus its transitive callees and their specs/definitions; reject missing callees or rows.
Do not implement another slicer, renderer, resource recurrence, or compiler. A path-based IO
wrapper can then replace the hardcoded paths/unit in `GenerateMeasAdderMechanical`.
This reduces generation boilerplate but does not replace `produce_closed` or kernel proofs.

This audit changed no semantic declarations. Only obsolete RunCertificateProducer comments
about the now-proved symbolic exchange bridge were corrected.
