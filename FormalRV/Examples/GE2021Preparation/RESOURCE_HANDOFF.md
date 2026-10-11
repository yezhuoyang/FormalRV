# GE2021 preparation resource handoff

Scope is SysProg resource correctness. Quantum-state correctness is a separate QEC/compiler
workstream. This file is a preparation fragment (the first two active `cPrepMasked` operations),
not the entire paper gadget or Shor algorithm. Machine assumptions remain fixed.

## Current preparation compilation path (2026-09-17)

Use `../GE2021PreparationShared` for current compilation of this same QEC fragment.
Its explicit helper contracts keep the 27 extraction rounds as calls under loops,
and expose borrowing, private space, pending records and local routing in the SysProg text.
The independent VM reports 1,358 qubits and 11,396,320 ns. The large Lean preparation
certificate remains open; the old 166,868-operation flat listing below is reference evidence,
and its old program-only specification no longer supplies all production compiler contracts.
Do not resume a giant flat lifetime replay or claim the new hierarchical artifact inherits
the old artifact's complete certificate. See the shared example's README.

## Complete paper-component checkpoint: cPrepConst

`Examples/GE2021Const` now has a complete, exported and independently imported resource
certificate for the actual GE2021 `cPrepConst` body at `addBase=0, cst=5, n=3, dataBlocks=3`.
The input retains all three loop nodes and the distance-27 code. Its fixed machine is copied
from `SystemPaperInputs/components/GE2021Surface27/input.machine`. The exact bounds are
2,187 qubits and 120 ns for the admitted schedule, and 2,187 qubits / 40 ns for every admitted
retiming/reordering. The lower-bound class is explicitly inhabited by the compiled schedule.
This is a whole constant-preparation gadget at a finite witness, not the larger preparation
fragment described below, an arbitrary-width family, or an entire Shor certificate.

The resource VM refuses the committed `GE2021Const/cPrepConst.sysprog` (`GADGET_BUDGET`): it
charges the gadget the hull of the data qubits it touches, 2,161, against the declared `n * 27`.
The generator `compiler/test/ge2021_component.ml` preserves the original body, scalar formals
and totals. The new canonical rules are `UniformCallSpecifications`, `ClosedCallMemoryOne`,
and `LifetimeSelectionReturn`.
Caller memory uses a closed-call theorem with arbitrary register width; selected physical
lifetime proofs check only the 54 touched leases while retaining 2,133 foreign live leases.
`ResourceCertificateCommand` also rechecks the existing repeated-call, concurrent-extraction
and segmented-primitive paths. The proof command still materializes finite primitive witnesses;
do not use it to unroll complete paper loops or claim universal compiler scalability.

The next actual paper gadget, `Examples/GE2021Readout`, now compiles with parametric decoder
input service. Its atomic 19,656-bit job takes 102,375 ns transfer plus the unchanged 12,000-ns
compute latency. The compiler, Lean model and independent VM share that explicit timing form;
`Examples/SizedDecode` supplies small machine-sensitive checks. The decode stays coupled and
retains its source round count. Bounded route/gate groups now close the routing blocker on
the unchanged machine. Idle maintenance calls the same optimized extraction implementation
instead of repeating its primitive body. The resource VM validates the full three-iteration
readout: 2,871 peak qubits and a run-time bound of 116,787,945 ns, the call-reservation horizon,
with at most 1,645,782 physical instructions (the VM's bound, which counts optional branches).
The former unshared implementation took 491,218,545 ns.
`RoutingLadder` and `SharedMaintenance` have six complete small Lean certificates. The full
readout Lean certificate remains open. `GE2021Round` isolates its
6,085-operation extraction/decoder leaf for proof reuse; do not expand all readout iterations.

## Primary scalability requirement

Preserve loops and named gadget calls in the compilation and resource-proof pipeline. Do not
unroll a paper loop or inline a callee to discharge its caller's obligations. The existing large
trace is a reference checkpoint; completing its replay is not a prerequisite for compositional
paper verification. Do not resume the stopped full-trace lifetime runs as the next milestone.

Prove each parameterized gadget contract once against its own implementation and machine input.
Its interface must specify borrowed and returned ownership, private qubit peak, factory workspace
and release, completion, protocol obligations at entry/return, and reservations for all six service
axes. Borrowed qubits remain exclusive for the whole call interval. A caller checks interface
preconditions, identity separation, dependencies and simultaneous reservations, without inspecting
the callee body. Outstanding jobs or records must be explicitly transferred or closed at return.

Reuse `CallMemoryClosedFamily.certificate` and `ClosedCallMemoryFamilies.certificate`: these
already compose iteration families by induction. Their list denotations do not require evaluating
every iteration. Connect the existing source, protocol, SSA and service composition rules to the
same hierarchical contracts; a memory certificate alone is insufficient. Loop invariants carry
ownership, readiness and fresh identity frames, and express bounds symbolically in the trip count.

The compiler's `resource_schedule.compact_loop` retains supported symbolic and literal loop
spines. Literal bounds no longer bypass that path. Inside other bodies, however,
`collect` traverses concrete iterations and computes summaries per actual gadget argument tuple.
`check_affine_frames` also traverses local loops and callee bodies. These are remaining analysis
dependencies to replace with parameterized summaries; preservation of output syntax alone does
not establish scalable compilation. Keep source links and rejection checks when replacing them.

`Examples/HierarchicalScalability` now checks reuse of existing source-linked nested resource
theorems at 10^9 by 10^9 iterations. Small and large nested instances both have 23 proof-body
nodes. Six guarded machine variants also reuse their named-call proofs at 10^9 iterations.
These are existing parametric theorems, not newly expanded proofs. The node counts measure
per-instance proof bodies, not total compiler or elaborator complexity.

The next integration target is parameterized interface inference inside compound callers and
callees, including loops with changing private frames and returned outputs. Keep the same local
proofs behind each call; do not create per-iteration declarations or duplicate callee bodies.
Keep all six capacities and operation latencies in the obligations.

The concrete extraction scheduling regression now passes at 17,400 ns. The compiler carries
local syndrome readiness summaries across opaque calls; a parent consumes nested summaries.
`QParamSpecSys/DecodeResponsePorts` proves completeness, clock transport and boundary response
rules, including arbitrary old/new call origins. `Examples/DecoderPorts` binds small actual
leaf/wrapper declarations to these rules and audits different measurement latencies plus an
ordinary-resource-valid but response-invalid decoder queue. This supplements all other local
contracts. Closed producers without private allocation or qubit returns can now be paired with
their decoders; a one-decoder nested example improves from 7,000 to 5,500 ns without extending
response age. Automatic source-linked certificate production, imported/conditional record ports,
and pairing involving allocation/return transfers remain open. The old isolated failure is
historical; do not reproduce it by weakening the boundary checks.

Upper bounds require a concrete admitted hierarchical schedule. Lower bounds need separate
causal and mandatory-work contracts valid for every permitted schedule; do not turn an upper
reservation into a mandatory-work claim. This requirement applies to all three papers.

## Reuse these checked inputs

- `Trace.source` links all 166,868 instructions to `LinkedInput.program`.
- `LinkedInput.machine_bound` binds the exact machine; `program_budget` reads 1,457 qubits and
  9,813,580 ns from the authored contract.
- `Work.exact_work` checks all six canonical service-work totals.
- `Timing.timed`, `Timing.completion`, `Timing.within_authored_time` check durations and horizon.
- `LowerBounds.every_schedule` proves 729 qubits and 9,743,500 ns for any independently admitted
  retiming/reordering. `every_machine_schedule` keeps the six capacities explicit.
- `SchedulingGap.relative_to_every_schedule` bounds the recorded completion by 1.0072 times
  every admitted candidate's completion. Feasibility of the recorded schedule is still required
  before calling this an approximation guarantee for its scheduling.
- `Service*.checked` checkpoints and `Services.all_services` cover simultaneous services on the
  complete trace. Rebuild them after input or proof changes.
- `ChunkInputs`, `ChunkBounds`, and `SweepControls` give complete small text examples, explicit
  admitted witnesses, upper/lower bounds, bandwidth sensitivity and cross-chunk overlap tests.
- `LocalAdmission` adds all-instruction support, factory-contract and declaration-bound proofs,
  plus explicit witness, width closure and timing-header checks.

Candidate numbers, interval JSON and sweep cursors are not assumptions: their original equations
are checked.

## Deferred admission of the expanded reference fragment

These are open obligations for the existing reference trace, not the primary paper-proof plan.

1. Build the canonical lifetime certificate and its peak, using `CallMemoryAssembly` and
   `PrimitiveCallMemoryConverse`/`PrimitiveFileAdmission.lifetime`. Avoid a second memory model.
   The standalone input has no borrowed initial qubits and returns every ancilla. Its 729-qubit
   block return is operation 166863; four operations follow it. The expected peak is 1,457.
   The shared `LifetimeSelection` / `LifetimeSelectionAssembly` infrastructure now also supports
   local block proofs that retain untouched leases without scanning them in every transition.
   `Examples/ScalableLifetimeSelection` independently checks four complete text programs, including
   a 194-instruction resident-workspace example (ordinary local peak 1, foreign allocation 100,
   exact global peak 101), machine variants, lower bounds and refusal controls.
   `Lifetime.lean` applies this mechanism to the large trace;
   require a successful export and fresh independent import before counting it as closed.
   The final lifetime clock is 9,801,580 ns; the last decoder finishes at 9,813,580 ns. They differ.
   Initial large attempts were stopped after measuring proof-generation overhead. Neither produced
   an exported large lifetime certificate. The shared assembler's small examples are the
   verified checkpoint. Use this assembler for bounded primitive leaves inside gadget proofs;
   it does not replace the symbolic call/loop composition required above.
2. Build `ProtocolAssembly.Execution` and close it with `ProtocolAssembly.closed`. The native
   interpreter accepts all routing/readiness/decoding obligations. Reuse `ProtocolFraming`,
   `ProtocolHistory` and `ProtocolDecoderAssembly` to avoid copying/scanning the growing record
   history. There are 27 extraction rounds, 728 measurements per round and nine decoder jobs.
3. Assemble source/file admission with the existing canonical entry points. Reuse `LocalAdmission`
   for supported instructions, factory contracts, declaration bounds and header obligations.
   Discharge historical SSA and final closure for this same trace. The declared widths are
   data=0, ancilla=20385, c=19656, syndrome=19656;
   the sole scalar witness is n=17. There are no factory requests in this fragment.
4. Bind the certificate to the authored upper budget, and retain the independently proved lower
   bounds. Only then call 9,813,580 ns / 1,457 qubits a proved feasible upper resource witness.

The scratch `GE2021AdmissionProbe.lean` uses the original lifetime and protocol interpreters,
with proved equality of compact timing/environment inputs. Both runs accept. This is runtime
evidence, not a kernel proof of either interpreter equation. Its full-list replay is slow.

## Composition into the paper

The current program releases the prepared block. A preparation gadget used by `cPrepMasked`
must instead keep that output live, return its ownership to the caller, and release only private
workspace. Reuse `CallLifetimeContract` and `CallMemoryReturn`; do not reuse a closed certificate
as if it returned a live block. Gadget borrowing is exclusive for the whole call interval.

Use local gadget contracts for repeated extraction/decoder/arithmetic components. Do not make
each caller replay the physical body or its complete record history. Call reservation maxima
and proven mandatory work are different facts; an upper reservation is not automatically a
schedule-independent work lower bound. The complete paper still needs the remaining arithmetic
contracts, scalar/table witnesses, factory interfaces and full-program composition.

## Operational notes

The shared source and trace-data artifacts are each about 1 GB. Reuse them while the input is
unchanged. Local source checks are about 6 MB, exact work about 32 MB, and timing about 11 MB.
The examples use bounded instruction chunks and explicit list-equality transport.

Require successful export, clean declarations, and an independent import. Progress markers are
diagnostics only. Lean's optional premise-suggestion statistics may exhaust their own fixed
heartbeat budget on export; that is unrelated to kernel proof checking.

The editor's `lake setup-file` can invalidate manually exported input artifacts and start an
unintended rebuild. Use the direct worker frontend for these large modules and preserve the
checked input cache.
`Input.lean` compares parsed metadata and every primitive field directly, without printing two
whole source copies.
The two large data artifacts have verified copies under the scratch `cache-backup` directory.
Its manifest pins source, input-file and toolchain fingerprints; do not restore across changed inputs.

Whole-paper resource certificates remain **0/3**. Do not broaden a fragment result into a paper
claim or make quantum semantic correctness a hidden premise of the SysProg resource milestone.
