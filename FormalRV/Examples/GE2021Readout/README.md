# A complete small GE2021 readout instance

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This guide connects a real distance-27 readout component to local proofs and
independent resource execution. The saved witness visits **three data patches**;
it is not the RSA-2048 Shor workload.

[ReadoutVM](ReadoutVM.lean) packages the complete small-file resource certificate.
It composes saved extraction, maintenance, surgery, decoder, ownership, and
service proofs. Calls retain their interfaces, so the caller proof need not
replay the 1,481,505-instruction physical trace.

## Read the peak by hand

Three resident patches contribute $`3\cdot729=2187`$ data qubits. The active phase
keeps 55 surgery ancillas and reserves at most 629 private child qubits:

```math
Q_{\max}=2187+55+629=\mathbf{2871}.
```

The private reservation is therefore 684 qubits. It is a concurrent physical
bound, not the count of virtual ancilla names. Every one of the 243 nested
extraction calls keeps its memory and service reservation until return.

| Quantity at the saved witness | Bound / observation |
|---|---:|
| Physical and opaque reserved peak | 2871 qubits |
| Physical completion | 107,127,345 ns |
| Last call return | 116,787,945 ns |
| Same-instruction routing-work lower bound | 85,536,000 ns |

The last gate can finish before the call returns: its declared resource
reservation remains active. Lower bounds concern independently admitted schedules
of the same work; they do not establish an optimal schedule.

## Follow the proof and rerun it

| Evidence | What it connects |
|---|---|
| [Input](Input.lean) | Parsed source, witness, machine, and written bounds |
| [ExtractionContract](ExtractionContract.lean) | Actual extraction calls and saved helper proof |
| [ReadoutReservedPeak](ReadoutReservedPeak.lean) | Exact 2871-qubit reserved peak |
| [ReadoutVM](ReadoutVM.lean) | Physical execution, source ownership, services, returns, and lower-bound bridge |
| [CONTRACT.md](CONTRACT.md) | Detailed public boundary and unresolved declarations |

From the repository root; the full component audit is a substantial run:

```powershell
python -X utf8 scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021Readout/vm_boundary_proofs.json --inputs-json FormalRV/Examples/GE2021Readout/inputs.json --jobs 2
python -X utf8 FormalRV/Examples/GE2021Readout/audit_vm_boundary.py
```

The saved [VM_BOUNDARY_AUDIT.json](VM_BOUNDARY_AUDIT.json) records input hashes and
positive/negative controls. It must be rerun after inputs change. A quicker
illustrative control, [OpenRoundControl](OpenRoundControl.lean), has two 40 ns calls
and a 17 ns decoder: **2 qubits / 97 ns**, with a separate **1 qubit / 17 ns** lower
bound.

The listing still needs checked public `resource_interface` declarations. The
full paper also needs its full workload, arithmetic, factories, and composition;
see [the GE2021 audit](../../Audit/GidneyEkera2021/README.md). Resource admission
does not establish noisy decoder correctness or logical algorithm semantics.

<details>
<summary>Earlier component derivations and checkpoint history</summary>

These notes retain the local hand calculations and composition milestones.
Earlier “still open” statements and recorded build/test totals refer to their
checkpoint, not the current certificate summary above.

The generator copies the complete `readout` body, scalar formals and totals from
`Audit/Resource/PaperInputs/GE2021/program.qec`, specializing only the enclosing family extents.
The actual distance-27 code and the fixed component machine are retained.

The default witness runs three readouts: `bits=1, gSep=1, pieceLen=1, pBase=0, wBase=0,
numMults=0, cb=0, dataBlocks=3`. The source loop and its 27-round extraction loops remain.

Bounded route/gate groups replace the oversized 29-qubit request, which needed 20 qubits/us.
Every replacement fits the 18-qubit limit of this machine's 1,500-ns, 12-qubits/us route.
Each 19,656-bit decode remains atomic: 102,375 ns input plus 12,000 ns computation, with
one decoder slot and its input bandwidth reserved throughout.

Idle maintenance now calls the same optimized extraction implementation as active extraction.
Compiler-owned record frames are relocated separately before calls are normalized to the
ordinary helper. This avoids duplicated circuits and a second extraction proof path.

| Independent VM observation | Before sharing | After sharing |
| --- | ---: | ---: |
| Physical completion | 491,218,545 ns | 107,127,345 ns |
| Last call reservation | 548,890,545 ns | 116,787,945 ns |
| Peak qubits | 2,871 | 2,871 |
| Physical instructions | 1,481,505 | 1,481,505 |
| File bytes | 2,197,121 | 826,750 |

All six service axes and ownership/protocol checks pass. Physical peaks are 12 gates,
one decoder, 192 bits/us classical traffic, 12 qubits/us routing and 20 qubits/us preparation.
There are no factory requests. Opaque calls also satisfy their declared reservations.
A single-iteration control uses 1,413 qubits and finishes at 9,947,515 ns.

The old candidate budget omitted other blocks' maintenance reservations. The specification
now includes a conservative window for every resident block, decoder batches and active
extraction/surgery. **`ReadoutVM.certificate` now passes a fresh transitive Lean build and
independent audit for the complete small-readout file.** The full RSA-2048
GE2021 resource theorem and the public interface declarations remain unfinished.
[CONTRACT.md](CONTRACT.md) gives the current reviewable boundary and bounds.

`../RoutingLadder/audit.py` regenerates the actual paper component, compares production bytes
and runs the full default witness alongside small Lean certificates and refusal controls.
`../SizedDecode/audit.py` checks the one-iteration decoder integration. `../GE2021Round`
isolates the local extraction implementation for reuse in the compositional proof.

`Input.lean` now imports the whole readout source without materializing its loops and binds
the written machine and program bounds. `ExtractionLink.lean` proves that its extraction
gadget is exactly the saved distance-27 implementation, including formals, widths and span.
The corresponding one-call resource certificate in `GE2021Round` is complete. The readout's
written upper bound is established by `ReadoutVM`; importing its text alone is not admission.

The shared `ClosedExecutionEpoch.enter_ready` rule permits an extraction to return pending
syndromes while releasing all private qubits. `OpenExecutionIterations` composes such calls
by induction, preserving every record and its timestamp. `GE2021Round.Repetition` applies
this rule to the actual 6,084-instruction extraction body for every round count.
`GE2021Round.RepetitionResource` now also composes the decoder and all six service axes
into a complete physical certificate for those repeated rounds. Its 27-round instance
proves 1,358 qubits and 9,666,975 ns as an upper bound, with a 9,477,000-ns routing-work
lower bound. Linking the actual readout source, opaque ownership and SSA to this saved
family remains necessary; the complete readout theorem is still open.
The separate compact `GE2021Round/repetition.sysprog` caller now has exact source-linked
physical resource and SSA proofs, with opaque whole-call exclusion, for every positive
round count. `GE2021Round.RepetitionCertificate.certificate` now closes its full canonical
VM wrapper, including parsed register bounds, source completion and opaque caller
memory/service admission. The loop composes saved call contracts and one sized decoder;
it does not replay extraction instructions in the caller. These are reusable component
proofs; they do not yet certify this readout's other blocks, maintenance and logical
measurement.

`open_round_control.sysprog` is a complete small control: two calls borrow one data qubit
in disjoint 40-ns intervals, then one 17-ns decoder consumes both records. Lean and the VM
agree on the concrete upper bound of 2 qubits/97 ns; Lean also proves the authored lower
bound of 1 qubit/17 ns for every admitted retiming of the same instructions. The audit
rejects a missing decoder, decoding before a producer completes, and overlapping opaque
calls sharing that data qubit, even when their internal quantum uses do not overlap.

Run the two independent gates from the repository root:

```text
python -X utf8 FormalRV/Examples/GE2021Readout/audit_source_link.py --build
python -X utf8 FormalRV/Examples/GE2021Readout/audit_open_round.py --build
```

The first publishes `SOURCE_LINK_AUDIT.json` after current-text binding, clean proof import
and the full 1,481,505-operation default VM witness. The second publishes
`OPEN_ROUND_AUDIT.json` after the small certificate and its three refusal controls.
Neither report claims a complete readout or full-paper resource theorem.

`ExtractionContract.lean` now seals both extraction call sites found in the actual readout
body. Arbitrary caller argument expressions, bindings and entry times reuse the saved
implementation. The readout's authored 1,457-qubit/2,132,000-ns gadget budget and its six
service reservations are checked against that proof; they do not replace it. The reusable
`CallContractBudget.widen` rule preserves the actual ledger and exact private returns.

`ExecutionCallerFrame` composes a saved execution with disjoint caller allocations and
record history, preserving earlier peak allocations and surviving route capabilities.
`ExtractionFrame.lean` applies it to every extraction-loop count without replaying the
primitive interpreter. The retained 55 surgery ancillas increase the local peak bound
from 1,358 to 1,413. Other resident data qubits are added explicitly; prior peaks remain
an outer maximum. Its inhabited 27-round control keeps all 54 earlier measurements plus
19,656 syndrome records, and returns exactly 784 live qubits (729 data and 55 caller
ancillas). Its entry state is a component control, not a proof of the readout prefix.

`audit_caller_frame.py` independently checks 1, 2 and 27 rounds, additional resident
data on one or both sides of the active patch, a larger historical allocation, and the actual one-iteration readout. It
rejects caller-qubit reallocation, reuse of retired identities, record overwrite, an understated program budget and
each insufficient nonzero machine-capacity axis. These checks also run inside the source
audit. The complete readout still needs prefix/suffix execution, source-loop assembly,
integration of the maintenance components, global SSA/ownership, and final admission;
no full-paper theorem is claimed.

`MaintenanceBatch.lean` proves the actual atomic-decoder batch used by the readout.
It reuses the extraction execution and proves the decoder consumes every new record.
For a positive batch size `r`, its local qubit bound is 1,358 and its completion bound is
`353800*r + 12000` ns. Its protocol proof accepts arbitrary `r`; machine admission additionally
requires `728*r*1000 <= bandwidth*12000`. Thus the fixed 192-bits/us machine admits up to
three rounds per atomic batch. This is a capacity limit on that scheduled interval, not a
syntactic limit on decoder input size. The canonical machine checker verifies all six
service axes and the qubit capacity.
`MaintenanceBatch.certificate` packages the execution, completed protocol, released
workspace and machine checks into the existing `VerifiedResources.Certificate`.

`ClosedRecordIterations.lean` derives a reusable composition rule from the existing open
iteration theorem. Locally complete batches preserve both the exact caller records and
the caller's completion status. `MaintenanceIterations.lean` applies it for every batch
count, data/ancilla/syndrome base and starting epoch, with fresh record frames and actual
caller readiness. Caller qubits and historical peaks are preserved by the same framing
rule used for extraction. No extraction body or loop is re-evaluated in the caller proof.
Nine batches implement 27 rounds, produce 19,656 decoded records, and occupy 9,660,600 ns.

`MaintenanceControl.lean` supplies an inhabited entry state with another resident data
patch, 55 live caller ancillas, 54 classical records and 19,656 pending active-patch
syndromes. Nine batches finish by absolute time 19,481,040 ns within 2,142 physical qubits,
retaining 39,366 records. The protocol correctly remains incomplete: maintenance must not
silently discharge the active patch's syndrome. This control does not establish that the
actual readout prefix reaches its chosen entry state.

`MaintenanceSource.lean` checks the actual parsed nested loop, its nine-batch bound,
three-round count, decoder endpoints, 2,184-bit traffic and 182-bits/us demand for every
legal batch index and arbitrary caller parameter values. The source-expansion and execution
connection is now proved below; whole-readout admission remains open.

`audit_maintenance.py` runs six positive controls and six exact-code rejection controls.
It tests 1/2/3 rounds, 1/2/9 batches, the exact 182-bits/us boundary, a 13,000-ns decoder
at 168 bits/us, excess batch traffic, insufficient bandwidth/latency, a missing decoder,
pending caller syndrome, and record collisions. Its extraction bodies are copied unchanged
from the real file; only the control's extraction service clauses use the tighter already
proved leaf profile so a bandwidth control tests decoder capacity directly. The real machine
and source are unchanged. These controls are included in `SOURCE_LINK_AUDIT.json`.

`MaintenanceExpansion.lean` proves exact `Materialize.Expands` for the actual parsed nested
maintenance loop at arbitrary supplied caller bindings and enclosing clock. Calls enter only
their own formals plus globals; loop bindings do not leak into callees. Every emitted scalar
is closed. `MaintenanceNormalization.lean` proves that evaluating its scalar arithmetic gives
exactly the previously certified nine-batch execution family, including all three arguments,
both decoder endpoints, opcode payloads and nested time offsets. This proof uses structural
loop rules and the saved extraction template, without unrolling trips or replaying leaf proofs.

`MaintenanceExecution.framed` combines that source equality with actual memory and protocol
execution. It preserves foreign live qubits, historical peaks, pending caller records and
the caller's protocol-completion status. The exact source has 164,277 instructions and returns
by enclosing offset + 19,481,040 ns, using a peak bound of
`max priorPeak (foreign.length + 1358)`. The starting boundary must be ready by enclosing
offset + 9,820,440 ns; new records must be in a fresh frame. This does not assume the conclusion
of any execution proof: callers establish those explicit boundaries and disjointness facts.
It also does not yet prove that the readout surgery prefix reaches the required entry state.

The reusable `ScopeBindings`, `FrameArithmetic` and `NormalizedExecution` modules handle
lexical scope extension, composing register/time offsets, and transferring a saved execution
back to source arithmetic with exactly the same boundary states. They use existing canonical
semantics and transports, rather than introducing another resource interpreter.
The transport exposes proved state-projection lemmas and stays opaque during caller
elaboration. This avoids unfolding the expanded trace while matching boundaries: the
caller theorem now checks with a 100,000-heartbeat limit, whereas the transparent version
timed out at 800,000. Its compiled module is about 106 KB, independent of leaf instruction
rechecking. The extraction instructions remain in their separately checked component.

`MaintenanceExecutionControl.inhabited_entry` supplies concrete scalar bindings and the
existing nonempty caller state to the source-linked theorem. Its 2,142-qubit bound and
19,481,040-ns return bound retain 39,366 records and leave the caller's active-patch syndrome
pending. This is a Lean non-vacuity check for the component's boundary assumptions, not
a claim that the entire readout has been admitted.

`MaintenanceLower.lean` proves routing work 113,724,000 for this exact source. Every admitted
retiming/reordering must satisfy `113724000 <= routing_bandwidth * completion_ns`; the existing
canonical service-area units are retained. At 12 qubits/us this gives a 9,477,000-ns lower
bound, independently of the emitted timestamps. It is a routing-capacity lower bound with
fixed primitive timing, not a proof that the schedule is optimal. `MaintenanceTiming.lean`
separately proves the concrete source finishes by enclosing offset + 19,481,040 ns, including
the 9,820,440-ns start offset. The scheduled maintenance interval is 9,660,600 ns.

`audit_maintenance_source.py` copies the four-line maintenance loop verbatim from the real
readout and executes it in two distinct caller scopes. Each control includes 55 retained
caller ancillas and pending records, executes 164,340 instructions including setup/cleanup,
and finishes at 19,493,040 ns. Two resident patches use at most 2,142 qubits; four use 3,600.
The second control also changes bits, gap, piece length, iteration, patch and frame bases.
These controls run alongside the existing machine-capacity and protocol refusal checks.

`SurgerySource.lean` extracts the actual `rv_s` loop and caches only its 37-instruction
primitive body. `SurgeryLeaf.lean` proves one canonical lifetime/protocol execution with
27 borrowed data qubits and all 55 retained surgery ancillas. It returns after 9,800 ns
with two undecoded classical measurement records. `SurgeryTransport.lean` proves an
injective permutation of the prepared ancilla pairs for every legal round, preserving
every other borrowed allocation. The single execution proof is transported, not replayed.

The reusable `ReadyPermutedExecution` module connects canonical input-order refinement
to ready-boundary composition. `BoundedOpenIterations` needs local contracts only at legal
loop indices and preserves exact old and new record histories. `SurgeryIterations.lean`
uses these rules by induction: 27 rounds, 999 instructions, 54 pending records, 82 local
qubits, and a 264,600-ns ready return. Other resident data qubits must still be framed by
the caller; the bound of 82 is not the entire readout's qubit count.

`SurgeryExpansion.lean` proves exact source expansion at arbitrary supplied caller bindings.
`SurgeryExecution.from_ready` links the first coordinate frame of that actual source to
the composed execution, at an arbitrary enclosing epoch and an actual ready caller ledger.
It preserves pending caller records in other classical namespaces. Entry is required by
epoch + 3,240 ns; return is proved by epoch + 267,840 ns. The preparation connection is
proved below. Arbitrary outer readout coordinate frames and connection to extraction remain
separate obligations.

`SurgeryResources.lean` reserves each round's whole interval at gates=1, factories=0,
decoders=0, classical bandwidth=2 bits/us, routing bandwidth=12 qubits/us, and ancilla
bandwidth=0 qubits/us. All six service axes and the 82-qubit local bound use the canonical
machine checker. Preparation and final decoding consume resources outside this interval.
The independent routing-work lower bound is `36000*n <= routing_bandwidth*completion_ns`
for every admitted retiming/reordering of `n` rounds. At 27 rounds and 12 qubits/us this is
81,000 ns. This conservative bound is not a tight causal bound or a schedule-optimality claim.

`audit_surgery_source.py` copies the actual allocation and surgery prefix verbatim, retains
its loop, and adds explicit decoder/release cleanup. Four positive controls include relocated
caller coordinates, a tightly provisioned machine, and changed preparation/routing latency
with corresponding bandwidth. The base control executes 1,010 instructions, peaks at
784 physical qubits (729 data + 55 ancillas), and finishes at 279,840 ns. Fifteen rejection
controls require the expected diagnostic code for insufficient gate/decoder/qubit capacity,
routing/ancilla/classical bandwidth, five latency changes, and missing route/allocation/release.
These independent runs are included in the source-link audit. The preparation now has the
Lean proof below; the standalone control's cleanup remains separate from the real readout suffix.

`PreparationSource.lean` selects the actual first three source statements and the following
surgery loop. Its structural expansion retains arbitrary caller bindings and both preparation
loops. The saved local implementation contains nine operations: one target allocation, one
H gate, and seven further allocation requests (six of eight qubits and one of six).
The existing parametric batching rule proves each request fits 20 qubits/us at 400 ns.

`PreparationExecution.from_ready` proves the first coordinate frame at any enclosing epoch,
starting with only the 27 borrowed data qubits. At epoch + 3,240 ns it returns those data
qubits and all 55 new ancillas ready, within a local peak of 82, with caller records unchanged.
`ReadyOutputExecution.enter` is the reusable rule for interfaces that return newly allocated
live qubits. It uses the existing canonical lifetime and protocol transports, including the
actual caller's readiness and historical peak; an allocated output is never counted as released.

`PreparationComposition.lean` passes that exact returned state into the saved 27-round surgery
proof. The result reaches epoch + 267,840 ns with 54 new pending measurements and all 55
ancillas retained. `ReadyExecutionComposition.sequential` seals the canonical composition
behind its proved return boundary. This avoids a kernel recursion failure caused by reducing
the concrete callee when comparing states. No surgery loop or extraction gadget is replayed.

`PreparationResources.lean` proves actual-source completion at epoch + 3,240 ns and canonical
admission for any supply satisfying its profile (one gate, 20 qubits/us preparation, all other
service demands zero). Its independent lower bound is
`55200 <= ancilla_bandwidth * completion_ns`, hence 2,760 ns at 20 qubits/us. This uses the
canonical integer rate reservations and is not a claim that the chosen schedule is optimal.
`PreparationSurgeryResources.lean` composes both phases' whole service reservations, proves
joint machine admission and the 267,840-ns completion bound, and checks an inhabited starting
state. Every admitted retiming/reordering of the combined source additionally satisfies the
972,000 routing-work bound (81,000 ns at 12 qubits/us). These bounds retain fixed primitive
latencies; service capacities remain explicit parameters.

`audit_preparation_source.py` runs the verbatim allocation/H/batch prefix with a control-only
release at its return boundary. Three positive cases include relocated allocations and exact
capacity, with unused service capacities reduced to zero. Eight rejection controls exercise
preparation bandwidth/latency, H latency, gate/qubit limits, early release, missing target
allocation, and a missing final batch. The base run has 10 instructions, 784 physical qubits
(729 resident data plus 55 ancillas), and completion 3,240 ns. All controls run in the combined
source audit. The Lean bound of 82 is local; the resident caller frame is proved below.

`ReadyPortExecution` supplies shared call, frame, sequence and budget-consequence rules.
Its boundary wraps the canonical ready assertion and permits a permutation of live port
identities. A list permutation is proof bookkeeping, not a physical reorder or a license to
overlap uses. The rules preserve actual leases, newly allocated outputs, historical peak,
pending records and surviving route capabilities. They reuse canonical execution transports.
`ExecutionFootprints` transports separation through normalization and proves arbitrary
record-key predicates from one canonical protocol run; no second interpreter is introduced.

`ResidentSurgery` applies those rules to the inhabited preparation/surgery prefix with any
number `n` of untouched resident data qubits. Starting with `27+n` data qubits and no ancillas,
it returns at 267,840 ns with all data and 55 live ancillas, exactly `82+n` peak qubits, and
54 pending classical records. One full resident patch therefore peaks at 784 qubits; three
peak at 2,242. The canonical machine check remains sensitive to all service capacities.

`ActiveExtractionExecution.after_surgery` passes the actual returned state to the saved
extraction proof. For every positive round count `r` and extra resident data count `m`, it
constructs a composed canonical physical/protocol execution with bound `1413+m`, ready
return `267840+353800*r`, and `54+728*r` retained records. In particular, 27 rounds with
three resident patches reach 9,820,440 ns within 2,871 qubits, retaining 19,710 records.
The extraction implementation and loop execution are reused, not replayed. The actual source
and joint service admission are now connected by `ActivePrefixCertificate.certified` below.
This remains an open fragment with explicit outputs; it does not certify final cleanup.

`audit_active_handoff.py` combines the verbatim source preparation/surgery prefix and active
extraction loop, with an explicit standalone decoder/release suffix. Short controls vary the
round count to 1 and 2, including 17 extra resident data qubits. The 27-round control retains
three complete data patches and peaks at 2,871 qubits. Seven expected rejections exercise
caller-ancilla collisions and qubit, gate, decoder, routing, classical and ancilla capacity.
All these controls are part of the combined audit; they do not replace Lean source admission.

`ActiveExtractionSource.source` binds the actual 27-round call loop for arbitrary caller
bindings and entry offsets. Its address-normalization theorem connects that loop to the saved
extraction implementation. The existing collection rule assembles trips; there is no new
loop interpreter. `MaterializeScopeExtension.expands` preserves exact operations when a
caller scope gains bindings. `NormalizedExecution.of_suffix_equal` replaces just the new
source suffix, preserving the earlier execution and exact return states.

`ActivePrefixCertificate.certified` joins that source link with the inhabited execution and
all machine-capacity checks. For three resident patches, the actual prefix through active
extraction uses at most 2,871 physical qubits and completes by 9,820,440 ns. Its return retains
55 surgery ancillas and 19,710 records; final decode and release remain caller obligations.
The sufficient service profile is 12 gates, zero factories/decoders, 12 bits/us classical
traffic, 12 qubits/us routing and 20 qubits/us ancilla preparation. These are proved refined
profiles, smaller than some conservative contracts still printed in the original snapshot.
The composed execution currently uses the saved first coordinate frame, with resident data
counted separately. The active-loop expansion accepts arbitrary bindings, but reconstruction
of every enclosing readout witness binding is still part of full-caller composition.

The routing work is 114,696,000. Every admitted retiming/reordering of the same instructions
satisfies `114696000 <= routing_bandwidth * completion_ns`; at 12 qubits/us its completion
is at least 9,558,000 ns. Any execution from three resident patches also needs at least
2,187 qubits, independently of scheduling. The concrete upper bound is 262,440 ns above this lower bound.
This is a resource-work floor, not a claim that the lower bound is achievable. Reducing
routing below 12 makes this concrete schedule inadmissible even if other capacities grow.

`CapacityInstances.lean` reuses the saved proof at two different supplies, proves the
routing rejection and lower bound, and instantiates a million-round service theorem without
materializing its loop. Run `benchmark_capacity_reuse.py` after the saved-phase build to
measure this small suite in a fresh Lean process. The report includes import cost and
separately records input validation and environment setup. It does not time rescheduling,
the VM, or a complete Shor proof. Supply changes should enter through this parameterized
interface; editing the cached baseline input file still invalidates its import dependants.
Primitive latency changes and newly optimized schedules need additional timing proofs.

Measured on 2026-09-16: fresh import 22.82 s; the eight-check capacity suite (including its
own fresh import) 47.58 s. Input freshness validation took 0.97 s and environment setup
3.46 s. These observations are recorded with proof-input hashes in
CAPACITY_REUSE_BENCHMARK.json; they are measurements, not timing guarantees.

`audit_capacity_reuse.py` checks the refined profiles as actual opaque gadget contracts,
including the real 27-round prefix. It varies all seven capacities and checks physical and
reserved peaks. The standalone suffix requires a decoder and 192 bits/us in addition to
the prefix's profile. Negative controls reject understated parent services, omitted output
ownership/records, and a stale lower bound after routing capacity changes. No complete
paper result is inferred from these controls.

`ActivePrefixHistory` strengthens the prefix interface with syndrome-address bounds. The
proof obtains the invariant from the existing successful protocol execution; it does not
simulate extraction again. `MaintenanceCall` supplies a reusable opaque call rule for any
positive batch count and any disjoint register frame. `ResidentMaintenance` partitions an
arbitrary data patch from all other resident data and the 55 retained surgery ancillas.
The rule returns the identical caller record prefix, closes its own new syndrome records,
preserves the earlier peak, and passes the actual returned ledger to the next call.

`ActiveMaintenanceChain.execution` now connects preparation, surgery, 27 active extraction
rounds and two complete nine-batch maintenance calls. It uses the exact compiled source
components in the saved zero syndrome frame. All 2,187 data qubits and 55 surgery ancillas
remain live, the peak is bounded by 2,871 qubits, and the return boundary is 29,141,640 ns.
The output contains 59,022 records: 19,710 earlier records and 39,312 maintenance records.
This is still an open fragment: final active decoding, measurement and ancilla releases are
not silently treated as complete, and the enclosing readout witness remains to be assembled.

`MaintenanceServices` proves the 2,184-bit batch decoder needs one slot and 182 bits/us.
Its entire contract is reused for any number of batches and arbitrary register/clock offsets.
`ActiveMaintenanceAdmission.bounds` combines the actual connected execution, canonical machine
admission and the concrete completion bound. The sufficient combined profile is 12 gates,
zero factories, one decoder, 182 bits/us classical, 12 qubits/us routing and 20 qubits/us
ancilla preparation. All capacities are theorem parameters; primitive latencies stay fixed.
Every admitted retiming/reordering has routing work 342,144,000, so at 12 qubits/us its
completion is at least 28,512,000 ns. This floor is 629,640 ns below the scheduled upper bound;
it is not an optimality claim. These are component bounds, not a completed paper certificate.

`audit_maintenance_chain.py` independently runs the connected source with both full maintenance
calls and with one short batch. Its control-only final decode/release suffix brings the full
case to 493,833 instructions, 2,871 qubits and 29,268,015 ns. Negative cases remove the decoder,
alias retained ancillas, eliminate decoder capacity and understate the resident qubit budget.
The complete readout snapshot is still run independently by the combined audit.

The final decoder and cleanup of this saved frame are closed by
`ClosedIterationResources.bounds`. It joins the actual returned states from preparation,
surgery, active extraction and both maintenance calls to the five final instructions copied
from the compiled readout. The resulting component starts with 2,187 data qubits and no
ancillas or records, finishes by 29,268,715 ns within 2,871 physical qubits, decodes every
syndrome record and releases every temporary ancilla. The final classical result is fresh.
Its sufficient service profile is 12 gates, zero factories, one decoder, 192 bits/us classical,
12 qubits/us routing and 20 qubits/us ancilla preparation. All capacities are parameters;
the primitive timing table remains fixed. Every admitted retiming of the same instructions
needs at least 28,512,000 ns at routing capacity 12, and every execution from these resident
inputs needs at least 2,187 qubits. The bounds are not claimed to be optimal.

`ProtocolRecordBoundary` provides reusable Hoare-style record postconditions: a closed call
preserves the caller's exact records and appends only closed records; a decoder may read a
selected nonempty subset of a larger history. `PrefixRecordInterface` derives exact record
ports from uniqueness, bounded identities and the already-proved count. The 54 surgery and
19,656 active syndrome records need no enumerated membership proofs. The two maintenance
calls add only decoded records. `FinalizationLifetime` checks just 55 local ancillas, frames
an arbitrary number of resident data qubits and preserves the caller's historical peak.
These proofs reuse the extraction and loop certificates without re-executing their bodies.

Run `audit_finalization.py --proofs` for the focused independent audit and fresh kernel import.
`FINALIZATION_AUDIT.json` records its input hashes separately from the broader source audit.
The VM runs all 493,835 instructions and observes exactly 2,871 qubits and 29,268,715 ns.
Refusal controls omit the active decoder, omit the last ancilla release, and reduce classical
bandwidth to 191 bits/us; the last fails at the final decoder's 29,141,640-ns start.
The combined source audit also includes these controls. A component theorem is not counted
as a full readout or paper certificate.

`ReadoutAssembly.root_source` now connects the **complete printed readout call** to its
actual witness and arguments, including `rv_synbase=59130`. Its component and outer-loop
source rules quantify over caller bindings, epochs and loop bounds; their proofs do not
unroll extraction bodies or materialize the outer loop. `CallerSource` retains both levels
of maintenance control. It also removes the old caller obligation to supply `rv_s`, which
the surgery loop itself binds. `CallerFinalization` links all five actual suffix instructions,
including both decoders and both releases, at arbitrary caller scopes.

`InstantiationNormalization` evaluates every source field in its correct lexical scope,
including opcode payloads, workspace, consumed qubits and both record endpoints.
`CallerPreparation.normalized` uses that rule to identify preparation with the saved
implementation at arbitrary ancilla bases. `SourceLoopFamily` and `SourceSequenceAssembly`
are reusable structural rules over the canonical `Materialize.Expands` relation.

`CallerMaintenanceSchedule` distinguishes **executed calls** from **reserved loop slots**.
Its work formula counts calls that actually execute; its completion theorem preserves
skipped slots. The middle readout iteration has three slots but only two other-patch calls.
The endpoint and presence formulas are proved for arbitrary legal patch coordinates.

For the printed small witness (`bits=gSep=pieceLen=1`, three resident encoded data qubits),
the following conclusions now concern the whole readout source:

| Conclusion | Evidence |
|---|---|
| Exact source expansion at the actual root arguments | `ReadoutAssembly.root_source` |
| At least 1,023,516,000 routing service-work units | `ReadoutLower.root_work` |
| At least 85,293,000 ns at routing capacity 12 qubits/us, for every admitted retiming/reordering of those instructions | `ReadoutLower.fixed_routing_lower` |
| Physical instructions finish by 107,127,345 ns | `ReadoutCompletion.root_completion` |
| Printed root call reservation is 116,787,945 ns and contains that finish | `ReadoutCompletion.root_reservation`, `within_reservation` |

`ReadoutRoutingWork.root_work` strengthens the routing result to **1,026,432,000** exact
service-work units by including surgery. Its floor is **85,536,000 ns** at 12 qubits/us, or
**42,768,000 ns** at 24 qubits/us. The earlier extraction-only floor remains valid but weaker.
The exact work is 3 × (3 × 27 × 4,212,000 + 27 × 36,000), using saved loop/phase work rules.
It matches the independent VM's routing-work evidence. It remains a necessary capacity bound,
not a proof that the emitted schedule is optimal or a replacement for causal constraints.

The routing floor counts 3 readout iterations × 3 patches × 27 extraction rounds ×
4,212,000 service-work units per round. The units are capacity in qubits/us multiplied by
duration in ns. Surgery and other nonnegative work are omitted, so this is a conservative
floor. It does not assume the compiler's order or a particular assignment of start times.
Primitive durations remain fixed. Changing routing capacity changes the floor through
`ReadoutLower.every_schedule`; changing primitive durations requires updated timing evidence.

The 107,127,345-ns theorem is a completion bound on the emitted instructions. **It is not yet
the full upper resource certificate.** Callers retain the black-box reservation until
116,787,945 ns; they cannot infer an earlier return from the physical completion alone.
The full VM run observes 1,481,505 instructions, 2,871 peak physical/reserved qubits, and
these same two times. `audit_readout_assembly.py --proofs` independently checks the source
bindings, fresh proof imports and VM controls. Its optional `--saved-vm` accepts a separately
produced full-run observation only when its source hash matches. Refusal controls retain
the actual caller coordinates and reject a zero syndrome base, classical bandwidth 191
bits/us, and routing latency 1,501 ns. `READOUT_ASSEMBLY_AUDIT.json` records this focused audit;
it does not refresh the older broad `SOURCE_LINK_AUDIT.json`.

`ReadoutServices.root` now proves the complete emitted readout's service contract at the
actual caller addresses. `CallerSurgery` connects the fixed surgery template to arbitrary
data/ancilla/classical frames. `CallerServicePhases` transports saved phase contracts, and
`CallerMaintenanceServices` composes both maintenance loops while retaining empty reserved
slots. No extraction body is expanded by the parent proofs. `SequentialServiceContract`
and `NormalizedServiceContract` are reusable rules in the canonical framework.

The sufficient whole-readout profile is 12 gates, zero factories, one decoder, 192 bits/us
classical, 12 qubits/us routing and 20 qubits/us ancilla preparation. All six service axes
are checked at every time, with positive durations under the fixed primitive timing table.
`ReadoutServices.admitted` accepts any machine whose capacities cover that profile, together
with an independently supplied peak-qubit bound. It does **not** establish the supplied peak
from the full memory execution. `ReadoutServiceCapacity` reuses the theorem for the original,
tight and wider capacities; the routing floor is 85,293,000 ns at 12 qubits/us and 42,646,500 ns
at 24 qubits/us. The existing schedule remains feasible on the wider machine; no new optimum
is claimed. The opaque service contract lasts for the full 116,787,945-ns root reservation.

Run `audit_readout_services.py --proofs` for fresh proof imports, full readout simulation,
tighter opaque contracts, a wider-capacity instance, and six capacity-refusal controls.
`READOUT_SERVICES_AUDIT.json` records this audit separately from the source/timing audit.
`audit_readout_work.py` freshly imports all 50 new declarations and checks the stronger work
bound against a VM observation. It can reuse the service-refusal results only when their
source, VM implementation and test generator hashes still match. Its `--vm-report` option
additionally requires the exact observation hash recorded by the service audit. Lean proof
inputs are freshly checked; no VM result is admitted as a proof premise. The updated proof
snapshot and routing comparison are in `READOUT_WORK_AUDIT.json`.

`ReadyCallTransport.enter` now provides a single reusable execution rule for a relocated,
framed, source-linked call. Its caller supplies ready ports, disjoint resident qubits and
fresh record intervals. The conclusion preserves the exact previous record prefix, historical
peak and explicit live outputs. A call returning ancillas cannot hide them from its caller.
The rule reuses the canonical lifetime/protocol interpreters; it is not a new semantics.

`CallerPrefixNormalization` connects the actual preparation/surgery/active-extraction source
to the saved implementation at arbitrary caller addresses and epochs. Measurement records
and syndrome records have separate offsets. `CallerPrefixExecution.enter` preserves an
arbitrary caller record history and appends precisely the 54 surgery and 19,656 syndrome
records. The 55 surgery ancillas remain live for the following maintenance and cleanup.
The caller proves two small record-interval separation conditions and a data-patch partition;
it does not re-execute the 27 extraction rounds or reprove their protocol.

`CallerPrefixInstances.from_caller` applies this rule at **all three actual root positions**,
including syndrome bases 59,130, 78,786 and 98,442, and ancilla bases 0, 78,679 and 157,358.
Every call retains all 2,187 data qubits and has a 2,871-qubit peak bound. Its incoming ledger
and history are parameters, so this rule can consume the preceding iteration's actual result.
`inhabited` additionally supplies concrete empty-history entry witnesses at each position;
these witnesses are component tests, not the execution of the complete outer loop.

Run `audit_prefix_transport.py --proofs` for fresh imports and an independent VM audit.
The audit retains all three source prefix loops and adds a small explicit decode/release
control suffix. It also rejects measurement-record aliasing, syndrome-record aliasing and
reallocation of a live surgery ancilla. `PREFIX_TRANSPORT_AUDIT.json` records this focused
audit. The full readout VM observation remains in the earlier reports; the control suffix
does not establish the missing readout finalization proof.
The focused audit passes 495,837 instructions at 2,871 peak qubits and 87,805,445 ns,
including the explicit control suffix. Both record-overwrite controls fail in iteration 1;
the live-ancilla collision fails at the first extraction call. All 29 new declarations pass
the independent kernel import (61 checks including repeated checks and source bindings).
The saved import took 51.669 seconds. The full VM controls took 248.558 seconds and can be
reused with `--saved-vm-controls` only when every VM/source/generator hash still matches.

`CallerMaintenanceGeometry` now connects the actual caller maintenance loops to two opaque
calls at every readout position. The middle position preserves its empty slot. Address
normalization is separate from execution, so no extraction loop is evaluated by this parent
proof. `ResidentMaintenanceAt` transports the existing partition proof to an arbitrary live
caller ancilla base. Its execution rule works for every positive batch count and retains
the caller's exact record prefix while appending only decoded maintenance records.

`CallerMaintenanceExecution.from_caller` executes both real maintenance calls, retaining
all 2,187 data qubits and 55 surgery ancillas, with a 2,871-qubit peak bound. It adds 39,312
decoded records. `CallerMaintenanceChain.from_caller` connects the actual preparation,
surgery and active extraction prefix to those maintenance calls. The complete prefix adds
59,022 records: 19,710 prefix records and 39,312 closed maintenance records. The incoming
ledger and history remain parameters; each call consumes the previous call's actual output.
`inhabited` supplies a concrete entry witness at each of the three frames. These entry
witnesses are separate component executions, not an execution of the enclosing outer loop.

The canonical `ReadyPortExecution.Boundary.later` consequence rule carries the same state
through an empty reserved slot. It neither releases qubits nor discards pending records.
The call and sequence rules keep large implementations behind their proved return interfaces;
the parent proof does not reconstruct their physical executions.

Run `audit_maintenance_transport.py --proofs` for the new focused audit. It retains all six
actual maintenance calls and their loop/address arithmetic. A short preparation/control
fixture supplies the 55 resident ancillas and one pending caller syndrome per iteration.
The VM observes 985,698 instructions, 2,871 peak qubits, 107,012,270 ns physical completion
and the unchanged 116,787,945-ns reservation. Its service peaks include one decoder,
182 bits/us classical traffic, 12 qubits/us routing and 20 qubits/us ancilla preparation.
The 182 bits/us is the 2,184-bit maintenance decode over 12,000 ns; the original full readout
still requires 192 bits/us for its larger final decoder. Refusal controls reject leaving
the caller syndrome pending and reallocating a live caller ancilla. The saved VM controls
can be reused only while their source, generator and VM hashes match.
`MAINTENANCE_TRANSPORT_AUDIT.json` records 43 clean checks, including fresh imports and
source bindings. The saved fresh proof import took 44.798 seconds; the VM controls took
179.955 seconds. Changing only later proof modules does not require another VM simulation.

`CallerFinalizationGeometry` identifies all five actual final instructions at every caller
position. It proves the two decoder input widths (19,656 and 54 bits), the exact final
completion timestamp and the 55 released ancilla identities' total count. This source
identification does not itself prove that the releases execute successfully.
`CallerDecodeAdmission.from_caller` now proves the actual first final decoder succeeds after
the connected prefix/maintenance chain and closes every pending syndrome, assuming the
incoming caller history was already closed. Availability and readiness follow from child
postconditions. The theorem does not assume a successful decode or enumerate 19,656 records.
The sized input stage is 102,375 ns at 192 bits/us, followed by 12,000 ns decoder latency.

Run `audit_caller_decode.py` for independent imports of these decoder/geometry proofs.
It checks source bindings and reuses the earlier full readout VM observation only while
the program, VM and audit generator hashes match. `CALLER_DECODE_AUDIT.json` explicitly
records that whole-readout resource closure remains unproved.

`CallerClosedIteration.from_caller` now closes the complete actual iteration at every caller
position: both final decoders, the fresh final measurement and both ancilla releases execute
after the real prefix and maintenance calls. It consumes the incoming memory and record
history. The older zero-frame `ClosedIterationExecution` remains a local component test.

`ReadoutExecution.execution` composes all three actual iterations, retains historical peaks
and records, returns only the 2,187 data qubits, closes every pending syndrome, and proves
global uniqueness of record writes. `ExecutionLoopInvariant.run` is the reusable loop rule:
the next iteration receives the previous iteration's actual output. It constructs the states
inductively and does not assume a successful whole-loop execution.

`ReadoutResources.certificate` is a strict `VerifiedResources.Certificate` for the complete
source-linked physical trace. It combines memory/protocol execution, instruction/factory
support, and all six service axes. `bounds` proves the printed program budget and sharper
physical bounds: **2,187 to 2,871 qubits**, an emitted completion at most **107,127,345 ns**,
and a **85,536,000 ns** lower bound for every admitted reordering/retiming of the same
instructions. The enclosing call still reserves **116,787,945 ns**. These are distinct
physical-completion and opaque-return obligations.

The `certificate` theorem accepts arbitrary service capacities satisfying its six explicit
inequalities. `tight` and `wider` reuse the same execution proof with different capacities.
Primitive latencies remain fixed; changing latencies requires a new schedule and timing
proof. `StaticResourceContract` reuses instruction/factory checks through sequences,
iterations, address relocation and time translation without traversing an expanded caller.

Run `audit_readout_execution.py --vm-only OUTPUT.json`, then
`audit_readout_execution.py --saved-vm OUTPUT.json` after building `proofs.json`.
`READOUT_EXECUTION_AUDIT.json` binds the saved full VM run of **1,481,505 instructions**
at **2,871 qubits** and **107,127,345 ns**, which took **138.270 seconds**. The latest refresh
reused that unchanged observation after checking its source and VM hashes. Independent Lean
imports pass **113 checks** in **53.125 seconds**. The audit also retains the earlier
under-capacity refusal controls for qubits, gates, decoders and all three bandwidths;
their generating inputs are hash-checked. The loop proof reuses saved gadget contracts,
whereas the independent simulator deliberately executes the full small witness.

`ReadoutFile.certificate` now packages this proof as the existing canonical
`ProgramResourceBounds.Certificate` for **the actual parsed file**. It binds the printed
machine, witness, program budget and all declared register widths to the same execution.
`physical_bounds`, `qubit_floor` and `time_floor` expose the sharper bounds in the file's
actual environment. The bridge from leaf environments uses `ClosedEnvironmentResources`;
it applies only after proving the instantiated root instructions contain no free names.
`RegisterBoundsComposition` reuses leaf address bounds through nested loops and offsets.
The declared widths are 2,187 data, 236,037 ancilla, 590,817 classical and 531,687 syndrome
identities; these address-space sizes are distinct from the 2,871 live-qubit bound.

Run `audit_readout_file.py` after the execution audit. It independently imports the canonical
file certificate and register-bound proofs, and refuses any stale input in the physical audit.
`READOUT_FILE_AUDIT.json` records **135 clean checks** in **88.266 seconds**, including
the source completion and ownership modules below, plus **10 VM boundary tests**.
The complete `proofs.json` build reports zero stale modules.

`ReadoutReturns.certificate` now proves the canonical source-completion check, including every
nested call and the root's return at **116,787,945 ns**. Its `deadline_minimum` theorem proves
that this printed schedule cannot use the physical completion time as its source deadline.
This is separate from the scheduling-independent routing-work lower bound in `ReadoutFile`.
`LocalCallCompletion.assemble` composes local return contracts through arbitrary loop counts.
`ExtractionCompletion.family` supplies that contract at every caller scope, address and clock;
the extraction's last release is proved to coincide with its return. The caller does not
rerun the extraction completion checker.

`ReadoutOwnership.certificate` proves canonical whole-call quantum exclusion for the complete
small readout. `BoundedOwnership` composes saved primitive intervals, opaque calls and loops.
`ExtractionOwnership` and `CallerOwnership` retain every extraction's entire footprint and
span, including through optional maintenance slots. Ordered phases compose by interval
arithmetic without scanning large footprint pairs or unrolling loops. Primitive conflicts
remain covered by the existing physical certificate. The boundary audit runs ten independent
VM tests, including premature output use, shared borrowed inputs, short call deadlines,
and leaked or under-counted factory workspace.

The final composition uses named proof interfaces and generic sequence/call wrappers.
Recognizing a phase uses its position in the short phase list, avoiding equality searches
through its expanded instructions. Aggregate ownership certificates are noncomputable proof
objects; Lean does not need to generate an executable copy of the expanded footprint.

`ReadoutSourceLayout.body` now constructs the canonical `SourceServices.Block` and registry
for arbitrary readout caller parameters, bases, clock and loop counts. The reusable
`SourceFamilyAssembly` recurses only through caller syntax and consumes an already proved
contract at each extraction call. Its exact-operation theorem uses source determinism;
it does not run a second materializer. `SourceActionCounts` proves that this small witness
contains **3,336 immediate caller actions: 3,093 primitives and 243 opaque calls**. The
corresponding physical trace still contains 1,481,505 instructions.

`ExtractionMemory.exact_summary` connects each call to its actual implementation contract:
729 borrowed data qubits, **629 additional private slots**, and no private output leases.
The interface works at arbitrary addresses, syndrome bases and entry times. `callBlock`
stores that compact proved summary in the source registry; it does not infer borrowed
inputs or scan the primitive body again at each call. `ReadoutMemoryPlan.root_exact` proves
the compact caller actions equal the canonical source actions. The plan is an input to
memory admission, not an assertion that admission already succeeded.

`ExtractionLoopMemory` proves canonical entry/return execution for arbitrary loop lengths,
varying patch addresses and private addresses, with a retained data register and caller
ancillas. A positive loop's reserved peak is exactly `width + callerAncillas + 629`.
`PrimitiveCallMemoryHistory.run` connects saved primitive lifetime runs between closed
opaque calls and retains the maximum of the earlier reserved peak and the new physical
peak. The actual caller allocation, readiness and physical peak are not reset.

`ActiveExtractionMemory.from_caller` binds the actual 27-round active source loop to this
memory rule at arbitrary caller addresses and epochs. `MaintenanceMemory.from_caller`
does the same for the actual three-extraction/one-decoder batch. `MaintenanceMemoryLoop`
composes all nine batches and binds them to the canonical source actions, returning at
`epoch + 19481040` ns. These are local rules with explicit incoming allocation, readiness,
private-address separation and memory-capacity premises; they are not a whole-readout
admission certificate.

The reusable `CallMemoryRules` provides sequence, loop, closed-call and passive-instruction
rules for the existing canonical interpreter. `ClosedCallMemoryDecoded` derives ordering
for calls followed by a decoder. `ClosedCallMemoryLoop` reuses those local proofs with
automatic call-ID rebasing and canonical sorting, without constructing a list of executed
allocation states. Decoder protocol and all service capacities remain separate obligations.
Clock equalities use arithmetic lemmas explicitly; kernel checking does not unfold a
million additions to identify equivalent nanosecond expressions.

`audit_opaque_assembly.py` independently runs a mixed caller around the original extraction
implementation. It allocates 55 caller ancillas, visits three resident data patches, decodes
each syndrome, and releases the caller ancillas. Its hand-calculated peak is
`2187 + 55 + 629 = 2871`; completion is **1,100,600 ns**. Eight negative controls exercise
qubit capacity, caller/private aliasing, missing release, and the declared gate, decoder,
classical, routing and ancilla reservations. Some fail only the opaque service envelope,
even though the physical instruction demand fits. This deliberately tests encapsulation.
`OPAQUE_ASSEMBLY_AUDIT.json` records **343 clean checks** in a fresh **92.792-second** import,
plus seven passing VM configurations and eight refusals in **22.135 seconds**, with input hashes.
The audit also varies the call count through 0, 1 and 5. The zero-call control uses a
400-ns preparation lower bound instead of the original readout's 12,700-ns lower bound.
A separate control first allocates and releases 688 ancillas, then executes the mixed
caller: its earlier **2,875-qubit peak** must survive the later **2,871-qubit** gadget phase.

`ReadoutReservedMemory.certificate` now closes **canonical opaque reservation memory for the
entire small-readout body**. It proves acceptance of the exact `ReadoutSourceLayout.root.actions`,
with all 243 extraction calls and the 3,093 immediate primitives present. The proved reserved
peak lies between 2,187 and 2,871 qubits; every remaining live port is a resident data qubit,
all call frames are closed, and the caller is ready at 116,787,945 ns. The memory checker itself
returns this certificate (`canonical_checker`). This is a memory/readiness bound; the separate
physical certificate still supplies the concrete completion upper bound and universal time floor.

`CallerPrimitiveMemory` reuses preparation/surgery and cleanup lifetime proofs. Its source
projection cannot erase a call: `SourcePrimitiveProjection` requires a primitive-only source.
`CallerMemoryPhases` joins these phases to active and maintenance contracts at the actual three
caller positions. `CallerMemorySource` proves the resulting actions equal the original body,
including the unused middle maintenance slot in the second iteration.

Two reusable rules remove caller proof work. `CallMemoryPortTransport` admits any ordering of
the same actual leases without resetting their identities, readiness or historical peaks.
`PrimitiveCallMemoryPorts` obtains stable primitive ordering from an already accepted lifetime
run. `CallMemoryTimeline` then derives each phase's event bounds from its inhabited local rule;
a positive call cannot return at entry without an earlier open frame. `CallMemoryRuleAssembly`
uses these facts to derive canonical sorting and call-ID rebasing across phases and loops.
Neither the caller nor these rules evaluates the repeated extraction bodies or constructs a
list of intermediate execution states. `SourceOptionalProjection` similarly resolves a zero/one
slot with its child body abstract, avoiding expensive reduction of nested source expressions.

A fresh full-file VM run in `compiler/_scratch/resource-review/readout-port-full-vm.json` passes
at 1,481,505 physical instructions, 2,871 physical/reserved peak qubits, 107,127,345 ns physical
completion and 116,787,945 ns reserved return. The opaque assembly audit also reverses the
order of the seven caller preparation blocks and requires the same resource result.

`ReadoutReservations` checks the **3,336 immediate source reservations**, retaining all 243
opaque extraction calls. `SourceReservationProjection.exact` proves these are precisely the
reservations of the canonical source layout. Checking capacities never evaluates a callee's
physical instructions. The parent returns at **116,787,945 ns**, with this full-call envelope:

| Resource | Reserved capacity | Unit |
| --- | ---: | --- |
| Gates | 96 | total |
| Factories | 0 | total |
| Decoders | 12 | total |
| Classical communication | 192 | bits/us |
| Routing | 12 | qubits/us |
| Ancilla preparation | 20 | qubits/us |

`service_capacities_iff` proves that admission of these source-service reservations is equivalent
to the six componentwise capacity inequalities. The necessity direction uses an actual
positive-duration extraction reservation, not an assumed demand. This equivalence concerns
service capacities with primitive latencies fixed; qubit storage, protocols and deadlines have
their own proofs. A factory-free readout imposes no positive factory demand.

`ReadoutReservedPeak.exact_peak` sharpens the reserved-memory result to **exactly 2,871 qubits**.
One active-phase witness supplies the attained peak; `CallMemoryPeakAssembly.iterations_peak`
carries it through cleanup and later iterations using their saved local rules. It preserves
the earlier peak and derives event sorting and call-ID rebasing. `physical_fits_reservation`
then proves that the whole physical execution fits this reserved peak. This attained reserved
peak is not a scheduling-independent physical qubit lower bound. The independent routing-work
time floor remains **85,536,000 ns** on the fixed 12-qubits/us machine.

Run `audit_reservations.py` after the `proofs.json` build. Its report is written only after fresh
dependency checks, an independent Lean import, source binding, and the seven passing/eight
refusing VM controls above. It does not count this result as full VM admission or a paper proof.

Two performance rules support the boundary. `LinearMaterialize.materialize_eq` proves an
accumulator-based local list builder exactly equal to the existing finite materializer, including
failures, lexical scopes, fuel and output order. The real extraction's `Trace.materialized` uses
this theorem; candidates live separately in `TraceData` and carry no proof authority. Caller
loops still compose saved source derivations. `BorrowedExecution.ports_of_run` derives the exact
borrowed-input set from a saved successful lifetime run and coverage of never-allocated input
keys. This avoids reconstructing first-use order and scanning a large trace a second time.

`ReadoutPorts`, `ReadoutStorage` and `ReadoutCall` now seal the enclosing readout call using the
saved execution and nested contracts. Exactly 2,187 data ports are borrowed, 684 additional
private slots are reserved, and no private allocation is returned. `ReadoutVM.certificate`
combines that call with physical execution, source ownership and completion in the canonical
`VMResources.Certificate`. Its upper bound is 2,871 qubits and a 116,787,945-ns call return;
the independent routing-work floor is 85,536,000 ns. All these modules pass a fresh transitive
Lean build, including the printed lower-bound bridge `ReadoutVM.authored_lower`.
`VM_BOUNDARY_AUDIT.json` records 199 clean-check invocations, exact source binding, a full VM
execution matching all five expected totals, and all seven positive/eight negative controls.
The independent Lean import took 212.228 seconds; the VM run and controls took 308.053 seconds.
The fresh build has zero stale modules. The initial extraction/input proofs still have a
substantial cold-build cost; this milestone does not establish fast full-workload retuning.

Use `vm_boundary_proofs.json` with `scripts/system_resource_build.py` and `inputs.json`, then
run `audit_vm_boundary.py`. It checks fresh artifacts, the exact source text, full-file VM
execution, and the seven passing/eight refusing controls before writing `VM_BOUNDARY_AUDIT.json`.
[CONTRACT.md](CONTRACT.md) exposes the stored boundary and the meanings of its quantities.
The public `resource_interface` clauses still need to be attached and proved for this listing;
the missing declarations must not be mistaken for a completed public abstraction boundary.
The full GE2021 Shor program additionally needs its full parameter witness, arithmetic and
factory contracts; the three-position caller geometry is currently this small witness.
This small witness is not the RSA-2048 workload. Complete paper resource theorems remain
0/3; this readout certificate is not counted as a paper theorem.

</details>
