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

From the repository root; the Lean build is a substantial run:

```powershell
python -X utf8 scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021Readout/vm_boundary_proofs.json --inputs-json FormalRV/Examples/GE2021Readout/inputs.json --jobs 2
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/readout.sysprog --json --validate-resources
```

The resource VM validates the listing at 2,871 qubits; its run-time bound is the
116,787,945 ns of the last call return. This is the case `ge2021_readout_component` of
[`system_symbolic.cases`](../../../ftq_vm/ocaml/test/cases/system_symbolic.cases). A quicker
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

On the committed listing, which shares the implementation, the resource VM gives a peak of
2,871 qubits and a run-time bound of 116,787,945 ns, the last call reservation. It reserves
what the printed contracts declare: 96 gates, 12 decoders, 192 bits/us classical traffic,
12 qubits/us routing and 20 qubits/us preparation, and no factory. Physical completion by
107,127,345 ns is `ReadoutCompletion.root_completion`, and `ReadoutServices` proves that
12 gates and one decoder suffice with the same three bandwidths.
A single-iteration witness uses 1,413 qubits with a 9,947,515-ns run-time bound.

The old candidate budget omitted other blocks' maintenance reservations. The specification
now includes a conservative window for every resident block, decoder batches and active
extraction/surgery. **`ReadoutVM.certificate` now passes a fresh transitive Lean build for the
complete small-readout file, and the resource VM validates that file.** The full RSA-2048
GE2021 resource theorem and the public interface declarations remain unfinished.
[CONTRACT.md](CONTRACT.md) gives the current reviewable boundary and bounds.

`../RoutingLadder` and `../SizedDecode` hold the small Lean certificates of the bounded routes
and of the sized decoder. `../GE2021Round` isolates the local extraction implementation for
reuse in the compositional proof.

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
in disjoint 40-ns intervals, then one 17-ns decoder consumes both records. Lean and the
resource VM agree on the concrete upper bound of 2 qubits/97 ns; Lean also proves the authored
lower bound of 1 qubit/17 ns for every admitted retiming of the same instructions. The
resource VM refuses decoding one nanosecond before a producer completes (`RECORD_NOT_READY`). It validates
the listing without its decoder and counts the two record bits in the report-only finding
`syndrome_never_decoded` of `protocol_findings`. On a machine and budget enlarged for two
concurrent calls it validates overlapping opaque calls sharing that data qubit when their
internal quantum uses do not overlap, and counts nothing. Both rules are among those listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These verdicts, and those this
README states for controls on `readout.sysprog`, are cases of
`ftq_vm/ocaml/test/cases/ge2021_readout_controls.cases`.

Run the resource VM on the two listings from the repository root:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/readout.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Readout/open_round_control.sysprog --json --validate-resources
```

The first validates the default witness at 2,871 qubits with the 116,787,945-ns call return
as its run-time bound. The second validates the small control at 2 qubits and 97 ns.
Neither verdict is a complete readout or full-paper resource theorem.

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

The resource VM validates the actual one-iteration readout (witness `pieceLen=0, dataBlocks=1`)
at these 1,413 qubits, with a 9,947,515-ns run-time bound. The complete readout still needs
prefix/suffix execution, source-loop assembly, integration of the maintenance components,
global SSA/ownership, and final admission; no full-paper theorem is claimed.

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
The preparation now has the Lean proof below.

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

The Lean bound of 82 is local; the resident caller frame is proved below.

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
materializing its loop. Supply changes should enter through this parameterized
interface; editing the cached baseline input file still invalidates its import dependants.
Primitive latency changes and newly optimized schedules need additional timing proofs.

Measured on 2026-09-16 in a fresh Lean process: fresh import 22.82 s; the eight-check capacity
suite (including its own fresh import) 47.58 s. Input freshness validation took 0.97 s and
environment setup 3.46 s. These were measurements, not timing guarantees; they did not time
rescheduling, the VM, or a complete Shor proof.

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
A component theorem is not counted as a full readout or paper certificate.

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
It remains a necessary capacity bound, not a proof that the emitted schedule is optimal or a
replacement for causal constraints.

The routing floor counts 3 readout iterations × 3 patches × 27 extraction rounds ×
4,212,000 service-work units per round. The units are capacity in qubits/us multiplied by
duration in ns. Surgery and other nonnegative work are omitted, so this is a conservative
floor. It does not assume the compiler's order or a particular assignment of start times.
Primitive durations remain fixed. Changing routing capacity changes the floor through
`ReadoutLower.every_schedule`; changing primitive durations requires updated timing evidence.

The 107,127,345-ns theorem is a completion bound on the emitted instructions. **It is not yet
the full upper resource certificate.** Callers retain the black-box reservation until
116,787,945 ns; they cannot infer an earlier return from the physical completion alone.
The resource VM validates the listing at 2,871 qubits and takes that 116,787,945-ns
reservation as its run-time bound. It refuses the listing at classical bandwidth 191
bits/us (`CAPACITY_NOT_ADMITTED`) and at routing latency 1,501 ns (`QUBIT_BUSY`). With the
19,656-bit final decode of every iteration reading `syndrome[0:19655]`, a zero syndrome base, it
validates the listing and counts
19,656 bits in the report-only finding `read_unwritten` and 58,968 in
`syndrome_never_decoded` of `protocol_findings`; both rules are among those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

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

The printed listing's contracts reserve the wider envelope of 96 gates and 12 decoders. The
resource VM refuses the listing on a machine one unit short of that envelope on any service
axis (95 gates, 11 decoders, 191 bits/us classical, 11 qubits/us routing or 19 qubits/us
ancilla preparation) and on a machine of 2,870 qubits (`CAPACITY_NOT_ADMITTED`).
No VM result is admitted as a proof premise.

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

`CallerFinalizationGeometry` identifies all five actual final instructions at every caller
position. It proves the two decoder input widths (19,656 and 54 bits), the exact final
completion timestamp and the 55 released ancilla identities' total count. This source
identification does not itself prove that the releases execute successfully.
`CallerDecodeAdmission.from_caller` now proves the actual first final decoder succeeds after
the connected prefix/maintenance chain and closes every pending syndrome, assuming the
incoming caller history was already closed. Availability and readiness follow from child
postconditions. The theorem does not assume a successful decode or enumerate 19,656 records.
The sized input stage is 102,375 ns at 192 bits/us, followed by 12,000 ns decoder latency.

At this checkpoint whole-readout resource closure remained unproved.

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

The resource VM validates the listing at **2,871 qubits**. Its run-time bound is the
**116,787,945-ns** call reservation, above the **107,127,345-ns** completion that `bounds`
proves. It refuses the under-capacity machines above for qubits, gates, decoders and all
three bandwidths. The loop proof reuses saved gadget contracts.

`ReadoutFile.certificate` now packages this proof as the existing canonical
`ProgramResourceBounds.Certificate` for **the actual parsed file**. It binds the printed
machine, witness, program budget and all declared register widths to the same execution.
`physical_bounds`, `qubit_floor` and `time_floor` expose the sharper bounds in the file's
actual environment. The bridge from leaf environments uses `ClosedEnvironmentResources`;
it applies only after proving the instantiated root instructions contain no free names.
`RegisterBoundsComposition` reuses leaf address bounds through nested loops and offsets.
The declared widths are 2,187 data, 236,037 ancilla, 590,817 classical and 531,687 syndrome
identities; these address-space sizes are distinct from the 2,871 live-qubit bound.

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
remain covered by the existing physical certificate. On the small listings of
`../CallBoundary` and `../CallCompletion` the resource VM refuses premature output use, shared
borrowed inputs, short call deadlines, and leaked or under-counted factory workspace; these
are cases of [`call_boundary.cases`](../../../ftq_vm/ocaml/test/cases/call_boundary.cases) and
[`call_completion.cases`](../../../ftq_vm/ocaml/test/cases/call_completion.cases).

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

The resource VM validates the full file at 2,871 peak qubits, with the 116,787,945-ns reserved
return as its run-time bound.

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

This reserved-peak result is not counted as full VM admission or a paper proof.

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
The resource VM validates the listing at this certificate's upper bound, 2,871 qubits and
116,787,945 ns. The fresh build has zero stale modules. The initial extraction/input proofs
still have a substantial cold-build cost; this milestone does not establish fast
full-workload retuning.

Use `vm_boundary_proofs.json` with `scripts/system_resource_build.py` and `inputs.json`, then
run the resource VM on `readout.sysprog` with the command above.
[CONTRACT.md](CONTRACT.md) exposes the stored boundary and the meanings of its quantities.
The public `resource_interface` clauses still need to be attached and proved for this listing;
the missing declarations must not be mistaken for a completed public abstraction boundary.
The full GE2021 Shor program additionally needs its full parameter witness, arithmetic and
factory contracts; the three-position caller geometry is currently this small witness.
This small witness is not the RSA-2048 workload. Complete paper resource theorems remain
0/3; this readout certificate is not counted as a paper theorem.

</details>
