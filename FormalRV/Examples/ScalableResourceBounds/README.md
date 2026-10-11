# Concrete upper bounds and independent lower bounds

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

An upper bound comes from a feasible schedule; a lower bound needs compulsory work or dependencies that survive rescheduling. Here the causal extraction floor includes 550 ns measurement plus 10,000 ns decoding. Sequential and parallel schedules can have different admitted completion times and peaks.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `LoopedPrivatePorts.lean`, `OwnershipDecision.lean`, `OwnershipParts.lean`, `PermutedPortsTemplate.lean`. Those claims do not provide a current certificate.

Current local source: [ArithmeticRouteHistory.lean](ArithmeticRouteHistory.lean), [BorrowedInputPartsControls.lean](BorrowedInputPartsControls.lean), [Causal.lean](Causal.lean), [ClockedPrimitiveLocal.lean](ClockedPrimitiveLocal.lean), [Compare.lean](Compare.lean), [CompletionParts.lean](CompletionParts.lean), [ExpansionParts.lean](ExpansionParts.lean), [LoopChunks.lean](LoopChunks.lean), [MemoryParts.lean](MemoryParts.lean), [MixedCallDecoder.lean](MixedCallDecoder.lean). See [the directory](./) for the remaining modules. File presence is an inventory check, not a fresh proof build.

## Check a current certificate

From the repository root:

```sh
lake build FormalRV.Examples.ScalableResourceBounds.Compare
```

This checks the selected component; it is not a whole-paper theorem.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

All listings contain an explicit machine, helper reservations and a named program
resource contract. `qubits`/`runtime` are upper bounds;
`qubits_min`/`runtime_min` are lower bounds, with `total`/`ns` units.

| Listing | Admitted execution | Declared time interval | Declared qubit interval | Lean certificate |
|---|---|---|---|---|
| `causal.sysprog` | 25,700 ns, 10 qubits | [10,550, 25,700] ns | [9, 20] | `Causal.lean` |
| `parallel.sysprog` | 16,725 ns, 17 qubits | [10,550, 25,700] ns | [9, 20] | `Parallel.lean` |
| `service.sysprog` | 16,725 ns, 17 qubits | [2,000, 25,700] ns | [9, 20] | `Service.lean` |
| `loop_chunks.sysprog` | 8,768 ns, 1 qubit | [8,768, 8,768] ns | [1, 1] | `LoopChunks.lean` |
| `wide_ledger.sysprog` | 411 ns, 65 qubits | [411, 411] ns | [65, 65] | `WideLedger.lean` |
| `primitive_local.sysprog` | 1,575 ns work, 1,600 ns return, 3 qubits | [1,301, 1,600] ns | [1, 3] | `PrimitiveLocalParts.lean` |
| `arithmetic_route_history.sysprog` | 7,800 ns, 2 qubits | [3,300, 7,800] ns | [2, 2] | `ArithmeticRouteHistory.lean` |

`ArithmeticRouteHistory.vmReused` admits the actual file, including its gadget reservations,
program bounds and source obligations. Its physical execution is reused from the syntactically
distinct literal-operand example through `OperandNormalization`, which preserves execution,
service work and SSA. The resource VM validates equivalent closed arithmetic and refuses free
parameters (`UNBOUND_PARAMETER`) and insufficient routing bandwidth (`CAPACITY_NOT_ADMITTED`).
It validates the listing whose decoder reads the wrong record and counts it in the report-only
findings `read_unwritten` and `syndrome_never_decoded` of `protocol_findings`; a read with no
completed producer is refused by the Python VM (`RECORD_NOT_READY`), under a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/arithmetic_route_history.cases`.
`NamedOperandControls.lean` checks the generic named-base reuse theorem at arbitrary nonzero
seeds, shifts and epochs, with explicit microsecond conversion and all operand fields present.
It also proves why base subtraction is excluded: natural subtraction does not in general
commute with relocation. Free workspace/consumption/record endpoints and variable payloads
or relative times fail this fixed-shape template rule.

The first three listings are distance-three surface extraction followed by decoding. Machine values
are provisional test assumptions, not a claim about a paper's physical machine.
The sequential and parallel witnesses have identical machine and resource contracts,
including helper reservations. The upper theorems give the exact observed results,
which may be stronger than the common authored budget used for comparison.
The upper certificates include ownership, protocol, source completion, all machine
service capacities, gadget reservations and SSA checks.

The causal floor is measurement latency (550 ns) plus decoding latency (10,000 ns)
along an actual shared syndrome record. It applies to every admitted retiming that
preserves the source dependencies. The qubit floor is the nine initial data qubits.
`Parallel.every_admitted_schedule` states this universally, independently of the
selected schedule's timestamps.

The work example deliberately selects a different proof rule: eight routing requests
cover 32 total qubit operands. At 1,000 ns per request and 16 qubits/us capacity,
routing work forces at least 2,000 ns. This floor is weaker than the causal floor,
but exercises the separately kernel-checked capacity argument. It uses exactly the
integer service rates charged by the VM and Lean, including per-request rounding.

`Compare.lean` proves equality of the machine and contracts, preservation of the
complete instruction multiset and that the
admitted parallel execution finishes before 20,000 ns. Thus the old observed
25,700 ns makespan is not a universal lower bound. The independent VM additionally
compares every quantum and classical identity's ordered instruction stream.

The scheduler regression covers route-bundle invalidation: rerouting one member
invalidates the entire old bundle, even if the next gate uses another member. A
mutation that starts the second route at 1,325 ns is rejected with `ROUTE_REQUIRED`.
The fixed schedule waits until 1,375 ns. Source release does not erase the ordering
obligation to the old bundle's users.

Recompile `parallel.qec` with `parallel.machine` and `parallel.sysspec` for the parallel
listing, or with `service.sysspec` for the work-bound listing. Build the corresponding Lean
modules and run `python -m unittest ftq_vm.test_scalable_resources` for independent
VM controls, including recompilation of the routing regression.

These complete small certificates do not establish universal OCaml compiler
correctness or large-paper proof scalability. The distance-25 component's faster
schedule passes the VM; its complete Lean certificate remains unconfirmed.

`SharedSource.lean` checks the new bounded source definitions against the original
reader by definitional equality, on a long distance-seven helper and a parametric
nested-call/loop example. Both equalities use no axioms. Sharing does not change the
source tree or replace any gadget proof with an assumption.

`CompletionParts.lean` tests `completion_by_parts`, which assembles the existing
`SourceCompletion.check = true` obligation with proved sequence, call and loop
rules. Proof construction uses an explicit work list and checked theorem pieces.
The tests cover the parallel extraction, nested calls and loop trips, rejection
of an impossible deadline, and rejection after increasing decoder latency.
These are completion checks; the separate full certificates above additionally
check ownership, SSA, protocol and capacity. This tactic currently instantiates
the printed witness and does not synthesize a universally quantified family proof.

`OwnershipDecision.lean` checks the proved primitive-only shortcut for the existing
whole-call ownership predicate. It accepts overlapping calls on disjoint data and
consecutive calls on the same data, but rejects overlapping calls (or a call and a
primitive) sharing a qubit. Primitive-only regions still require the separate full
physical admission checks; this ownership shortcut proves none of those conditions.

`OwnershipParts.lean` tests automatic construction of the canonical ownership
certificate from local expansion and exclusion proofs, including nested loops and
calls and disjoint overlapping calls. Its regions are proved equal to the old
checker on the nested and disjoint fixtures. A duplicated concurrent call is
rejected. A second control shares data across overlapping call spans while its
internal H gates occur at disjoint times; both Lean and the VM reject that case,
so encapsulation cannot be bypassed by inspecting a callee's idle gaps.
The distance-25 audit now has both source completion and whole-call
ownership certificates, each checked under a 3 GB kernel limit; its complete
resource certificate is still pending.

`LoopChunks.lean` is a complete upper/lower certificate for 64 opaque `pulse` calls
inside a witnessed loop. Its different machine uses a 137 ns one-qubit gate and
one gate slot: mandatory work is `64 * 137 = 8768` ns, exactly matching the schedule.
This lower bound quantifies over admitted schedules of those instructions. It
does not claim an algorithmic lower bound allowing gate cancellation or replacement.
The source and loop proofs cross the 32-step proof-piece boundaries. VM controls
increase the gate duration to 138 ns (call span rejected), decrease it to 136 ns
(old work evidence insufficient), then reschedule and update both bounds to 8704 ns.

`MemoryParts.lean` checks the canonical opaque-memory execution in segments of
32 events. Its resulting states exactly match the existing full loop and parallel
certificates. The generic `CallMemoryAssembly.certify_eq` theorem also proves that
an assembled certificate is exactly the result of the original executable checker.
Every segment retains the complete incoming allocation ledger, active frames,
borrowed-qubit locks and peak; segment boundaries do not reset any resource state.
A long-lived frame crosses multiple segments while another qubit receives 40 calls:
the peak remains seven qubits. Returning and reusing the same borrowed/private
identities at a shared timestamp has peak four; overlapping borrowed use and
duplicate initial identities are rejected. These hand-written frame summaries test
memory admission, while source-bound gadget implementations still require their
separate lifetime, service, return and SSA contracts. The assembler computes a
concrete execution witness; its composition and checker-equivalence theorems are
general, but it is not a universally quantified symbolic proof synthesizer.
Large combined service admission is not established by these tests, and the
standard whole-program command still uses its existing service traversal.

The memory tests also run the parallel extraction's individual primitive operations
and prove exact equality with its original physical allocation ledger. Raising
preparation latency from 250 to 251 ns rejects the unchanged first-use schedule.
Segment equations are checked synchronously in the kernel, without a preceding
duplicate interpreter reduction. No resource condition is weakened.

`TraceSharing.lean` checks that `sys_trace` preserves its exact operation list while
storing large traces in transparent pieces of 64 operations. The empty, boundary
and 130-operation cases are definitionally equal, including intentionally unsorted
timestamps and instruction fields.

`ExpansionParts.lean` tests source-linked traces on parallel and nested examples.
`source_expands_by_parts` checks an existing trace; `source_trace_by_parts` returns
the operations together with their canonical `Materialize.Expands` proof. Both
reuse the ownership assembler's existing traversal. The second form avoids one
large post-hoc trace comparison and now proves the distance-25 component's exact
source expansion under a 3 GB limit. Omitting an operation is rejected by the
checking form. These source proofs do not establish upstream QEC quantum correctness.

Resolved primitive operations are now stored directly, rather than retaining runtime
dependencies on the complete gadget declarations through argument projections. The
large source proof still passes under 3 GB, and its first 32 operations can be read
and admitted with all 625 initial data qubits under the same limit.

Memory proof segments are configurable with `sys.memoryAssembly.segmentEvents`
(positive, default 32). One-event and 32-event runs produce exactly the same state
on the long-lived frame test. Identity buckets of at most 32 leases and balanced
concatenation nodes are shared between states; the original run equation still checks all leases
and frames.
Initial `dataInputs n` uniqueness reuses its existing theorem for every `n`.

`PrimitiveCallMemory.of_storage` derives a primitive gadget's canonical memory
certificate from its existing storage contract. Its general stable-order theorem
eliminates a second per-gadget sort proof. `GadgetServices/ParametricCalls.lean`
now uses this rule for every qubit index. It applies to the primitive action list;
parents containing opaque calls retain their separate memory obligations.

`wide_ledger.sysprog` and `WideLedger.lean` certify 65 qubits and exactly 411 ns:
three mandatory 137 ns gates share one gate slot. Gates touch indices 31, 32 and 64,
crossing the shared-lease boundaries, while all untouched data remain allocated.
The split and reused memory certificates exactly match the canonical physical
ledger. VM controls reject 64-qubit capacity and reject the old 411 ns lower bound
after increasing the number of gate slots to two.

Automatic source admission now uses the same `CallContractAssembly.LocalProof`
record as manual composition; its declaration lives in `LocalCallContract.lean`.
The typed registry selects storage reuse only when every immediate action is
primitive. `Registry.localProof_eq` proves equality with the original memory,
peak and return checks. `GadgetServices/LocalStorageReuse.lean` checks every local
qubit index and distinguishes 100 ns primitive readiness from the opaque call's
1000 ns return. Parent calls retain the full borrowed-qubit reservation.

Shared lease data now use identity buckets of at most 32 entries and a balanced
concatenation tree. Releasing a qubit no longer shifts every later bucket. A
data-shape diagnostic on the VM-admitted 5,209-operation component counts 36,559
distinct concatenation nodes, down from 111,786 with positional suffix sharing;
stored lease entries fall from 282,396 to 201,400. These are storage measurements,
not an accepted large Lean resource certificate. The earlier full run exceeded
the 3 GB kernel limit after at least 2,096 checked single-event segments.

`PrimitiveLocalParts.lean` uses `primitive_local_by_parts` to construct a local
gadget's canonical storage/memory contract from one segmented execution. The
general `PrimitiveCallMemoryConverse.run_eq` theorem equates primitive memory and
lifetime execution, including rejection. `CallLifetimeContract.certifyFromRun_eq`
and `LocalProof.certifyMemory_eq` prove agreement with the original admission
checks. Both storage entry points share one validator for named budgets, operation
windows, borrowed inputs, returned ancillas and readiness. Opaque parent contracts
remain separate and still reserve their full call interval.

The new hand-written fixture uses 1,301 ns preparation, 137 ns gates and an
ancilla bandwidth of 2 qubits/us. Two ancillas plus one borrowed data qubit require three
qubits. Work ends at 1,575 ns, both ancillas are released, and the gadget returns at
1,600 ns. Its full VM resource certificate includes source completion, ownership,
service reservations, protocol and SSA. The local data lease becomes ready at
137 ns, while the caller sees it locked until 1,600 ns.

`DeclaredOperationLowerBounds.OperationCertificate` connects the existing general
primitive-latency theorem to named lower clauses. Every admitted reordering and
retiming of the same payloads requires at least 1,301 ns here. This neither uses
the observed finish nor claims the lower bound is tight. The operation-bound
command handles this preparation example without requiring a measurement/decoder
pair; selection among lower-bound methods is still explicit.

Seven independent VM tests accompany this fixture in
`ftq_vm/ocaml/test/cases/primitive_local_assembly.cases`. Lean additionally rejects a 1,574 ns call
return and proves that the old latency evidence no longer holds with a 1,300 ns
preparation parameter. Missing releases fail local return admission even though
the primitive memory interpreter can describe the still-allocated final state.

`PrimitiveTemplateParts.lean` registers the segmented local proof through
`CallTemplateSynthesis.Template.ofProof`. The general `seed_eq` theorem proves
agreement with canonical seed admission, which now delegates to the same local
validator instead of duplicating its conditions. The existing source assembler
reuses this supplied proof for a complete caller resource certificate. A separate
caller scope reconstructs private identities 40 and 41 automatically; missing
templates and unbound actual arguments are refused. The VM confirms the relocated
program still allocates only two ancillas and peaks at three qubits, despite its
larger virtual namespace. This does not introduce transport for changed timing
or eliminate all source-body construction during template instantiation.

The historical distance-25 attempt with balanced data sharing stopped at checkpoint
3,920 under the 3 GB limit. The later `Surface25Memory` module completed all 5,209
operations, saved its proof and was independently imported. `Surface25ServiceBounds`
also proves all six primitive service axes. These do not by themselves admit the
enclosing opaque call.

`permuted_ports.sysprog` and `PermutedPorts.lean` add a complete source with two
parallel 137 ns gates, a 750 ns measurement, a 1700 ns decoder, and a private ancilla
prepared in 1250 ns and explicitly released. Physical execution and the opaque call
both finish at 2587 ns with a three-qubit peak. The printed lower bounds are two
qubits and 1700 ns; the latter is a conservative mandatory-decoder bound, not a claim
that the chosen schedule attains it.

The gadget first uses data inputs in order `[1, 0]`. `PermutedPrimitiveStorage.ofRun`
assembles its original storage contract from the saved `[0, 1]` execution, retaining
all budget, readiness and return obligations. Eight cases of
`ftq_vm/ocaml/test/cases/permuted_ports.cases` check both orders, missing decoding/release,
gate and classical capacities, and changed preparation and measurement latencies. The
resource VM validates both orders and refuses the missing release (`ANCILLA_LEAK`), the
two capacity controls (`CAPACITY_NOT_ADMITTED`) and the two latency controls (`QUBIT_BUSY`,
`RECORD_NOT_READY`). It validates the listing without the decoder and counts its bit in the
report-only finding `syndrome_never_decoded` of `protocol_findings`; an undecoded syndrome
is refused by the Python VM (`PENDING_SYNDROME`), under a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

`BorrowedInputPartsControls.lean` exercises the exact parsed ports, empty input and
65 distinct ports crossing two 32-item boundaries. Wrong and missing identities are
rejected by the proof builder. Its synthetic footprints establish inference properties
only; they do not claim execution or resource admission for another program.

`PermutedPortsTemplate.lean` feeds this saved local proof through the canonical template
assembler and proves full caller admission, including exclusive use of both borrowed inputs
until 2587 ns. `PrimitiveServiceGroups.lean` checks exact primitive reservations, refusing an
early return, insufficient classical bandwidth and an extra simultaneous gate. The generic
grouping rule retains duplicates and proves equality with the original parent checker.

`PrimitiveCallAssembly.lean` also constructs that complete caller from the saved primitive
source expansion. The primitive-only rule explicitly refuses a nested call, preserving the
opaque boundary. Its proof result uses the same source layout and registry as normal admission.

`looped_private_ports.sysprog` exercises a loop inside a gadget with a different machine:
700 ns preparation, 180 ns gates, one gate slot and 2 qubits/us ancilla bandwidth. Each of
three iterations prepares one fresh ancilla identity, applies two sequential gates and releases
the ancilla. Three declared data qubits plus one live ancilla give a four-qubit peak; the physical
finish is 3260 ns and the opaque return is 3300 ns. `LoopedPrivatePorts.lean` proves full source,
service, protocol and SSA admission, preserves all three input locks until return, and proves
the printed lower bounds of three qubits and 2100 ns for every admitted instruction-preserving
schedule. The time floor is a conservative ancilla-service work bound, not a tight optimum.

Seven independent VM controls include the initial mistake caught during development: reusing
the same retired ancilla identity in later iterations. Fresh SSA identities preserve the
four-qubit peak because release permits reuse of physical capacity. Missing release, too little
ancilla bandwidth, changed preparation/gate latency and a shortened call span remain rejected.

`permuted_decoder_band.sysprog` uses another machine: 900 ns measurement, 1700 ns decoding,
one decoder and 4 bits/us classical bandwidth. Two parallel measurements produce syndrome
12 and then syndrome 11; the decoder reads band 11:12 at 900 ns. `PermutedDecoderBand.lean`
proves full VM admission, a two-qubit peak and a concrete 2600 ns finish. A measurement-to-
decoder dependency proves the same 2600 ns floor for every legal order-preserving retiming.
Thus this small example attains its proved causal lower bound. The general decoder rule
reuses the actual prefix proof despite the nonzero record base and reversed producer order.

Five cases of `ftq_vm/ocaml/test/cases/permuted_decoder_band.cases` cover the exact result,
a decoder one nanosecond too early, an omitted syndrome input, no decoder slot and
insufficient simultaneous classical bandwidth. The resource VM gives the exact result and
refuses the early decoder (`RECORD_NOT_READY`) and the two capacity controls
(`CAPACITY_NOT_ADMITTED`). It validates the listing with the omitted syndrome input and
counts that bit in the report-only finding `syndrome_never_decoded`; the Python VM refuses
it (`PENDING_SYNDROME`, a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`).
`ProtocolAssemblyControls.lean` additionally checks the same segmented protocol builder on
the existing route/decoder latency examples, including missing routes and orphan syndromes.

`repeated_route_history.sysprog` calls the same two-data-qubit gadget three times. Each call
routes for 700 ns, performs a 300 ns CNOT, measures for 500 ns and decodes for 1100 ns. The
two-qubit peak and 7800 ns upper bound include the whole-call borrowed-qubit reservations.
The printed 3300 ns lower bound is conservative: three decoder jobs require that much service
time on one decoder under every admitted instruction-preserving schedule.

`RepeatedRouteHistory.lean` uses the saved local protocol runs through actual previous-call
histories, and connects the resulting run to a complete VM resource certificate. The automatic
mixed-plan assembler is checked on the same calls. Earlier decoded records remain, a pending
foreign syndrome is not hidden, and an old route is removed only when a real instruction
invalidates it. A continuation that still needs an invalidated route is refused. The example
also shows why requiring every foreign route to remain unchanged was too restrictive for
sequential calls using the same borrowed data.

Eight cases of `ftq_vm/ocaml/test/cases/repeated_route_history.cases` cover the result,
3 qubits/us routing bandwidth for two routed qubits over 700 ns, 2 bits/us classical bandwidth
for a 500 ns measurement, decoder capacity, route latency, missing routes/decoding and
overlapping calls with shared borrowed qubits. The resource VM gives the result and refuses
the routing, classical and decoder capacity controls and the overlapping calls
(`CAPACITY_NOT_ADMITTED`) and a longer route latency (`QUBIT_BUSY`). It validates the
listings without the routes and without the decodes, and counts them in the report-only
findings `gate_without_route` and `syndrome_never_decoded`; the Python VM refuses them
(`ROUTE_REQUIRED`, `PENDING_SYNDROME`, rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`).

`variable_call_decoder.sysprog` varies each opaque call's size and duration and follows it
with a nested decoder loop. Its separate machine uses 300 ns preparation, 500 ns measurement,
700 ns decoding, 4 qubits/us ancilla bandwidth and 2 bits/us classical bandwidth.

| Iteration | Private samples | Call interval (ns) | Decoder intervals (ns) |
| --- | --- | --- | --- |
| 0 | 0 | 0 to 0 | none |
| 1 | 1 | 3000 to 3800 | 3800 to 4500 |
| 2 | 2 | 6000 to 7600 | 7600 to 8300; 8300 to 9000 |

Each sample prepares one ancilla for 300 ns, measures for 500 ns and releases it. The retained
data input plus one live private ancilla gives an exact two-qubit peak, including the data
that the gadget never touches. Three samples produce 12 physical instructions. The printed
program bounds are 1 to 2 qubits and 3600 to 9000 ns: the lower time bound follows from 7200
units of reserved classical service work divided by the two-unit capacity. The concrete
schedule supplies the upper bound; optimality is not asserted.

`VariableCallDecoder.lean` proves the complete resource certificate for this parsed source.
`VariableCallFamily.lean` separately proves canonical memory assembly for every iteration
count, including empty calls and variable-length suffixes, using `ClosedMixedCallFamily`.
Its three-iteration actions equal those of the parsed source, and its final memory state
equals the independent canonical checker result. Physical protocol and service obligations
are still required separately; a memory certificate alone cannot establish a program bound.

The nine VM regressions vary ancilla/classical bandwidth, decoder count/latency, call spacing,
qubit capacity and SSA freshness, and reject a singleton route in the routed sibling example.
`RouteArity.lean` proves that a singleton route has no complete physical resource certificate,
even though it passes the preliminary supported-instruction predicate.

</details>
