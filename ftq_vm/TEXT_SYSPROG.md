# Current text-driven resource audit

**Role.** This document describes the Python VM `sysprog.py`. It is a test oracle, not the evaluator
of record: the OCaml VM (`ocaml/resource_vm.ml`, [SYMBOLIC_OCAML.md](SYMBOLIC_OCAML.md)) admits, and
the Python VM is to be retired once the rules only it checks are ported there (owner decisions of
2026-10-10 and 2026-10-11).

Named program and gadget resource clauses accept scalar natural expressions with explicit
units, for example `runtime: 3000 + 800*n ns`. The program uses its witness; each gadget call
uses its own formal arguments over the file globals. An undeclared resource parameter fails
parsing even in an unused scope. Units remain mandatory, and machine/factory inputs remain
numeric. The existing expression evaluator supplies truncated subtraction, natural division
and remainder, and right-associative powers. The compiler refuses arithmetic overflow.

Retained self calls may execute when one fixed natural scalar argument strictly
decreases throughout the active call chain. Mutual recursion, switching rank
coordinates, and more than 256 active calls refuse. Expansion limits, declared
call spans, record checks and allocation ownership remain enforced.

`FormalRV/Examples/CompiledTextGuards/*.symbolic.sysprog` contains machine-specific upper and
lower formulas proved in Lean for all loop counts. VM testing changes only `witness n=...`.
The VM still checks each realized upper budget and its independent lower-bound evidence.
Per-call services and private-qubit reservations use that call's evaluated specification.

From `C:\Users\yezhu\Documents\FormalRV`:

```powershell
python -m ftq_vm run-sysprog FormalRV/Examples/SystemAudit/factory.sysprog --json
python -m unittest ftq_vm.test_sysprog
python -m ftq_vm.audit --lean --report compiler/_scratch/resource-review/TEXT_RESOURCE_AUDIT.json
```

The first command reports 4 peak physical qubits and 6000 ns completion. Omitting `run-sysprog`
also works when the first argument ends in `.sysprog`. Python's standard library is sufficient.
The optional Lean audit requires the repository's Lake toolchain and dependencies.

There are three independent sources of evidence:

1. Hand calculations in `FormalRV/Examples/SystemAudit/expected.json` and the source comments.
2. `sysprog.py`: its own parser, natural arithmetic, loop/call expansion, physical ownership ledger,
   record/route checks, and chronological service sweep. It imports no compiler, Lean evaluator,
   legacy VM cost model, or expected results.
3. `FormalRV/Examples/SystemAudit/Proofs.lean`: the canonical `sys_certify_resources` command reads
   each actual file. Kernel-checked observations and lower bounds use `TextResourceAudit.lean`,
   `ProgramResourceBounds`, and existing lifetime/protocol/machine proofs. No VM output is a premise.

`sys_certify_resources from "path.sysprog"` retains the materialized order.
`sys_certify_scheduled_resources from "path.sysprog"` additionally proposes chronological event
ordering with original IDs as the tie-breaker. The existing `IndexedSchedule`/`ScheduledResources`
certificates check every ID occurs once, preserve each named quantum and record stream, and rerun
the same full admission. Sorting itself is not trusted as a proof. The concurrent private-call
example uses this form; simply concatenating its two bodies would move time backward.

The audit verifies that the hand manifest and authored Lean observation agree, compares the VM
result, optionally builds dependencies and freshly elaborates the proofs, checks proof-gate output,
and records input hashes. Fresh elaboration matters because Lake does not track external `.sysprog`
inputs. Files changing during the run cause failure. A JSON report records checks; it is not a proof.

## Machine, time, and bandwidth

Every machine parameter needs an explicit unit. Required fields are `qubits`, `factories`,
`max_parallel_gates`, `decoders` in `total`; `classical_data_bandwidth` in `bits/us`;
`qubit_routing_bandwidth` and `ancilla_bandwidth` in `qubits/us`; and `gate1q_ns`, `gate2q_ns`,
`measure_ns`, `reset_ns`, `route_latency_ns`, `decoder_latency_ns`, `magic_state_latency_ns`,
`pauli_frame_update_ns` in `ns`. All eight durations must be positive. Capacity may be zero if unused.
`factory_tiles` and independent `cycle_ns` declarations are refused. Existing timing headers, when
present, must agree with the machine. The canonical Lean certificate also requires those headers.

A request for N ancillas occupies `ceil(1000*N/reset_ns)` qubits/us throughout its preparation
interval. Concurrent requests add. Routing and explicit record traffic use the same reservation
rule with their respective durations and units. This is a conservative service reservation model:
fractional rates round upward, and arbitrarily bursty delivery inside the reserved interval is not
modeled. Releases cost zero time and no preparation bandwidth. Factory workspace is charged when
acquired over its production interval; outputs already prepared by an allocation are not charged
twice. Factory internal gate, decoder, classical, and routing reservations add to printed traffic.

An atomic decoder may spell out parametric input time, for example
`c[7:9] -> decode_syndrome rounds=27 input_ns=1500 ns`. The explicit input interval must be
positive; total duration is input time plus `decoder_latency_ns`. Its classical reservation
is `ceil(1000*N/input_ns)`, and one decoder slot and that rate are reserved throughout the full
job. The result becomes decoded at the full completion time. Compute time cannot hide an
undersized input interval. Omitting `input_ns` retains the existing fixed-duration decoder form.
See `FormalRV/Examples/SizedDecode` for different machine profiles, overlapping jobs, compiled
parallel schedules, independent lower bounds, and malformed/over-capacity rejection controls.

Execution windows are half-open. An operation ending at t frees its service before an operation
starting at t. An explicit release at the boundary precedes the next allocation in source order.
Quantum identities and record dependencies cannot move backward in their source stream.

## Runtime checks and diagnostics

The VM checks initial data storage, every allocation, factory workspace, physical aliasing,
preparation completion, exclusive qubit use, explicit release, register bounds, and all six shared
service axes. Two-qubit gates require a completed route; measurements must produce records;
decoding needs completed records; syndrome consumers and frame updates require completed decoding.
A complete program may not leave pending syndromes or live ancillas/workspace.

Named program and gadget budgets are mandatory. A gadget's private allocations must be released
or explicitly declared with `returned_ancilla_qubits`. Borrowed caller qubits cannot be released by
the callee. Gadget width declarations bound footprint cardinality after base relocation; program
widths bound absolute addresses. Calls reserve exclusive access to their entire physical footprint
throughout the declared span, including inactive gaps. Disjoint calls can overlap. Nested bodies
must stay within their parent's span; parent primitives cannot touch a child's borrowed footprint
during its call. Program and gadget runtime budgets also bound declared call spans.

Allocation identities follow SSA across the whole execution. Releasing an ancilla or factory
workspace frees physical capacity but retires its virtual name permanently. A later allocation
of that name fails with `SSA_REALLOCATION`, including the original allocation line. Fresh virtual
names can share released physical capacity; their total count does not determine peak qubits.

Results distinguish `final_time_ns` (last primitive completion, also the Lean observation) from
`reserved_until_ns` (including call spans). `peak_qubits` is the actual allocation-ledger peak.
Errors include a stable code, source line, simulation time, and call stack when applicable.
The primitive Lean budget theorem bounds `final_time_ns`. Both certificate commands now also
produce `source_completion`, whose `all_events_finish` theorem bounds source call returns by the
program budget, including empty callees and nested calls. The VM independently checks
`reserved_until_ns` and parent/child call containment. Keep both certificates: primitive completion
alone must not be presented as the encapsulated program's return-time proof.
Capacity errors include the required capacity and contributing source lines. For example, moving
the gate in `prepare_release.sysprog` to 999 ns produces `QUBIT_BUSY`, with readiness at 1000 ns.
Exit status is 0 for success, 1 for rejected execution, and 2 for CLI/input execution failures.

## Supported scope and open proof obligations

The implemented physical instructions are H/S/X/Z/Sdg, CNOT/CZ/CY, X/Z measurement, allocation,
release, routing, decoding, T/CCZ production, and frame updates. Finite loops, nonzero loop bounds,
nested calls, natural expression arithmetic, explicit witnesses, and ns/µs/ms/s timestamps execute.
`us` is an additional VM spelling; authored examples use the canonical Lean spelling `µs`.
Operation and expression limits fail explicitly. Unknown instructions/callees and recursive calls
are refused. Runtime record guards, unresolved arrays, `ppm_rotate`, and positive opaque
`idle_extract` require further implementation and are refused rather than assigned zero cost.

Both Lean certificate commands now require `source_completion`, `source_ownership`, and
`source_services` companions alongside the canonical physical trace certificate. These bind
source return events, exclusive full-call quantum footprints, and complete service reservations
to the actual text. `SourceServices.Layout` preserves every nested call and loop occurrence;
`ReservationAdmission` proves the finite start-event check bounds all six services at every time.
Each callee's children must fit its authored profile. The caller charges that profile throughout
the full call interval, including idle gaps. Nested admission replaces children with their parent
reservation, preventing double charging.

All called gadgets require gates, factories, decoders, classical data bandwidth, routing bandwidth,
and ancilla bandwidth, with explicit units. The VM rejects missing or partial profiles with
`GADGET_PROFILE`; Lean admission and concrete OCaml scheduling also reject them. Two-field
qubits/runtime specifications can still be parsed for unused declarations, but cannot admit calls.

The existing compiler scheduler honors an explicit profile even when its declared reservation
exceeds the measured implementation peak. It refuses under-declared profiles. Physical qubit peaks come from the expanded allocation ledger. Admission additionally checks
full-call private-memory reservations, described below. Canonical protocol framing, chronological
interleaving, sequential composition, and finite iteration rules now construct global executions
from local contracts. Automatic mixed source-plan synthesis and quantum correctness remain open.

`SourceCompletion` supplies the separate concrete source-return proof. It checks every loop trip,
argument-dependent callee spans, named runtime budgets, and parent containment. It does not turn a
declared runtime upper budget into an unavoidable-work lower bound.

These are physical resource/protocol simulations and proofs, not quantum-state simulation,
stabilizer/lattice-surgery correctness, magic-state consumption provenance, or an error-rate proof.
Explicit positive maintenance is admitted when implemented using those physical instructions;
the four `IdleMaintenance` cases exercise repeated and nested decoded XXXX/ZZZZ checks. Arbitrary
complete DJ/Shor programs and compiler-wide automatic idle coverage remain work to do.
The new small machine and factory numbers are artificial test assumptions, not published estimates.

`python -m ftq_vm.audit_composition --lean` audits these maintenance examples, seven invalid
controls, and the generic lifetime/protocol composition rules. The final composed source certificate
retains all completion, ownership, memory, and service companions. See
`FormalRV/Examples/IdleMaintenance/README.md` for hand calculations and the precise proof boundary.

## Compiler scheduling audit

`python -m ftq_vm.audit --suite SystemScheduling --lean` checks the additional 26 OCaml-emitted
fixtures under `FormalRV/Examples/SystemScheduling`, including concrete parallel schedules and
capacity-limited variants. Eight have matching universal runtime lower bounds; an additional Lean
theorem proves an arbitrary-count source loop bound independently of its printed period. See that
folder's README for the hand calculations and the exact remaining gadget-composition boundary.

`python -m ftq_vm.audit --suite GadgetServices --lean` checks five additional hand-authored files:
overlapping disjoint calls, repeated borrowed-qubit calls, nested contracts, private preparations,
and magic factory workspace. `python -m unittest ftq_vm.test_gadget_services` also tests refusals
for all six service axes, incomplete/unitless profiles, and capacity hidden by primitive idle gaps.
See `FormalRV/Examples/GadgetServices/README.md` for the distinction between primitive completion
and the end of a call's reserved interval.

### Source-call quantum ownership certificates

Both Lean resource proof commands now require `SourceOwnership.Certificate` in addition to
primitive admission and source-completion bounds. This closes the case where primitive gates
on a shared borrowed qubit are disjoint but their enclosing call spans overlap. The source
certificate retains all bounded loop trips and checks nested calls in their own scopes, using
canonical call expansion for footprints. The `LifetimeInterleaving` suite tests this boundary
and derives concurrent lifetime and service admission from local gadget runs. The independent
VM already enforced this exclusion; its output is never a Lean premise.

`CallLifetimeContract` now accompanies every source-call service layout. It binds the local
canonical allocation ledger to the named qubit/runtime budget and returned_ancilla_qubits,
forbids releasing borrowed inputs, and requires leases to be ready at return. The CallStorage
suite covers explicit ancilla and magic-output transfers, nested transfers, foreign caller
frames, and borrowed-release/reallocation rejection. VM call reports include the actual number
of returned_ancilla_qubits. Full protocol composition and universal quantum correctness remain
separate obligations.

### Full-call private-memory admission

`CallMemory` reuses the canonical lifetime step for direct operations and replaces each immediate
child call by entry/return events. Demand is caller-visible live qubits plus private slots for
active child calls. Borrowed inputs stay caller-owned and are counted once. A child reserves its
private capacity for its entire span, even if it releases physical ancillas internally earlier.
Returned private outputs become caller-owned at return and remain charged until explicit release.
Positive-duration returns precede new entries at the same timestamp; zero-duration calls preserve
entry-before-return order.

`SourceServices.Layout` now includes a local memory certificate for every callee. The exported
private slot count is the recursively proved local reservation peak minus borrowed input count;
it may refine a loose authored qubit upper bound. The caller consumes this summary without using
internal idle gaps. Nested demand must fit the named parent budget, and root demand must fit both
machine and program budgets. This is a separate admission condition alongside canonical physical
lifetime and protocol checking; a complete refinement theorem between the two interpretations
remains to be proved.

The VM reports `peak_qubits` for physical allocation and `reserved_peak_qubits` for full-call
admission. Call reports include `private_reservation_qubits`. Rejections identify
`CALL_QUBIT_CAPACITY`, `PROGRAM_MEMORY_BUDGET`, or `GADGET_MEMORY_BUDGET`, with the event time,
required capacity, and limit. `python -m ftq_vm.audit --suite CallMemory --lean` checks nine
hand-calculated files and kernel-checked negative controls. The overlap case uses two physical
qubits but reserves four; a two-qubit machine must reject it. These tests are important because
the previous VM and Lean checker both accepted that incorrect policy.

`CallMemoryRefinement` now relates opaque private slots to canonical local allocation prefixes.
Strict source admission requires the physical local peak to fit the exported reservation peak;
the VM independently checks the same dominance condition. Its snapshot rule counts any finite
collection of active private allocations plus caller-owned inputs. Its two-call rule constructs
canonical executions for arbitrary chronological weaves of disjoint local prefixes, using the
existing lifetime interleaving theorem. Dynamic entry/return/protocol refinement remains open.
The paired `borrowed_private` and `borrowed_private_reverse` files demonstrate physical peaks
three and four under different same-time event orders, while both reserve four qubits.

The scheduler also distinguishes private identity footprint from private capacity. A call keeps
all its private names exclusive until return, but holds the recursively computed peak number of
slots. The recycling fixtures improve 4000 to 2000 ns and nested 8000 to 4000 ns on two-qubit
machines; a one-qubit fixture remains sequential. Returned outputs remain charged after return.
These new schedules have certified upper bounds; no new universal optimality claim is made.


### Returning a completed gadget

`CallMemoryReturn.ReadySnapshot` strengthens the physical key partition with actual leases and
conservative caller readiness. Its generic `leave` rule handles any position in a finite list
of active calls: an accepted abstract return transfers exactly the completed callee's outputs,
keeps the same physical ledger and all other local states, and cannot increase reserved demand.
It preserves the historical peak when the incoming state satisfies its peak invariant. Declared
outputs are physically available at return; abstract caller availability implies physical
availability under unique caller keys.

The rule requires a proved completed callee contract, including exact output leases. The
CallStorage factory control rejects return while workspace is still live. CallReturn tests both
return orders of overlapping calls, immediately permits caller use of the returned data, and
rejects use of the other call's data until its own return. Run
`python -m ftq_vm.audit --suite CallReturn --lean` for independent text execution plus fresh Lean
proofs. This closes the completed-return case, not the full dynamic entry/internal-step/nested
protocol simulation.


### Entry readiness and caller history

`LifetimeReadiness` proves a relation between canonical lifetime executions whose initial leases
have the same identities but different readiness histories before call entry. It preserves exact
peaks and normalized final states for operations starting no earlier than entry. The callee-facing
`CallEntryReadiness` module adds `CallLifetimeContract.Certificate.run_ready` and `ready_prefix`:
callee windows and budgets are proved once, while the caller supplies its actual owned ready
inputs, clock, and previous peak. Every actual prefix is constructed, rather than assumed to run.

The generic entry rule also preserves ReadySnapshot without changing physical leases or other
active local states. An admitted opaque entry implies physical readiness of its borrowed inputs.
The five CallReadiness files test zero/nonzero entry, different readiness histories, a larger
historical peak, and two active calls. An early-entry mutation is rejected independently by the
VM. The Lean control explicitly proves that equal normalized states are insufficient for an
instruction before entry. Full internal-step/nested/protocol refinement is still required.


### Exact private lease refinement

The ready-input rule now also supports permutation of the caller's local input list.
`LifetimeLeaseRefinement` transfers canonical execution and historical peaks under this relation.
Its private-step and run rules preserve exact private lease lists despite different borrowed
histories. `CallLeaseRefinement` uses those actual leases in the existing LocalSnapshot, keeping
its callee-local peak distinct from the global historical peak. It transports Finished and
constructs a bounded actual frame at every local prefix.

The six LeaseTransfer files cover reversed borrowed order, a nonempty private prefix, returned
ancillas and magic outputs, an earlier larger peak, and nested transfer. VM mutation tests require
wrong declared outputs, missing factory workspace release, and use before return to fail.
This extends the entry/return framework; it does not complete the global internal-step/nested
and protocol simulation. The VM remains independent and its output is not a proof premise.


### Active call separation and internal steps

The CallReadiness, CallReturn, and LeaseTransfer audits require canonical prefix-separation
proofs. CallReadiness also checks actual borrowed entry views and six internal physical steps of
two simultaneously active gadgets. The Lean internal-step rule reconstructs the callee partition
from exact borrowed readiness plus private ownership and preserves foreign leases. It does not
assume that a global physical step was accepted. The older examples supply concrete intermediate snapshots as independent controls. A new chain
constructs six successive snapshots from one initial snapshot with CallInternalSnapshot.update,
then applies both canonical returns. Generic assembly of a complete mixed nested trace, including
caller operations and entry/return coherence for arbitrary active frames, remains a proof task.

The independent test_call_readiness controls admit a flattened four-qubit, 1300 ns primitive
schedule while rejecting its overlapping shared-input gadget version. They also reject reuse of
a private ancilla identity that has been internally released but whose gadget has not returned.
This intentionally enforces the full gadget boundary rather than exploiting internal idle gaps.


The current audit also requires CallBorrowedLocks and CallInternalSnapshot: exact abstract
return-time locks, updates of actual borrowed readiness, preservation of every other call's view,
and the physical peak bound max(previous peak, current opaque demand). Source helper proofs obtain
allocation scope, no-borrowed-release, and windows from the existing callee certificate. The
independent VM additionally rejects caller use after a physical gate completes but before the
owning gadget returns.

The later [scalable interface checkpoint](../FormalRV/Examples/CallMemory/SCALABLE_INTERFACES.md)
supersedes the older open-composition notes above. It adds automatic actual-record interfaces and
an interval sweep for VM call ownership, checked against an independent all-pairs predicate.
Register declarations for ancillas and records bound SSA addresses; they do not preallocate all
those identities. `--max-ops` still bounds operation/operand expansion and persistent input-data
materialization. Run the reproducible large-file VM witness with:

```powershell
python -m ftq_vm.benchmark_opaque_calls --calls 100000 --directory compiler/_scratch/resource-review/scaling
```

Its JSON includes source/implementation hashes and measured wall time. A VM pass is independent
evidence; it is not a Lean resource certificate or a QEC quantum-correctness theorem.

The current text dialect rejects legacy `adaptive` flags with `LEGACY_ADAPTIVE`, matching the
Lean/compiler reader. Explicit record-dependent frames use
`c[0] -> pauli_frame_update X data[0]`. Retained block guards still produce `UNSUPPORTED_CONTROL`;
the VM does not silently flatten or choose a branch. The small
[record scheduling audit](../FormalRV/Examples/RecordScheduling/README.md) checks record-dependent
feedback on two machines, including the decoder and classical-bandwidth preconditions.

The separate [guarded instrument audit](../FormalRV/Examples/GuardedInstrument/README.md) tests
ideal quantum/control execution of nested guards, loops and gadget calls. The ordinary executor
keeps its `UNSUPPORTED_CONTROL` rule. `ftq_vm.guard_paths` provides separate bounded resource
admission, checking explicit selector services, completion dependencies and fixed call interfaces
on every potential path; the ideal quantum audit alone does not admit resource bounds.

The compiler now preserves empty symbolic record bands at base zero. Inclusive endpoints use
`[base+(1-count):base+count-1]` with natural subtraction, so an empty source band cannot become
the singleton `c[0:0]`. Ordinary operand parsing still rejects empty ranges. Guard predicates use
empty-band parity semantics in the ideal, dependency and path audits. The
[source-linked selector audit](../FormalRV/Examples/SelectorTransport/README.md) proves the
endpoint arithmetic in Lean and tests the actual compiler output against its QEC input.

## Static SSA audit for retained guards

Run `python -m ftq_vm.potential_ssa PATH.sysprog` to check all potential allocation/workspace and
record-write identities without enumerating guard assignments. The audit reuses the strict text
parser, checked arithmetic and lexical loop/call expansion. It visits every guard body, including
statically false ones, and never forgets retired names. Diagnostics identify both the repeated
identity and its original source line/call context. `--max-ops` bounds the inventory size.

This command reports `ssa_checked=true` and `resource_admitted=false` on success. It checks name
uniqueness only: missing decoder readiness, machine capacity or overlapping call ownership still
require resource admission. Use `python -m ftq_vm.guard_paths PATH.sysprog` for the separate,
bounded all-path resource audit of small retained-guard examples. In particular, a potential
history is not a schedule obtained by executing incompatible branch states together.

`FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog` exercises loops inside calls inside a
loop. The static audit checks 100,000 operations with 25,000 guard sites without exploring their
2^25000 choices. Lean's SystemPotentialSSA proves the source-execution coverage theorem, and
PotentialSSA.complete_ssa proves success and SSA for every natural loop count in this example.
The independent VM audit supplies no premise to those Lean proofs.

The nested example now also has explicit `qubits_min` and `runtime_min` clauses. Its
`NestedResources.lean` proof establishes a physical resource family for every loop count:
one qubit, a 4000*n ns concrete upper bound, and mandatory decoder/classical work floors.
At n=3, the authored runtime interval is 6000–12000 ns. This does not replace the independent
opaque call-interface and service checks in the VM.

`ftq_vm.guard_paths` admits a guarded lower claim only after checking schedule-independent
evidence for every dynamic syntactic path and every reached gadget call. It reports the minimum
of those per-path evidence bounds in `lower_bound_evidence`. These are operation-latency,
measure/decode dependency and service-work floors, never simulated finish times. Failure on
an empty/skipped path rejects the claim; exceeding the path limit returns an error, not a partial
certificate. Single-path execution retains its refusal to certify a guarded lower claim.
The all-path audit is deliberately bounded; the Lean loop proof uses quantified local contracts.

`NestedCalls.lean` now connects the actual nested guarded source to opaque contracts at both
call levels for every loop count. Exact reification identifies each exported batch with its
own child contracts; full call reservations and the existing physical/SSA proof are retained.
This is an explicit Lean composition proof, not automatic admission of arbitrary guarded sources.

The additional `GuardedInstrument/closed_private_calls.sysprog` is an unguarded release control
with a standard full Lean resource certificate and an independent VM audit. Four calls borrow
one data qubit and each prepare/release two ancillas. The machine uses 137 ns gates, 900 ns
preparation, and an ancilla capacity of 3 qubits/us. Expected physical and reserved peaks are
both 3, physical finish is 6554 ns, and the final call returns at 7217 ns. Its explicit 900 ns
lower claim comes from mandatory preparation latency. The private-block memory proof is
quantified separately, and its concrete action list/final ledger equal the source certificate.
`ftq_vm/ocaml/test/cases/closed_private_calls.cases` checks counts 0/1/4/31 and negative controls for bandwidth
volume, missing releases, release readiness, borrowed-port locks and whole-call overlap.

`GuardedInstrument/multiport_private_calls.sysprog` varies the borrowed pair and private request
size on each occurrence while retaining all four caller data qubits. With 211 ns gates,
1100 ns preparation, two gate slots and 3 qubits/us ancilla bandwidth, its n=4 witness peaks
at seven qubits, finishes physical work at 7328 ns and returns its last call at 8017 ns.
The full Lean source certificate proves the declared 1100 ns/four-qubit lower bounds and
8017 ns/seven-qubit upper bounds. Its generalized memory proof separately covers every n.
`ftq_vm/ocaml/test/cases/multiport_private_calls.cases` adds eighteen cases, including an untouched data port that
may execute during call slack only when a third whole-window gate-service slot is available.
