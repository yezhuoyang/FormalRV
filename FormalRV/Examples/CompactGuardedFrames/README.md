# Compact guarded gadgets with fresh frames

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The six SysProg files are outputs of `compiler/test/compact_frames.ml`. Each retains one
symbolic loop and two opaque calls per iteration. Changing the witness from zero to one billion
does not change the compiled body. Each file declares its complete machine, gadget reservation,
and symbolic program upper and lower bounds with explicit units.

`guardedCell(q, slot)` measures its borrowed data qubit for 300 ns, decodes the record for
700 ns, and transfers the selector for 500 ns. If selected, it allocates one ancilla, prepares
it for 1000 ns, applies H for 1000 ns, and releases it at 3500 ns. The caller reserves the
gadget's complete 3500 ns window and service profile even when that branch is skipped.

Each iteration calls the gadget on data qubits 0 and 1 with slots `2*i` and `2*i + 1`.
Ancilla and record declarations reserve `2*n` identities. Those identities remain unique after
release; they do not imply `2*n` simultaneously live physical qubits. The two data qubits remain
allocated, and released physical ancilla capacity is available to later iterations.

| File | Capacity changed from fast | Scheduled upper bound | Maximum live qubits for n > 0 |
| --- | --- | --- | --- |
| `fast.sysprog` | Gates 2, decoders 2, classical 8 bits/us, ancilla 2 qubits/us, qubits 4 | 3500*n ns | 4 |
| `gates_one.sysprog` | Gates 1 | 7000*n ns | 3 |
| `decoder_one.sysprog` | Decoders 1 | 7000*n ns | 3 |
| `classical_four.sysprog` | Classical 4 bits/us | 7000*n ns | 3 |
| `ancilla_one.sysprog` | Ancilla 1 qubit/us | 7000*n ns | 3 |
| `qubits_three.sysprog` | Physical qubits 3 | 7000*n ns | 3 |

One gadget reserves one gate slot, one decoder, 4 bits/us of classical bandwidth and
1 qubit/us of preparation bandwidth. Thus each reduced service capacity serializes the two
full call windows. Three physical qubits also permit only one private ancilla reservation at
a time. Routing and factories are unused by this fixture. For zero iterations, time is zero
and the initial two data qubits still exist.

The written lower bounds are 2 physical qubits and `700*n ns`. Every call decodes one record
before its guard. `LowerBounds.every_schedule` proves the stronger machine-parametric relation

```
2*n*decoder_latency_ns <= decoders*completion_time_ns
```

for every independently admitted reordering or retiming of any permitted source path. This
uses mandatory instruction work, not the time of the emitted schedule or the gadget's upper
reservation. Optional ancilla work cannot supply an all-path lower bound. On the one-decoder
machine this relation also implies `1400*n ns`; the authored `700*n ns` bound is conservative.

## Compiler and proof scope

The compiler now permits one compact loop with positive, uniform affine pitches for each
private namespace. Data addresses remain fixed. It checks every local identity lies inside
its iteration frame, every frame fits the symbolic program declaration, and all local writes
and allocations are unique. It also requires all private storage to be returned. Changing the
counter may not change operation counts, operand widths, timestamps, gadget spans, or declared
resource profiles. The source call arguments and guard predicates are restored exactly after
scheduling the representative iteration; the witness does not participate in this analysis.

Unsupported nonlinear addresses, changing resource demands, overlapping frames and incomplete
declarations retain the original schedule with an explicit reason. Nested changing frame
layouts still need their own extension; the existing nested data-only compact path remains.
The scheduler tries three priorities and does not prove global optimality.

`SourceSSA.lean` reads all six actual outputs. One local gadget history proof, followed by the
existing per-namespace frame composition theorem, proves historical ancilla and record SSA for
every natural `n`. `Specifications.path_ssa` covers every permitted guarded source path from
the actual call table. It does not enumerate the `4^n` branch assignments.

`SystemMandatoryWork` is a general source-control-flow lower-bound rule. It composes proved
local call floors through sequences and counted loops, preserves exact argument environments
and offsets, and assigns no mandatory work to an optional guard body. Its metric-image rule
links the source events to their actual reified operations. The example uses it to prove at
least `2*n` decoder operations, then invokes the canonical service work/capacity theorem.
`Specifications.written_lower` binds that theorem to each file's actual machine and lower
specification. Both written bounds are read for all `n`. The compositional work below now proves
canonical physical resource admission for all six machines and all `n`. The serial variants
also have joined immediate-call and guard admission. Recursive named-source receipts and the
fast parallel opaque-memory proof remain pending.

The resource VM validates all six listings for `n=0,1,2,3` with the scheduled upper bounds and
peaks of the table, and with zero time and two qubits for `n=0`. It charges every guard as
taken and does not check the written lower bounds. It refuses the mutations that reuse earlier
frame identities (`LOOP_PRIVATE_ALIAS`), remove the release (`GUARD_RETURNS_STORAGE`), and
reduce a service capacity of the fast machine (`CAPACITY_NOT_ADMITTED`). These, and the verdicts
of the resource VM in the sections below, are the cases of
`ftq_vm/ocaml/test/cases/compact_guarded_frames.cases`.

These fixtures test scheduling after QEC lowering. They do not establish universal executable
QEC-to-SysProg quantum correctness or the paper proofs.

<details>
<summary>Detailed proofs and recorded checks</summary>

## Compositional resource proofs

`CellResources.lean` proves the actual gadget's local physical, protocol and service contract
for arbitrary data identity, private slot, epoch and guard outcome. Its interface reserves the
borrowed data and one private ancilla slot for the whole 3500 ns window. The physical execution
returns no private qubits. The named qubit, time, service and return clauses are read from all
six files. Record framing retains earlier records and their actual readiness and decoding times.

`Services.lean` composes that saved profile across both calls and the entire loop. For every
source path and every `n`, all six service axes fit the actual machine fields, and completion
fits the written upper time. Parallel calls add their full profiles; serial calls reuse them
after return. This service theorem alone does not establish physical-memory or opaque ownership
admission.

`ClosedExecutionFamilies` extends the existing canonical entry rule to indexed families that
produce fresh records. Bodies and durations may vary. Each instance supplies its own saved
execution and return proof; the caller proves that new traffic is separate from its retained
history. `LaneState.lean` uses this rule for arbitrary loop counts and independently varying
guard choices. `FastState.lean` combines the two lane proofs with the existing chronological
merge and complete-footprint separation rules, without rerunning either lane interpreter.

`SourceChoices.lean` recovers a local choice per actual source occurrence by induction, and
also proves that these source languages have paths at every count. `FastResources.every_path`
then proves, for every `n` and every permitted path of `fast.sysprog`:

- A valid interleaving keeps exactly the emitted operation payloads, timestamps and multiplicities.
- Historical allocation/record SSA holds for that interleaving.
- Its canonical physical resource certificate satisfies 4 qubits and `3500*n ns` as upper bounds.
- Every independently admitted schedule of the same path payload uses at least 2 qubits and
  takes at least `700*n ns`. The admitted schedule constructed above makes this domain nonempty.

The merge may choose a different order between disjoint operations with equal timestamps.
This is not yet a full `VMResources.Certificate`: parallel opaque call-memory admission and
quantum equivalence of the reordering are separate obligations. Guard dependency plans now cover
all six machines. The five serial machine
variants now also have global physical composition with a proved three-qubit bound, as described
below. Continuous idle maintenance and universal executable compiler correctness are unfinished.

The resource VM also validates the six listings for `n=4`, with the same bounds. On each machine
it refuses four one-nanosecond timing mutations: a longer measurement for producer readiness
(`RECORD_NOT_READY`), a longer decoder latency for decoding (`RECORD_UNDECODED`), a shorter
preparation for ancilla bandwidth (`GADGET_PROFILE_NOT_ADMITTED`), and a longer gate, which
outlasts the release at the end of the call (`QUBIT_BUSY`). It validates the fifth, a selector
transfer of 501 ns that completes after the guarded body starts, and counts nothing for it in
`protocol_findings`: guard-read completion is a rule of the Python guard analysis
(`GUARD_NOT_READY`), one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

## Serial composition with a retained spectator

`LifetimeInputOrder` proves that private allocation and release preserve the caller's borrowed
key order. Its execution transport uses the existing canonical lease-permutation rules.
`SerialCell.lean` frames each saved gadget execution with the other live data qubit, so its
physical peak is at most three. The wrapper preserves readiness, historical peak and the
caller's exact input order; it does not rerun the local interpreter.

`SerialState.lean` composes those saved wrappers across arbitrarily many calls. Each call gets
its own record and ancilla identity, earlier records keep their actual readiness and decoding
timestamps, and both borrowed qubits survive. The proof reconstructs the emitted two-call loop
by exact list equality. Unlike the fast parallel proof, this step needs no instruction
permutation or alternative order for simultaneous operations.

`SerialResources.every_path` links that execution to every permitted path of each of the five
actual serial outputs. It proves historical SSA, canonical lifetime/protocol admission, all
six service-capacity checks, a physical peak at most three, and the written upper budget of
four qubits and `7000*n ns`. It also carries the existing universal same-path lower theorem of
two qubits and `700*n ns`. `six_machines` constructs an admitted physical schedule for every
count on each machine, including zero. The independent import specializes it to one billion
iterations on all six machines without expanding those iterations.

The resource VM validates the five serial listings for `n=0..5`. Its peak bound is three qubits
for positive counts and two for zero; its run-time bound is `7000*n ns`. On
`qubits_three.sysprog` it refuses three controls: reducing capacity to two qubits
(`CAPACITY_NOT_ADMITTED`), omitting the private release (`GUARD_RETURNS_STORAGE`), and reusing
a prior record identity (`LOOP_PRIVATE_ALIAS`). The following stage joins serial opaque-memory and
source-guard admission; continuous idle maintenance, universal compiler correctness and the
paper proofs remain open.

## Opaque boundaries and guard dependencies

`GuardedClosedCallBlocks` converts the existing closed-call assembler's evidence into the
canonical `GuardedBoundaryAssembly.Block` and `Admission`. The block keeps the exact callee
groups and opaque memory actions. Its services, windows and memory execution reuse the original
proofs. No callee or caller interpreter is rerun, and the conversion does not erase calls into
primitive actions. `CountedCallPaths` supplies exact source occurrence indexing for paired calls.

`SerialBoundaries.admission` applies that rule to every source path and every loop count of
the five serial machine variants. A call borrows its data qubit and reserves one private slot
through the complete 3500 ns window, even on a skipped guard path. The caller retains both data
qubits. Canonical memory admission proves a reserved peak at most three; all six service axes
fit the actual machine for every time.

`GuardPlans.local_plan` proves the actual gadget's selector dependency at every scope and
absolute offset: the transfer starts at 1000 ns, finishes at 1500 ns, and the whole guarded body
starts no earlier. `registered` binds that saved plan to the real gadget table, arity and argument
environment. `caller` composes it through the original symbolic loop for all six machines and
all counts, without enumerating branches or trips.

`SerialAdmission.every_path` joins the same source path's immediate-call admission, guard plan,
physical execution, SSA and written bounds. The maximum of physical peak and opaque reserved peak
is at most three. The written upper bound remains four qubits and `7000*n ns`; the universal
same-path lower bound remains two qubits and `700*n ns`. Both kinds of admission exist for every
count, including zero. The independent import checks a billion-iteration specialization of the
joined theorem on every serial machine. This is a theorem application, not a VM expansion.

This stage has four controls: opaque call windows overlapping by one nanosecond, overlapping
calls borrowing the same data qubit, a guarded body starting before its selector transfer
finishes, and a selector reading the wrong record. The resource VM refuses two of them. The
overlapping windows on the three-qubit machine reserve both private slots, four qubits against
three (`CAPACITY_NOT_ADMITTED`). The selector transfer that reads `c[slot + 1]` is refused
because that operand leaves the declared record register (`REGISTER_BOUNDS`). The resource VM
validates the other two and counts nothing for them in `protocol_findings`. The ownership
control separates the actual data measurements into `[0,300)` and `[500,800)` ns, while the
full call windows overlap; whole-call ownership is a rule of the Python VM (`CALL_OWNERSHIP`).
The body that starts at 1499 ns violates the guard fence of the Python guard analysis
(`GUARD_NOT_READY`), which also holds the selector-service rule (`GUARD_SELECTOR_SERVICE`).
These rules are listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

At this stage recursive `GuardedBoundaryHierarchy` named-source receipts were not yet
constructed. The following stage connects those receipts to the same resource certificate.

## Recursive named contracts and caller scopes

`NamedCell.certificate` reads each actual gadget definition and named resource clause. It
infers the borrowed data port and private ancilla identity from the complete potential
inventory, while the saved execution still follows the actual chosen guard path. Its
interface reserves two qubits and the six-axis service profile for the full 3500 ns window.
`GuardedClosedEnvironment` reuses that local execution under the caller's actual global
environment, preserving exact operations, memory, protocol state and returned leases.

`GuardedPrimitiveReceipt.receipt` derives an immediate primitive-child receipt from any
saved guarded implementation. Its canonical lifetime proof implies chronological order;
the exact physical ledger supplies call-memory admission, and the existing gadget service
proof supplies the primitive reservation check. No execution interpreter is rerun. A separate
source layout must establish that the immediate children really are primitives.

`NamedHierarchy` supplies that layout for this gadget's actual source, including both guard
outcomes, and retains the resulting parent receipt in every named call. `caller_scope` reuses
the exact same call entry for arbitrary lexical arguments with proved equal values and start
time. `NamedCaller.every_path` composes the emitted loop and both argument expressions for
every count, every guard path, and all six machine variants. It retains recursive source
evidence; it does not by itself assert that overlapping calls fit the machine.

`NamedSerialAdmission.every_path` joins this recursive evidence to the existing serial
guard, SSA, opaque-memory and physical resource proofs. `GuardedAdmissionReuse` requires
exact actions and reservation lists, preserving ownership, private qubits, every service
axis and complete call windows. The physical operation list is linked by exact source
reification. The joined theorem proves a maximum physical/reserved peak of three, the
written upper budget of four qubits and `7000*n ns`, and the written same-path universal
lower bounds of two qubits and `700*n ns`. Admitted schedules exist for every count,
including zero. The independent import specializes the recursive joined theorem to one
billion iterations without expanding a witness or enumerating guard choices.

The resource VM validates the six listings with the equivalent arithmetic call arguments
`guardedCell(0+0, i+i)` and `guardedCell(1, 1+i+i)`, with unchanged bounds. On
`qubits_three.sysprog` it refuses three invalid controls: a zero decoder budget in the
gadget clause (`GADGET_PROFILE_NOT_ADMITTED`), an unknown gadget name (`UNKNOWN_GADGET`),
and a reused record argument (`SSA_REALLOCATION`). It validates the fourth, the listing
without the `spec guardedCell` clause, by inferring that gadget's reservation, and counts
nothing for it in `protocol_findings`: a missing named contract is refused by the Python VM
(`MISSING_SPEC`), one of the rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

The next stage supplies parallel opaque-memory admission. Broader symbolic scheduling,
continuous idle maintenance, universal QEC compiler correctness, and paper proofs remain open.

## Parallel opaque frames and changing block families

`ClosedCallMemoryFamilies.certificate` generalizes closed-block repetition to indexed local
blocks with different identities, action-list lengths, private demands and durations. A block
may contain overlapping calls and primitive instructions. Each local certificate proves its
own closed return and deadline. The general theorem preserves the caller's actual readiness
and both historical peaks, supplies fresh canonical call IDs, and composes local sorted event
lists at monotone block boundaries. It reuses each saved receipt without running a caller
interpreter or expanding a loop witness.

`FastBoundaryMemory` checks the four opaque events for one pair of parallel calls: both enter,
then both return. Each borrows a different data qubit and reserves its own private slot for
3500 ns. The saved parametric proof handles fresh private identities `2*i` and `2*i+1`.
The general family rule then proves an opaque peak of at most four for every loop count.

`FastBoundaryAdmission` connects those exact actions to `NamedCaller.block`. The two complete
gadget profiles add within each row; the existing reservation-composition rule reuses that
combined profile between rows. All six service axes fit the actual fast machine. No unused
time or skipped private slot is reclaimed inside an opaque call.

`FastNamedAdmission.every_path` joins recursive named-source evidence, guard dependencies,
opaque admission, historical SSA and the existing physical schedule proof for every count
and every guard path. The physical schedule is an exact permutation of source occurrences,
retaining operands and timestamps. The theorem bounds both physical and reserved peak by
four and proves the written `3500*n ns` upper bound and same-path `700*n ns` lower bound.
Quantum commutation is a separate proof obligation; a resource permutation is not presented
as a quantum equivalence theorem. Together with `NamedSerialAdmission`, the joined resource
and boundary proofs now cover all six machine variants. An independent import specializes
the full parallel theorem to one billion iterations without expanding them.

The resource VM validates `fast.sysprog` for `n=0..5`, with a bound of four qubits and
`3500*n ns` for positive counts. The Python guard-path analysis (`ftq_vm/guard_paths.py`)
separates the guard choices: for a single row, the four choices produce physical peaks of two,
three, three and four qubits. With both guards skipped, physical work finishes at 1500 ns;
otherwise it finishes at 3500 ns. All four cases reserve four qubits until 3500 ns, which is
the resource VM's bound for that row. The resource VM refuses six controls: reducing qubits,
gates, decoders, classical bandwidth or ancilla bandwidth below the parallel demand
(`CAPACITY_NOT_ADMITTED`), and two simultaneous calls borrowing the same data qubit
(`QUBIT_BUSY`).

General quantum reordering, broader symbolic scheduling, continuous idle maintenance,
universal QEC compiler correctness and complete paper proofs remain open.

</details>

## Check this example

Run the resource VM's tests from the repository root; this example's cases are
[compact_guarded_frames.cases](../../../ftq_vm/ocaml/test/cases/compact_guarded_frames.cases):

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
