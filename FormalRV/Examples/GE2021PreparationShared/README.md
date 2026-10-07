# Reusing a proved distance-27 preparation

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

This component prepares an encoded $`Y_+`$ state with repeated extraction, then
shows how two callers can reuse its proof. It is a **GE2021 preparation control**,
not the full `cPrepMasked` gadget or RSA-2048 Shor workload.

The key design is to prove a helper once and compose its interface—borrowed ports,
private storage, returned records, service reservations, and completion—at each
call. The caller does not replay the helper's thousands of physical instructions.

## A small calculation at the real code size

One extraction borrows 729 code qubits. Although it uses 728 distinct private
ancilla identities, at most 629 are simultaneously live:

```math
Q_{\max}=729+629=1358.
```

It releases its private qubits and returns 728 pending syndrome records for the
caller to decode. A batch of three rounds produces 2184 bits; decoding them in
12,000 ns requires $`\lceil1000\cdot2184/12000\rceil=182`$ bits/us. Virtual address
counts, concurrent physical storage, and classical bandwidth are different costs.

## Current certificate boundary

[WholeCertificate](WholeCertificate.lean) packages the standalone preparation.
[CallerCertificate](CallerCertificate.lean) packages the complete two-call
`relocated.sysprog` control at its printed `n=17` witness, including both H gates
and explicit releases:

| Quantity | Proved lower bound | Admitted upper bound |
|---|---:|---:|
| Physical qubits | 729 | 1358 |
| Completion | 19,487,000 ns | 22,792,727 ns |
| Opaque reserved qubits | — | 1358 |

The second preparation reuses physical capacity after the first return/release,
so peak space does not double. Historical allocation identities remain distinct.

Lower bounds range over independently admitted reorderings and retimings of the
same instructions under the printed machine. Upper admission establishes every
modeled service capacity, physical/protocol execution, source reservations and
call returns. [The same root](CallerCertificate.lean) also checks historical
allocation/record uniqueness. These claims do not prove noisy preparation
fidelity, universal compiler correctness, or the whole paper.

## Recheck the evidence

From the repository root; these are substantial component builds and VM runs:

```powershell
python -X utf8 scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021PreparationShared/execution_proofs.json --inputs-json FormalRV/Examples/GE2021PreparationShared/source_inputs.json --jobs 2
python -X utf8 FormalRV/Examples/GE2021PreparationShared/execution_audit.py
```

[EXECUTION_AUDIT.json](EXECUTION_AUDIT.json) is saved evidence, not a fresh verdict
after edits. The audit rebinds source bytes, checks proof prerequisites and runs
the full two-call VM control. Integration with paper-scale arithmetic, factories,
and the complete workload remains in the [GE2021 audit](../../Audit/GidneyEkera2021/README.md).

<details>
<summary>Earlier component derivations and checkpoint history</summary>

The following notes preserve detailed proof development and hand calculations.
Their dated test counts, timings, file sizes, and open-work statements describe
those checkpoints; the current scope is the certificate summary above.

This is the distance-27 encoded Y+ preparation fragment, not the full `cPrepMasked`
gadget or Shor algorithm. `input.qec` is byte-identical to the existing
`GE2021Preparation/input.qec`; the fixed machine is byte-identical to
`Audit/SystemPaperInputs/components/GE2021Surface27/input.machine`.

The production compiler now recognizes that `prepare |Y+>` needs extraction even
when there is no explicit `extract` in the source. It emits the common extraction
implementation once per register kind. Mixed call loops keep their boundaries;
the list scheduler must obtain a region summary before optimizing across them.
The extraction implementation itself still uses its optimized local schedule.

The new file contains one extraction call site under two retained loops: nine
decoder batches, each containing three rounds. The independent VM executes 27
calls and 166,868 physical instructions. It reports **1,358 peak physical and
reserved qubits**, and **11,396,320 ns** physical and reserved completion. The
file is 917,721 bytes, compared with the former 9,053,596-byte flat reference.
The old flat schedule was faster (9,813,580 ns) and used more peak qubits (1,457).
This checkpoint makes no optimal-scheduling claim.

Every gadget has a human-readable `resource_interface` in `input.sysprog` and its
input `input.sysspec`. One extraction borrows 729 qubits exclusively, uses 728
fresh virtual ancilla identities with 629 simultaneous private physical slots,
releases all private qubits, writes 728 pending syndrome records, and establishes
its own routes. Its caller must decode the records. All six service reservations
are explicit, separate from the physical private-space reservation. The two
ancilla bands of `surfaceRoundLogicalAncilla` must be disjoint at every call.

The input program spec declares 729/1,457 qubit and 9,568,125/11,500,000 ns
lower/upper bounds. The lower time comes from compulsory routing work, not from
the chosen schedule's reservation. The 729-qubit lower bound comes from the
collective return requiring all prepared-block qubits to be simultaneously live.
The VM independently checks these claims; its result is not a Lean premise.

The lower time is a property of the program, not of one compiler's encoder: the
source says only `prepare |Y+>`. 27 extraction rounds route `52 * 2 + 676 * 4`
check sites each. Every block qubit lies in a stabilizer of weight at least 2, so
any encoder applies a routed two-qubit gate to each of the 729 qubits: at least 729
routed sites. Each site reserves 1,500 ns on the 12 qubits/us routing bandwidth:
`(27 * 2808 + 729) * 1500 / 12 = 9568125` ns. Until 2026-10-01 the claim counted
R2's encoder (2 sites for each of 1,066 two-qubit gates: 9,743,500 ns). The staged
`.qec -> .sysprog` compiler's certified encoder routes fan-out corridors and needs
only 9,611,750 ns, so R2's number was not a program bound. For this listing,
`WholeLowerBounds` still proves the stronger 9,743,500 ns, and
`WholeCertificate.written_holds` derives the written claim from it. The listing
was regenerated with the compiler of 2026-10-01, which also normalises three
arithmetic expressions (for example `8*rv_prepare_batch`).

`audit.py` recompiles byte for byte, checks all public interfaces, reuses the
independent forward stabilizer encoder audit, checks eight small machine/code
variants and failure controls, and independently imports the saved Lean roots
with current text binding. Only a fresh `AUDIT.json` with `status: PASS` certifies
that this entire audit finished.

The small complete surface-code control is in `../SharedPreparation/Surface.lean`.
The new general `PublicRoutingFromProtocol` rule proves local routing from an
existing protocol derivation without replaying instructions. Its application to
the actual 6,084-instruction distance-27 data extraction leaf is
`../GE2021Round/LeafPublicRouting.lean`.

The preparation helper now reuses the saved data-register leaf through
`ResourceTransport`: `AncillaLeaf.lean` transports the lifetime, protocol and all
six service proofs. `AncillaBoundary.lean` binds the resulting ownership summary
to the actual named `resource_interface`. `AncillaProtocol.lean` proves the exact
pending-record postcondition and lifts it to arbitrary caller history and incoming
routes. It also proves that the public entry condition is inhabited.

`AncillaMachine.lean` admits the actual helper on the printed machine, proves its
1,358-qubit / 353,800-ns upper witness, and proves **351,000 ns** as a lower bound
for every machine-admitted reordering and retiming of its complete instruction
multiset. That class is inhabited by the saved schedule. `CompactServiceWork`
reuses the saved upper-admission service claims to calculate mandatory work:
4,212,000 (qubits/us)·ns of routing service divided by 12 qubits/us gives this
time floor under the model's rounded per-request bandwidth reservations. This
service area is distinct from the raw count of routed qubits. The quantum ownership and
pending-record obligations remain independently checked.

The original seed certificates instantiate `dbase = 0`, `abase = 729`,
`cbase = 0`, at entry time zero. The placement family described below now extends
this boundary to every disjoint borrowed/private placement, record base, caller
scope, and entry time. Its public quantities are:

| Boundary quantity | Proved value |
| --- | --- |
| Borrowed qubits, retained on return | 729 |
| Fresh private identities | 728 |
| Maximum simultaneous private qubits | 629 |
| Maximum total physical qubits | 1,358 |
| All instructions finish by | 353,800 ns |
| Private qubits retained on return | 0 |
| Fresh pending syndrome records | 728 |
| Decoder jobs in this helper | 0; the caller must decode its outputs |

The saved internal service envelope is 12 gates, 0 factories, 0 decoders,
12 bits/us classical traffic, 12 qubits/us routing, and 18 qubits/us preparation.
The public envelope is the more conservative 96, 0, 12, 192, 12, 20 printed in
`input.sysspec`. Both ownership and service reservations are required; a numeric
qubit peak alone cannot authorize overlapping borrowed and private ranges.

`SourcePlacement.lean` separately proves that the two helper bodies are identical
as symbolic source trees after the quantum-register substitution. The equation
commutes with instantiation for **every** parameter binding and entry time.
This source equation does not by itself admit arbitrary resource placements.

`PublicProtocolFromExecution` derives public traffic coverage from a saved
canonical execution and its final record contract. `AncillaProtocol` therefore
does not rescan the 6,084 instructions for coverage. Record uniqueness uses the
general range/SSA rules, avoiding quadratic pairwise checks. The one-time
instruction-image comparison uses bounded kernel-checked pieces; the caller
reuses its theorem rather than repeating the comparison.

Run `relocation_audit.py` after building `relocation_proofs.json`. A fresh
`RELOCATION_AUDIT.json` records the independent import and live source binding,
the full preparation VM result, eight small machine/code controls, and refusal
of overlapping workspace, hidden pending syndrome outputs, and a 628-qubit
private reservation. It explicitly records that the full paper is not proved.

`PlacementBoundary.certificate` now bundles the **canonical public gadget
contract** for arbitrary addresses and entry times. It binds the same actual
helper source to its authored interface, physical lifetime proof, service
envelope, local routing proof, and exact pending-record effect. The sole address
premise is `dbase + 729 ≤ abase`. The record precondition is inhabited, and the
canonical history rule preserves unrelated caller records and routes.

`PlacementMemory` proves that the caller's compact ownership action equals the
implementation's inferred summary. `PreparationLoop` applies it to the actual
parsed nested call site for arbitrary caller globals and iteration indices.
Fresh private identities, fresh syndrome ranges, register bounds, and temporal
separation are arithmetic proofs. The clipped source loop count is proved to
equal three for every legal batch; no enumeration of the nine batches is used.
Each decoder reads **2,184 bits** in **12,000 ns**, requiring **182 bits/us**.

`PreparationLoopMemory` reuses `CallMemoryClosedFamily` to prove the exact
**1,358-qubit call-frame peak for any positive number of calls**. Both 27 and
100,000 calls specialize that theorem without evaluating their bodies or
unrolling their loops. `actual_action` connects these frames to the actual
source call's assembled action. This component assumes the 729 resident
ancillas have already been allocated; it does not replace the allocation-prefix
or decoder-execution proof.

`PlacementResources` transports compulsory work on all six service axes, proves
the concrete `epoch + 353800 ns` upper window, and proves the schedule-independent
routing inequality `4212000 ≤ routing_bandwidth * completion_ns` for every
machine-admitted reordering/retiming. Its service-capacity theorem quantifies
over the supplied machine, retaining a premise for every axis. At 12 qubits/us,
the routing inequality gives 351,000 ns. This is a lower bound; no optimality
claim is made for the upper schedule.

The reusable `QuantumRegisterImages`, `BorrowedAncillaOperations`, and
`QuantumRegisterSource` rules bind full counted allocations/releases and
workspace operands to the saved source template. `PublicProtocolCoordinates`
transports complete public record postconditions and derives chronology from
canonical execution. `CallProofOperations` transports a local proof through an
operation-list equality without reducing the body. On the observed local build,
this reduced the public boundary module from 105.2 seconds to 31.1 seconds.
These are observed module times, not a guarantee for other machines or cold builds.

Build `placement_proofs.json`, then run `placement_audit.py`. A fresh
`PLACEMENT_AUDIT.json` checks the exact live SysProg, independently imports the
proofs, runs the full preparation VM, tests three shifted-address controls with
one/three/seven calls, repeats eight machine/code controls, and rejects three
invalid public boundaries. It records compiler reproduction as earlier evidence
for the unchanged source bytes, not as a new compiler build.

The maintenance loop now has a source-linked compositional proof.
`PreparationProtocol` uses each extraction's public record contract to prove the
three-round batch and its exact decoder. `PreparationProtocolSource` composes
the nine batches and proves that all **19,656 syndrome records** have unique
writes and completed decoding. `PublicRecordIterations` supplies the reusable
loop rules: callers check fresh record ranges and boundary times, while the
canonical protocol interpreter retains the actual historical records and routes.
Neither loop nor any extraction circuit is evaluated by these composition proofs.

`PreparationMemory` builds the canonical source layout and registry for the
same mixed call/decoder loop. Its caller rule accepts any order of the **729
resident ancilla leases**, preserves readiness and historical peaks, releases
every extraction workspace, and returns those same 729 qubits. The reserved
memory peak is at most **1,358 qubits**. The decoder remains an explicit passive
memory step with a checked clock; it is not deleted from the memory plan.

`PreparationServices` proves all six service axes and completion by
**11,396,320 ns**, using the printed extraction reservations and each decoder's
one slot and **182 bits/us** demand. `PreparationAdmission.maintenance` joins
the source layout, memory certificate, actual opaque service reservations, and
completed protocol execution. This is a maintenance-region conclusion with
an explicitly owned input block, not a complete-program certificate.

`PreparationBounds` composes compulsory work on all six service axes and proves
its lower-bound inequality for every machine-admitted reordering and retiming.
The maintenance loop's routing work is **113,724,000 rate-nanoseconds**,
giving a **9,477,000 ns** lower bound at 12 qubits/us. It does not include
the encoder prefix's additional routing work. The concrete maintenance starts
at 1,735,720 ns; the upper completion above includes that entry epoch.
Capacity changes reuse the universal service/work theorems. Changing a primitive
latency changes the schedule and remains an additional revalidation obligation.

Build `composition_proofs.json`, then run `placement_audit.py --composition`.
`COMPOSITION_AUDIT.json` records an independent kernel import, live input binding,
the full preparation VM run and the earlier placement/machine controls. Additional
decoder controls accept exactly 182 bits/us, reject 181 bits/us, reject zero
decoder slots, and reject omitted decoding. Increasing decoder latency from
12,000 to 12,001 ns while keeping the schedule fixed is also rejected: the next
opaque call overlaps the decoder and reserves 13 decoder slots against 12.
These altered-machine controls are
independent VM evidence; they do not claim new complete Lean program certificates.

The allocation, encoder, maintenance, and final release now compose over the
**entire parsed preparation fragment**. `WholeAdmission.services` is the canonical
`SourceServices.Certificate`, and `WholeAdmission.admitted` binds its machine,
source expansion, six service axes, empty initial/final allocation, protocol,
record SSA, and source call-return deadlines. It proves at most **1,358 reserved
qubits** and completion by **11,396,320 ns**, within the authored 1,457-qubit /
11,500,000-ns upper specification. `WholeLowerBounds.both` proves at least
**729 physical qubits** and **9,743,500 ns** for every independently admitted
reordering or retiming of the same instructions. The lower time includes
116,922,000 rate-nanoseconds of compulsory routing work. It is independent of
the chosen upper schedule.

`WholeWitness` explicitly transports these proofs into the actual `witness n=17`.
Although this fragment never uses `n`, an empty environment is not definitionally
the file's environment. The transport preserves the exact operations, ownership
actions, service reservations, protocol result, and source completion. The generic
`SourceServiceCompletion` rule derives the existing completion checker from saved
service contracts, including named call spans; `ClosedSourceRegistry` reconstructs
its closed proof registry from the same source layout. `ClosedProgramEnvironment`
keeps this transport abstract instead of simplifying a concrete long interpreter run.

The encoder is checked once: 2,498 instructions in 79 lifetime proof blocks, with
at most 22 local leases inspected per block. Subsequent composition reuses that
saved proof. The allocation loop and both maintenance loops are proved by their
indexed rules, without unrolling. Observed builds of the complete witness-bound
composition and certificate modules took 29 and 23 seconds respectively; these
are incremental timings, excluding the one-time encoder checks and independent
audit, not promises for a cold build or changed instruction latencies.

Build `closure_proofs.json`, then run `placement_audit.py --closure`. Only a fresh
`CLOSURE_AUDIT.json` with `status: PASS` establishes that all its checks finished.
It includes a fresh independent kernel import and the actual 166,868-instruction
VM run. In addition to the earlier controls, 1,358 machine qubits passes and
1,357 fails, ancilla bandwidth 19 qubits/us fails against demand 20, and omitting
the final release fails with `ANCILLA_LEAK`. Machine/source files stay unchanged;
failure controls run on temporary copies.

`WholeCertificate.certificate` now assembles the complete canonical
`VMResources.Certificate` for this standalone fragment. It includes opcode and
factory admission, declared register bounds, physical execution, protocol,
whole-call ownership, all six service axes, the printed machine, and the authored
upper budget. `ssa` covers allocation and record identities; `written_lower` and
`every_schedule` bind the authored lower bounds to every independently admitted
permutation/retiming of the same instructions. `realized_lower` supplies the
actual admitted schedule as a member of that class, so the lower theorem is not
vacuous. The stronger proved upper bounds are **1,358 qubits / 11,396,320 ns**;
the universal lower bounds are **729 qubits / 9,743,500 ns**. See the fresh
`CLOSURE_AUDIT.json` for independent validation of the exact inputs.

**Still open:** the full `cPrepMasked` and GE2021 Shor resource theorems.
This standalone fragment releases its prepared block at the end; using it as a
state-producing gadget also needs the actual consumer's returned-ownership
contract. Arithmetic/factory contracts and whole-Shor composition remain
necessary. The audit's legacy `large_preparation_resource_theorem: false` does
not negate the standalone certificate; no full enclosing preparation or paper
theorem is claimed.
The old flat artifact and its proofs remain reference evidence; the current
compiler intentionally requires extraction contracts and produces this new
hierarchical output instead of reproducing the old flat listing.

`SavedStorageRule` converts a saved primitive gadget lifetime contract into the
existing ready-port composition rule. `PreparationPhysical` applies it to the
nested extraction/decoder loop, and `WholePhysical` composes allocation,
encoding, maintenance, and release. Its primitive converse establishes the
actual `Lifetimes.run`, a **1,358-qubit bound for every prefix**, and an empty
final allocation. It does not erase opaque reservations: the separate source
service certificate still enforces those reservations.

`ResourceAllocationHistory` transports allocation histories and joins indexed
fresh bands symbolically. `WholeAllocations` proves that the entire source uses
exactly **20,385 distinct historical allocation identities**, including retired
workspace, and discharges canonical allocation and record SSA. Historical names
are not simultaneous physical capacity. The independent VM rejects reuse of
the first round's retired workspace in the next batch with `SSA_REALLOCATION`.

`PrimitiveOwnershipPrefix` joins a saved structured continuation to its literal
primitive prefix without comparing every pair of primitive footprints.
`PreparationOwnership` and `WholeOwnership` establish the canonical whole-call
exclusion certificate for the actual witness. Calls reserve their full spans;
internal idle gaps cannot license overlapping access to their borrowed qubits.
`WholeSourceCertificate.obligations` bundles ownership, services, and completion
in the existing `VMResources.SourceObligations` type. The VM control that shortens
the round interval by one nanosecond fails with `CALL_OWNERSHIP`.

`RegisterBoundsTransport.resourceImage` generalizes the existing address-bound
rule to physical renamings across register namespaces. The older API delegates
to this same rule. `BorrowedAncillaAdmission` separately preserves the syntactic
opcode restrictions: an injective identity mapping alone is insufficient to
justify a supported instruction. `StaticSeed` checks the extraction once;
`PlacementAdmission` transports it for arbitrary caller bindings, bases and
entry times; `WholeStatic` quantifies over both nested loops. `CallerStatic`
caches the literal encoder prefix separately. Reducing either declared ancilla
or syndrome width by one makes the VM reject the last maintenance call with
`REGISTER_BOUNDS`, testing coverage beyond the first loop iteration.

The final assembly uses the existing `ExecutionComposition.verified` rule;
it does not simplify the entire interpreter to re-establish a saved execution.
Its observed incremental build took **52.6 seconds**, excluding dependency
rebuilds and the independent audit. The source loops and gadget boundaries remain
intact. This is not a cold-build or future machine-retuning performance guarantee.
The 2026-09-18 closure audit passed for **84 modules / 470 declarations**, with
**942 clean-check invocations** including fresh text bindings. Its independent
Lean import took 298.9 seconds; the complete audit, including the VM and all
failure controls, took 576.5 seconds.

For incremental validation, the builder and audit accept `--reuse-audit PATH`
pointing to an immutable copy of a previous successful audit. Reuse requires
identical hashes for the complete transitive Lean source/artifact closure,
external source inputs, and toolchain. Timestamp-only changes do not invalidate
identical proofs. Missing or changed dependencies still force rebuilding; a lost
root log requires a fresh Lean import of its checked declarations. The final
audit always independently imports and checks all reported declarations.
Eight cache controls cover timestamp changes, changed transitive inputs, missing
artifacts, new or omitted source inputs, failed logs, and invalid/replaced
snapshots. This does not eliminate the one-time cost of rebuilding a leaf whose
dependencies actually changed.

The returning preparation boundary is now available in `retained.sysprog` and
`RetainedBoundary.lean`. This is an explicitly labelled source-refactoring
control of the compiler output, not a newly compiled complete paper. Lean checks
that its body is exactly the prefix before final release and that the two child
gadget definitions are unchanged. The caller receives **729 ready ancilla qubits**
and is responsible for releasing them. The visible specification declares the
20,385 historical private names, a **1,358-qubit simultaneous reservation**, the
returned band, syndrome record effects, all six service axes, and both bounds:
**9,743,500–11,396,320 ns** and **729–1,358 qubits**. The lower theorem ranges over
independently admitted permutations/retimings with the same returned-port
postcondition. `realized_lower` supplies an admitted implementation, so the
schedule class is nonempty.

`RetainedStorage.publicStorage` is the canonical public storage certificate;
`RetainedServices.admitted` proves the complete service envelope, including zero
factory reservations. `RetainedBoundary.machine_admission` reuses these proofs
for any machine capacity vector large enough for that envelope. Instruction
latencies remain fixed; changing them requires a newly checked schedule.
`ReadyPortStorage` packages ready outputs without recomputing their execution,
and `CallReservationFloor` proves a composite reservation peak from one child
interface. `GadgetTableExtension` transports source proofs when old lookups keep
their exact definitions. None of these rules unrolls loops or inspects a saved
callee at a caller.

The combined boundary module compiled in **58.0 seconds**, excluding dependency
builds and its independent audit. Two expensive checks were eliminated by
packaging input reindexing in a general constructor and removing a zero-work
release through the append theorem. This avoids reducing the 166,867-operation
preparation when changing only its proof interface. Identity deduplication also
uses the proved SSA history instead of evaluating a quadratic scan.

The independent VM executes the returning gadget followed by a caller gate and
release: **166,869 operations**, **1,358 qubits**, **11,396,360 ns**. Its lower-bound
auditor now includes the actual returned allocation as a mandatory boundary
footprint; it does not trust the declared return count or the observed peak.
Small tests reject inflated lower claims, incorrect returns, and use of an
incidental intermediate peak as a universal lower bound. The focused audit is:

```sh
python FormalRV/Examples/GE2021PreparationShared/retained_audit.py --reuse-audit <saved-PASS-audit.json>
```

`RETAINED_AUDIT.json` records fresh Lean imports, exact source hashes and VM
failure controls. The 2026-09-18 returning-boundary audit passed for **67 checked
declarations / 136 clean checks** in **189.1 seconds**, including the positive VM
run and rejection of early caller use, an omitted release, an incorrect return
count, and insufficient ancilla bandwidth. The focused Python suite passed
**41 tests**. This storage/service checkpoint predates the complete public
contract described below. It is not the full `cPrepMasked` or GE2021 Shor theorem.

`RetainedPublic.certificate` now seals the returning preparation in the canonical
**`PublicGadgetContract.Certificate`**. The parsed wrapper's source, named budgets,
private and returned identities, local routing, exact record effects and all six
service reservations are linked to the same saved implementation. All 19,656
syndrome outputs are decoded by return. `RetainedPublic.call` closes through the
canonical assembler and exposes exactly **one ownership action and one service
reservation**. Its final incremental combined assembly took **49.6 seconds** before
the independent dependency refresh and audit.

The reusable `PublicDecodedFromExecution.close` derives decoding provenance and
ready decoded timestamps from an existing closed execution and time bound. It
requires a well-formed, nonempty, no-input syndrome-producing gadget whose
declared outputs are all decoded. The generic routing rules compose saved direct
phases with opaque calls and passive instructions; no child routing capability
is exported. `SourceFieldExtension` and `SourceStackExtension` reuse an existing
layout when adding a wrapper with unchanged child declarations. They preserve
group/action data and reuse the proved ledger instead of recomputing it.

Run the complete public-boundary audit with:

```text
python FormalRV/Examples/GE2021PreparationShared/retained_audit.py --public --reuse-audit <saved-PASS-audit.json>
```

Only `PUBLIC_AUDIT.json` with `status: PASS` records a completed fresh import and
VM audit of this stronger boundary. In addition to the returning-boundary tests,
it rejects a removed local route and an under-declared record footprint. The
wrapper is still a checked refactoring of the preparation fragment, at its fixed
entry and identities. Integration/relocation inside `cPrepMasked`, arithmetic and
factory contracts, and the complete GE2021 Shor resource theorem remain open.

The 2026-09-18 public-boundary audit **passed** for **104 declarations / 210 clean
checks** in **246.5 seconds**. Its positive VM run retained the expected 166,869
operations, 1,358-qubit peak and 11,396,360-ns caller completion. All six failure
controls rejected with their expected errors. The focused VM/cache suite passed
42 tests and the audit-gate suite passed 14 tests. After validation, the build
planner reported no stale modules in under one second.

Build planning now requests an audited-closure exemption only for stale artifacts.
Fresh modules still receive their normal dependency checks and the final audit's
independent import. This avoids repeatedly traversing overlapping dependency
closures. A regression test asserts that a fully fresh build plan performs no
unnecessary cache-closure checks; the existing invalidation tests still apply.

`RetainedClock.certificate` now transports that complete public contract to **every
natural-number entry time**. `RetainedClock.call` still exposes one ownership action
and one service reservation. The saved source layout, nested private reservations,
ready output leases, routing invalidation and record effects move together. Neither
the encoder nor the extraction implementation is checked again at the call site.
This module compiled in **49.0 seconds**, including its clean-declaration checks.

For entry `a`, `RetainedClock.realized_bounds` supplies an actual admitted
preparation with physical peak between 729 and 1,358 qubits and completion between
`a + 9,743,500 ns` and `a + 11,396,320 ns`. Its stronger `every_schedule` theorem
quantifies over instruction-preserving retimings/reorderings that start at or after
`a`, obey the fixed machine and return the declared ports. The lower bound counts
only elapsed time after entry. `ServiceWorkInterval.every_schedule` proves this
rule generically for each of the six machine service axes; time before entry
cannot pay for the gadget's work. Capacity changes reuse `machine_admission` when
the public envelope fits; instruction latency changes require a new schedule.

`PublicGadgetClock.certificate` is the reusable transport rule. Its record rule
currently requires **no record inputs**, which preparation satisfies; it does not
claim transport for arbitrary record-consuming gadgets. Borrowed qubit ports,
returned ancillas and pending/decoded outputs remain covered. Moving qubit and
record addresses is separate work and is not implied by clock transport.

The reservation clock equalities now live in `ReservationAdmissionClock`.
`SourceServicesClock` imports this small resource module, while the existing
guarded-path API delegates to it. This removed an unrelated semantic dependency
chain: the observed new build plan dropped from 393 stale modules to three.
The legacy guarded module's complete build still requires the separately missing
`FormalRV.QParamSpecPPM.Semantics.CleanLowering` artifact; it is outside this audit's imports.

Run the new source-bound Lean and independent VM audit with:

```text
python FormalRV/Examples/GE2021PreparationShared/clock_audit.py --reuse-audit <saved-PASS-audit.json>
```

`CLOCK_AUDIT.json` must report `PASS`. It checks delayed VM entries including one
beyond 2^32 ns, and rejects early use/release, insufficient physical qubits,
insufficient preparation/routing/classical bandwidth, and insufficient declared
gate/decoder reservations. The gadget definitions and their elapsed specifications
remain unchanged; only caller timestamps and the program's concrete deadline move.
The entire GE2021 theorem remains open: address relocation, actual `cPrepMasked`
integration, its surgery steps, arithmetic/factory contracts and whole-Shor
composition have not been established by this preparation milestone.

The 2026-09-18 clock audit **passed**: **37 checked declarations / 76 clean
checks**, two delayed VM schedules, and all eight failure controls, in **258.9
seconds**. It freezes 896 source/artifact inputs and checks the two live SysProg
text bindings. A separate caller specialization at a large epoch and admission
on a 1,358-qubit machine passed clean checks in **44.1 seconds**, reusing the
universal preparation proof. Both preserved guarded-path compatibility aliases
were also checked from their exact source declarations using the small import.
The final build plan reported no stale modules.

## Register relocation and repeated returning calls

`RetainedRelocation` transports the saved preparation implementation contract for
**every ancilla base, syndrome base and entry epoch**. It reuses the physical and
opaque memory proofs, returned readiness, public records, local routing, all six
service axes and historical SSA. No operation interpreter or global sort is run
again to prove a new address instance. The final module build, including its
17 clean declaration checks, took 59.4 seconds during this development run.

The same proved implementation has physical peak between **729 and 1,358 qubits**,
reserves **1,358 qubits**, returns **729 ready qubits**, and completes between
`entry + 9,743,500 ns` and `entry + 11,396,320 ns`. The lower theorem quantifies over
all independently admitted instruction-preserving retimings/reorderings starting
after entry and returning the specified ports. It is inhabited by the admitted
implementation proved in `realized_bounds`.

The public interface in `relocated.sysprog` is explicit:

| Clause | Value for one call |
| --- | --- |
| Borrowed inputs | None |
| Private ancilla identities | `prep_abase` through `prep_abase + 20384` |
| Simultaneous private reservation | 1,358 physical qubits |
| Returned ownership | `prep_abase` through `prep_abase + 728`, ready at return |
| Record inputs / controls | None |
| Written and decoded outputs | `prep_sbase` through `prep_sbase + 19655` |
| Pending records | None |
| Routing | Local; child routes cannot authorize caller gates |
| Services | 96 gates; 0 factories; 12 decoders; 192 bits/us classical; 12 qubits/us routing; 20 qubits/us preparation |

Historical identity ranges are not simultaneous physical storage. Releasing
qubits permits physical reuse but does not permit reusing their virtual SSA names.
`RelocationInput.exact_body` checks the exact parsed source transformation, and
`public_interface` identifies its human-readable interface with the transported
contract for arbitrary bases. Helper definitions and loop syntax remain intact.

The VM control calls preparation at `(abase, sbase) = (17, 13)` and `(30000, 40000)`.
Each call is followed by one 40-ns H gate and explicit release of all returned
qubits. Manual composition gives `7 + 2 * (11,396,320 + 40) = 22,792,727 ns` and
1,358 simultaneous qubits. Its routing work gives a 19,487,000-ns program floor.
The independent VM agrees: 333,738 physical instructions, with both preparation
calls and their nested extraction calls checked against explicit interfaces.

`routing_capacity_floor` exposes the inequality
`116,922,000 <= routing_capacity * (completion - entry)` for **any** supplied
machine and independently admitted schedule. Changing capacity reuses this proof;
changing instruction latencies changes the implementation/schedule obligations.
The arbitrary-supply upper-admission theorem also checks every service axis.

**Scope of the relocation audit:** this first gate proved relocated implementation
contracts and the syntactic transformation. The source-linked audit below now also
proves the parametric wrapper's expansion and physical resource bounds. Its complete
opaque source-call assembly remains open. The two-call text currently has VM evidence,
not a complete composed Lean program certificate. This control is an explicit source
refactoring, not new production QEC compiler output. `cPrepMasked` surgery,
arithmetic/factory contracts and the entire GE2021 Shor resource theorem remain open.

Reproducible checks:

```text
python scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021PreparationShared/relocation_proofs.json --inputs-json FormalRV/Examples/GE2021PreparationShared/relocation_inputs.json --reuse-audit <saved-PASS-audit.json> --jobs 2
python FormalRV/Examples/GE2021PreparationShared/relocation_audit.py --vm-only
python FormalRV/Examples/GE2021PreparationShared/relocation_proof_audit.py --reuse-audit <saved-PASS-audit.json>
```

The last gate independently imports all new Lean roots and checks all three live
SysProg text bindings. It reuses the completed VM audit only when every frozen VM
input is unchanged, including the audit driver. This avoids rerunning all negative
simulations after a proof-only edit. `RELOCATION_AUDIT.json` is the combined result;
it deliberately keeps the full-paper and parametric-wrapper-expansion flags false.

The 2026-09-18 relocation audit **passed**: **40 declarations / 83 clean
checks**, three live SysProg text bindings, the two-call VM execution, and all
**11 negative controls**. The VM audit took **378.7 seconds**; the independent
proof/import-and-hash gate took **65.3 seconds**, without replaying those VM
simulations. Reused qubit names, reused syndrome names, early use/release,
insufficient preparation/routing/classical bandwidth, gate/decoder reservations,
physical capacity, and one missing returned-qubit release were all rejected.
The final scoped build plan reported no stale modules. The scope limitations
above remain: this is not the full GE2021 theorem or a complete Lean certificate
for the parameterized two-call source program.

### Source-linked parameterized preparation

`RelocatedResources.source_resource_contract` now connects the **actual parsed
`prepareYReturn(prep_abase, prep_sbase)` body** to its declared machine and resource
budget, for every ancilla base, syndrome base and entry time. Its admitted concrete
schedule returns 729 ready qubits, uses at most 1,358 physical qubits, and completes
within 11,396,320 ns of entry. `every_schedule` proves the 729-qubit and 9,743,500-ns
lower bounds for every independently admitted retiming/reordering with the same
instructions and promised returned ports. `authored_lower` checks the lower bounds
written in the file. `authored_protocol` proves the written decoded-record interface;
`ssa` proves fresh allocation and record identities.

The source proof preserves the 92-request allocation loop and the nested 9-by-3
maintenance loops. It applies the saved extraction source theorem and instruction
equations to arbitrary indices; it does not execute or unroll the loops. The encoder
uses the already saved primitive prefix. The new shared rules `OperandSuffix`,
`RegisterOffsetEquations`, `MaterializedClock` and `PublicProtocolNormalization`
connect closed source expressions to saved proofs. Bases are added **outside**
complete operand expressions, preserving natural subtraction, ranges, workspace,
consumed qubits, classical registers and scalar scopes.

`RelocatedReuse` applies these proofs to both printed call sites and to addresses
up to 10^15 and an entry epoch of 10^18 ns. It also reuses machine admission with
1,358 available qubits and zero factories, and with routing capacity raised from
12 to 24 qubits/us. The latter halves the necessary routing-work floor to
4,871,750 ns per preparation. The concrete schedule is retained; no optimality
claim or new schedule is inferred. These are separate sensitivity controls; the
paper input machine remains unchanged.

Reproduce the source-linked gate:

```text
python scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021PreparationShared/source_proofs.json --inputs-json FormalRV/Examples/GE2021PreparationShared/source_inputs.json --reuse-audit <saved-PASS-audit.json> --jobs 2
python FormalRV/Examples/GE2021PreparationShared/source_audit.py --reuse-audit <saved-PASS-audit.json>
```

`SOURCE_AUDIT.json` records independent kernel checks and live source-text bindings.
It checks every input hash before reusing the baseline VM's two-call run and 11
negative controls. It additionally executes a complete two-call VM control under
the compact, faster-routing machine. Its complete changed machine and adjusted
lower specs are saved in
`compiler/_scratch/resource-review/relocated-capacity-control.sysprog` for review.

The 2026-09-18 source audit **passed: 63 declarations / 129 clean checks** in
140.3 seconds, including the fresh capacity-control VM run. The baseline VM and
all 11 negative controls were freshly rerun separately in 408.3 seconds. The
capacity control retained 333,738 instructions, 1,358 physical/reserved qubits and
22,792,727 ns completion; its whole-control routing-work floor changed from
19,487,000 to 9,743,500 ns. The scoped incremental build plan was empty after the
audit, and the new proof modules contain no unfinished or native proof escapes.

The source-only audit above predates the public-boundary gate below; its false
opaque-call flag describes that earlier checkpoint.

### Parametric preparation call boundary

The boundary gate assembles `RelocatedCall.certificate` from the existing physical
proof and the actual parsed source. Its parameters are the qubit base, syndrome
base and entry epoch. `RelocatedBlock` retains the allocation loop, saved encoder
prefix and nested 9-by-3 extraction calls. `RelocatedActions` transports their
opaque ownership, returned ports, local routing and decoded-record effects.
`RelocatedServices` proves equality of the complete reservation lists on every
service axis, including classical, routing and ancilla bandwidth.

`RelocatedPublic` attaches these facts to the readable `spec prepareYReturn` in
`relocated.sysprog`. `RelocatedCall` then reuses the certificate at arbitrary
entry times. A caller receives one ownership action and one service reservation.
The implementation still has 27 opaque extraction occurrences internally; their
private reservations are not replaced by a flattened primitive execution.

The shared `LocalProofNormalization` rules preserve a saved call contract under
operand normalization and source-list equalities. Its summary equations keep
large implementation indices abstract during elaboration. `LocalProofInterval`
connects proved-equal time expressions without reducing the saved implementation.
The source's parsed span and reservation-list equations are supplied explicitly;
this avoids the kernel recursion failure caused by implicit conversion at the
public boundary. The large-coordinate
control applies the same public theorem at qubit base 10^12, syndrome base 10^15
and entry time 10^18 ns, with a bounded elaboration budget.

```text
python scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021PreparationShared/boundary_proofs.json --inputs-json FormalRV/Examples/GE2021PreparationShared/source_inputs.json --reuse-audit <saved-PASS-audit.json> --jobs 2
python FormalRV/Examples/GE2021PreparationShared/boundary_audit.py --reuse-audit <saved-PASS-audit.json>
```

`BOUNDARY_AUDIT.json` is the result of this gate. It requires independent Lean
imports and live source bindings, then freshly executes the two-call VM control.
It reuses the 11 failure controls only after checking every recorded input hash.
The report separately records the parametric call certificate, enclosing program
composition and whole-paper theorem; passing one does not assert the others.

The 2026-09-18 boundary audit **passed: 128 declarations / 259 clean checks**,
with three live source-text bindings, in 238.0 seconds including the fresh VM
comparison. The VM again executed 333,738 instructions at 1,358 physical/reserved
qubits and 22,792,727 ns. All 11 negative controls were freshly rerun and passed
in the accompanying `RELOCATION_VM_AUDIT.json` (437.0 seconds). They reject reused
qubit/record identities, early access/release, insufficient bandwidth, insufficient
decoder/gate reservations, insufficient qubits and an unreleased returned ancilla.

The incremental build plan is empty. Its cache now propagates the timestamp of
an unchanged audited import rather than newer timestamps elsewhere in that
import's unchanged dependency closure. This prevents needless rebuilds of new
callers after a byte-identical dependency rebuild; changed bytes still invalidate
reuse. The cache and audit regression suites passed all 26 tests.

**Still required:** compose the enclosing two-call program in Lean, integrate
preparation into `cPrepMasked`, complete the arithmetic/factory contracts and full
workload inputs, and compose the whole Shor resource theorem. The small readout's
canonical full-file VM certificate is already proved; its public-interface
attachment and extension to the full workload remain separate obligations.

### Exact two-call ownership, services and completion

The next checkpoint, `CALLER_AUDIT.json`, **passed on 2026-09-18**. It covers the
six actual statements at the end of `relocated.sysprog`, including its declared
`witness n=17`. `CallerAdmission.certificate` is a canonical
`SourceServices.Certificate`; `CallerWitness.completed` is the canonical source
completion certificate. These close the ownership, service and completion parts
of the enclosing caller obligation described above.

`CallerOwnership` composes two applications of `CallerMemory.prepare`, two H
instructions and two explicit releases. Each preparation returns 729 ready
ancillas. The first release occurs before the second call enters, at the same
timestamp. The generic composition rule proves the canonical event order. Both
returned sets are released, the final live set and call stack are empty, and
the historical opaque peak remains at most 1,358 qubits.

The caller checks the public reservation profiles below. The counts are whole-call
reservations, so they can exceed the simultaneous primitive service usage.

| Action | Gates (total) | Factories (total) | Decoders (total) | Classical (bits/us) | Routing (qubits/us) | Ancilla preparation (qubits/us) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `prepareYReturn` | 96 | 0 | 12 | 192 | 12 | 20 |
| H | 1 | 0 | 0 | 0 | 0 | 0 |
| Explicit release | 0 | 0 | 0 | 0 | 0 | 0 |

All six service axes are bounded at every time. A Lean negative control rejects
these reservations if the decoder capacity is reduced from 12 to 11. The source
deadline is 22,792,727 ns, including call returns and internal events. Completion
is derived from the saved source layout and reservation endpoints. The original
machine, gadget specifications and instruction schedule are unchanged.

`ReturningCallBoundary` supplies a reusable Hoare rule for returned private
qubits, preserving caller ports and historical peaks. `OwnedUseRule` handles
ordinary use of ready ports. Public port permutations and endpoint equalities
are transported while the summary is still abstract. This avoids the earlier
kernel memory failure caused by specializing and simplifying a large concrete
summary; the memory limit was not increased. The caller does not unroll either
preparation's loops or replay its physical implementation.

The audit independently checked **114 declarations / 231 clean checks**, bound
three live SysProg texts, and freshly executed all **333,738 physical instructions**
in the two-call VM control. The VM reported **1,358 physical/reserved qubits** and
**22,792,727 ns**. Its routing-work lower-bound evidence remained **19,487,000 ns**.
The eleven existing negative controls were reused only after every recorded input
hash matched. A final incremental build check found no stale modules.

This run took **330.3 seconds** on the shared host: **262.2 seconds** for the
independent Lean import/check and **48.0 seconds** for the fresh VM execution.
The audit freezes 979 source, artifact and evidence inputs. These timings exclude
the initial compilation of new proof modules.

```text
python scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021PreparationShared/caller_proofs.json --inputs-json FormalRV/Examples/GE2021PreparationShared/source_inputs.json --reuse-audit <saved-PASS-audit.json> --jobs 2
python FormalRV/Examples/GE2021PreparationShared/caller_audit.py --reuse-audit <saved-PASS-audit.json>
```

**Scope remains explicit:** the two-call physical execution/protocol composition
and full-file `VMResources.Certificate` are still required. The program's printed
lower bounds currently have VM evidence; this checkpoint does not prove them for
the entire caller. The previously proved per-preparation lower bounds remain
available for composition. Next steps are to compose those saved physical and
public protocol rules, then reuse the complete boundary in `cPrepMasked` and the
arithmetic/factory families. The whole GE2021 resource theorem remains unproved;
the overall completion estimate remains approximately **56% (45–65% uncertainty)**.

### Complete two-call VM certificate

`CallerCertificate.certificate` is the canonical `VMResources.Certificate` for
the exact `relocated.sysprog`, with its actual `witness n=17`, machine, register
declarations and written program budget. It composes the two returning
preparation calls, their H instructions and both explicit 729-qubit releases.
This completes the two-call obligation left open at the previous checkpoint.
It remains a preparation control, not the entire GE2021 Shor program.

| Resource | Written, proved lower bound | Admitted upper bound |
| --- | ---: | ---: |
| Physical qubits | 729 | 1,358 |
| Completion time | 19,487,000 ns | 22,792,727 ns |
| Opaque reserved qubits | — | 1,358 |

The upper certificate binds a concrete execution to the actual source. The
lower theorem covers every independently admitted instruction-preserving
reordering/retiming, under the printed machine. Its routing-work inequality is
`233,844,000 <= routing_capacity * completion_ns`; capacity changes reuse this
inequality. The admitted upper schedule inhabits the lower-bound class, so the
lower result does not depend on an empty set of feasible schedules. The bounds
do not claim an optimal schedule or an exact minimum physical qubit count.

The certificate includes all three canonical source obligations: whole-call
quantum exclusion, opaque memory/service admission, and completion of source
events and returns. All six service axes are bounded at every time. Physical
execution separately checks the instruction durations, routing, readiness,
decoding and closed final allocation state. All returned qubits are released.
The virtual widths (50,385 ancilla identities and 59,656 syndrome addresses) are
checked separately from simultaneous physical storage. `CallerCertificate.ssa`
proves historical allocation and record uniqueness for the same source trace;
release never licenses reuse of an old SSA identity.

The caller uses saved physical and public protocol proofs for preparation. The
shared `PublicClosedProtocol.call` rule preserves prior record history while
appending the declared decoded outputs; it requires empty record inputs and no
pending outputs, as this preparation promises. `BoundedOwnershipCall.close`
wraps a proved nested source body into one interval, and `shift` changes its
epoch. `RelocatedExclusion` proves the preparation's interval structure for
arbitrary address bases and global bindings, using quantified loop rules.
The caller never executes a callee interpreter or enumerates its loop trips.

`OwnershipSourceInputs` caches two small operations and source-field equations.
Each is checked against the parsed source in Lean. Its local recursion allowance
is confined to those source projections; the caller and composition modules use
the normal limit. Explicit syntax equations and saved interval equalities avoid
reducing the large parsed body during caller type checking. SSA composition uses
range arithmetic, not enumeration or sorting of the historical identities.

Reproduce the new checkpoint:

```text
python scripts/system_resource_build.py --roots-json FormalRV/Examples/GE2021PreparationShared/execution_proofs.json --inputs-json FormalRV/Examples/GE2021PreparationShared/source_inputs.json --reuse-audit FormalRV/Examples/GE2021PreparationShared/CALLER_AUDIT.json --jobs 2
python FormalRV/Examples/GE2021PreparationShared/execution_audit.py
```

`EXECUTION_AUDIT.json` must report `PASS`. The gate independently imports the new
proofs, binds three live SysProg texts, verifies every frozen prerequisite hash,
and executes the complete two-call program afresh in `ftq_vm`. The eleven earlier
rejection controls are reused only when all their recorded inputs still match.
The gate keeps `full_GE2021_resource_theorem` false explicitly.

The 2026-09-18 execution audit **passed: 104 declarations / 211 clean checks**,
with three live source bindings and 1,031 frozen inputs. The fresh VM executed
333,738 instructions and reproduced 1,358 physical/reserved qubits and
22,792,727 ns completion. Its routing-work floor was 19,487,000 ns. All eleven
negative-control input sets matched their saved evidence. The gate took **271.9
seconds** on the shared host: **192.8 seconds** for independent Lean checking and
**63.7 seconds** for the fresh VM. Initial proof development/build time is separate.

The full GE2021 completion estimate is now approximately **58% (45–65% uncertainty)**.
This is a planning estimate, not a measured percentage of a completed paper proof.

Remaining paper work is integration with the actual `cPrepMasked` surgery,
arithmetic and factory contracts, full-workload inputs and whole-Shor composition.
The two-call text is an explicit source refactoring; this checkpoint does not
claim a new complete production compilation or universal QEC compiler correctness.

</details>
