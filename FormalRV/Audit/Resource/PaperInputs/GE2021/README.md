# GE2021 paper compilation target

**2026-10-01 regeneration (one address zone + record-parity unlookup, formalrv-a8):**
`program.qec` and [GE2021.qec](../../../GidneyEkera2021/GE2021.qec) are the distance-27
lowering of the switched `GE2021.qppm` by `compiler/_build_a4/default/bin/prepare_qec.exe`
(the verified pass chain with formalrv-a4's record-parity arm in `Lower_alloc`, 2026-10-01): 45
gadgets, 1,042,200 bytes, sha256 `b83d02a3…`, no comments, deterministic, parsed back by
`test/qec_canonical_text --paper`. The Lean pass-chain validator has no record-parity rule yet
(open, formalrv-a4). `compiler/_build` (rebuilt 18:40, commit `2c30de34`) reproduces it
byte-identically. The 2026-09-28 note below describes the previous file.

**2026-09-28 regeneration:** `program.qec` is now the distance-27 lowering of the current
[GE2021.qppm](../../../GidneyEkera2021/GE2021.qppm) (Gidney's RSA-2048 parameter point:
straddling and partial exponent windows, one inverse-QFT read per exponent bit; and Ekerå's A.2
offset reduction, formalrv-25's switch applied 11:58), made by
`compiler/_build/default/bin/prepare_qec.exe <qppm> --code surface --distance 27` (binary built
2026-09-28 12:40): 45 gadgets, 32 parameters, 4 product templates, 4232 lines, 1,047,187 bytes,
sha256 `dd0aeb35…`, no comments; the canonical reader (`test/qec_canonical_text --paper`) parses
it back. A byte-identical copy is kept next to its sources as
[GE2021.qec](../../../GidneyEkera2021/GE2021.qec) for review.
`check_paper_generation.py` reports `ge2021_qec_check: PASS` (stored equals fresh). The
paragraphs below describe the earlier 33-gadget file (snapshot, sha256 `77e7ecf8…`, kept in
`compiler/_scratch/ge2021-paperpoint-20260927/qec/`); the example audits under
`FormalRV/Examples/GE2021*` and `RoutingLadder` pinned that file and must be rerun against this
one. This is a compilation input, not a resource theorem.

**2026-09-24 focused execution check:** the complete historical SysProg now has
a concrete independent VM rejection: its minimum authored layout needs
**39,626,982 initial data qubits**, exceeding the fixed 20,000,000-qubit machine.
Five selected-paper-point constraints also disagree with the authored entry
contract. See [ExecutionReadiness](ExecutionReadiness/README.md). This diagnoses
the current implementation; it does not validate a full execution or refute the
paper. Missing lookup values alone are no longer the principal blocker.

**Reproduction check during the 2026-09-19 reorganization:** the stored
`program.qec` differs from fresh OCaml lowering of the current QPPM snapshot.
The first difference is in `cPrepMasked` at line 740, including its data extent
and renamed parameter. The QPPM snapshot itself also differs from the current
OCaml `.prog` emitter. Earlier results below refer to their recorded snapshots;
they do not establish reproduction by the current compiler. See the
[generation report](../../Reports/GENERATION_STATUS.json).

**Resource-only update (2026-09-19):** the independent OCaml VM now checks the
RSA-2048-width, distance-27 readout through allocation/service summaries in
seconds; see [ResourceScale](ResourceScale/README.md). A separate source-linked
check of the **full regenerated program** finds a necessary resident-data demand
of **25,967,709 qubits**, exceeding the fixed 20,000,000-qubit machine before
ancillas or factories; see [FullDataCapacity](FullDataCapacity/README.md).
This identifies a concrete implementation/layout failure. It is not a positive
full-program resource certificate or a paper runtime comparison. The historical
Lean milestones below remain component results.

The stored `program.qec` was lowered from the earlier
`../../../GidneyEkera2021/GE2021.qppm` at **Surface [[729,1,27]]**. It retains all
33 gadgets, the program body, 134 scalar parameters and four canonical product
templates. The original paper snapshots are unchanged. This is a compilation
input, not a source-correctness certificate or a complete paper resource theorem.
The current `.prog` now produces 35 gadgets. The necessary-data audit in
`FullDataCapacity` regenerates that complete program through a temporary fresh
QPPM candidate and still rejects its dense layout at 25,967,709 data qubits.

**Latest preparation milestone (2026-09-18):** the shared distance-27 preparation
fragment has a complete public returning-call certificate at **every ancilla base,
syndrome base and entry epoch** in
[`RelocatedCall.lean`](../../../../Examples/GE2021PreparationShared/RelocatedCall.lean).
It is bound to the human-readable `spec prepareYReturn` in
[`relocated.sysprog`](../../../../Examples/GE2021PreparationShared/relocated.sysprog).
The contract returns 729 ready ancillas, reserves at most 1,358 physical qubits,
and has elapsed lower/upper bounds of 9,743,500–11,396,320 ns. All 19,656 syndrome
records are decoded by return; routing is established locally. All six service
reservations remain explicit. The caller receives one ownership action and one
service reservation, reusing the saved implementation proof.

[`BOUNDARY_AUDIT.json`](../../../../Examples/GE2021PreparationShared/BOUNDARY_AUDIT.json)
**passed 128 declarations / 259 clean checks**, three live source bindings and a
fresh two-call VM comparison: 333,738 instructions, 1,358 peak qubits, 22,792,727 ns.
All 11 VM rejection controls were also freshly rerun and passed. The lower theorem
quantifies over independently admitted retimings/reorderings; an actual admitted
schedule witnesses feasibility. This closes the parametric gadget boundary.
The enclosing two-call program is now proved by
[`CallerCertificate.lean`](../../../../Examples/GE2021PreparationShared/CallerCertificate.lean).
Its canonical full VM certificate includes source exclusion, memory/services,
completion, physical/protocol execution, register bounds and historical SSA.
The written lower/upper bounds are 729–1,358 qubits and
19,487,000–22,792,727 ns. The lower theorem quantifies over independently admitted
retimings/reorderings and is inhabited by the proved upper schedule.
[`EXECUTION_AUDIT.json`](../../../../Examples/GE2021PreparationShared/EXECUTION_AUDIT.json)
passed 104 declarations / 211 clean checks, three live source bindings and a fresh
333,738-instruction VM run. Integration into `cPrepMasked`, its remaining surgery,
arithmetic/factory contracts and the full-paper resource theorem remain open.

**Latest full-gadget audit (2026-09-18):** the entire unchanged `cPrepMasked` body
now compiles at distance 27 and passes the independent VM for one active bit.
[`GE2021Masked/COMPILATION_AUDIT.json`](../../../../Examples/GE2021Masked/COMPILATION_AUDIT.json)
records 4,452,382 instructions, 730 dynamic calls, 4,604 peak qubits,
268,467,960 ns primitive completion and a 268,775,085 ns call horizon. The VM's
routing-work lower-bound evidence is 257,434,500 ns; this whole-gadget lower
theorem has not yet been proved in Lean. Source loops remain intact.

This audit exposed and fixed two compiler bugs: rejection of equal relocated
syndrome-band counts, and a declared call span that omitted a delayed release.
Six general arithmetic declarations passed 12 independent Lean clean checks.
The public interfaces and complete Lean resource contract for `cPrepMasked`,
recursive release-horizon reconciliation, arithmetic/factory families and full
Shor composition remain open. Current planning estimate: **59% (45–65% uncertainty)**.

The distance is applied before QEC resource layout is generated. Replacing the
distance-3 header of the old QEC file would leave its round counts, syndrome bands
and ancilla bands wrong. This regenerated input explicitly records 94 layout
obligations, including conservative pitches. Those obligations and symbolic
`commuting=required` annotations still require proofs.

The selected paper point uses distance-27 computation and distance-15 first-level
factories. `scripts/vm_audits/paper_factory_reference.py` evaluates the original Library
estimator and obtains 28 independent CCZ factories, a 13-by-7 logical-patch factory
footprint, 142,688 physical qubits per footprint and a nominal 135,000 ns period.
These are numerical source derivations. An admitted timed factory implementation,
including its physical services and retry assumptions, is still required.

## Text compilation and independent checks

The direct `qec_sys` reader now supports this entire generated QEC file. It
reconstructs each active canonical merge's parent identities, check/workspace
bands, extraction and matching split. It preserves explicit logical-ancilla
preparation, magic-state species, signed rotation fields, loops and record guards.
Target index parsing supports generated names, remainders, array reads and bounded
table maxima. It uses the existing natural index AST and expression parser.

The reader rejects unknown templates, changed canonical product semantics, wrong
factor counts, wrong split operands and unclosed merges. A merge spanning a
loop/guard/call boundary is explicitly unsupported; the paper input does not need
that form. Legacy implicit resource requests and implicit seam selectors remain
unsupported. Restored depth metadata is not reused for an additional R1 relocation:
the emitted addresses have already been relocated and go directly to R2.

Run from the repository root:

```text
python scripts/vm_audits/audit_ge2021_qec_input.py
```

The audit regenerates the full distance-27 QEC into a temporary directory and
compares its bytes. It tests 1,000 index-expression round trips and canonical
surgery with surface, Steane and five-qubit codes at two decoder latencies. Each
of the six cases is also compiled through the production `qec_sys` CLI with explicit
machine and gadget/program contracts, byte-compared with the in-memory compiler,
and executed by the independent `ftq_vm`.

| Code | Decoder latency | Final time | Maximum physical qubits |
|---|---:|---:|---:|
| Surface d=3 | 700 ns | 260,050 ns | 35 |
| Surface d=3 | 1,900 ns | 262,450 ns | 35 |
| Steane | 700 ns | 205,150 ns | 29 |
| Steane | 1,900 ns | 207,550 ns | 29 |
| Five-qubit | 700 ns | 146,050 ns | 23 |
| Five-qubit | 1,900 ns | 148,450 ns | 23 |

These are regression circuits for the restored text path, not paper workloads.
Their declared lower and upper bounds are checked by the VM; no new Lean resource
certificate is claimed here. The two decoding jobs account for the exact 2,400 ns
change in each pair. Six independent negative controls tighten qubits, gate slots,
decoder slots or one of the three bandwidths; all must fail admission. Four failure
controls check that compiler errors preserve an existing output file.

`QEC_INPUT_AUDIT.json` records the results and input/compiler/VM hashes. Older
scalability proofs and component certificates remain separate evidence.

## Concrete full-paper blockers

The explicit engineering machine currently available is
`../components/GE2021Surface27/input.machine`. Its 20-million-qubit and 28-factory
capacities follow the selected paper profile; its primitive latencies and service
capacities are test assumptions. They do not establish the paper's reference QEC
period, and no primitive `cycle_ns` or `factory_tiles` parameter is introduced.

The first encoded preparation in the actual paper gadget `cPrepMasked` requests
one 729-qubit block. The former single-request lowering needed
`ceil(729 * 1000 / 400) = 1823 qubits/us`, exceeding the authored `20 qubits/us`.
R2 now splits physical allocation into fixed-duration batches: eight qubits per
400 ns request, 92 requests, and full block readiness at 36,800 ns. The release
pass retains every batch until the block's final use and returns the whole block.
No latency or bandwidth assumption was increased.

The actual local compiler output in
[`AncillaPreparation`](../../../../Examples/AncillaPreparation/README.md) is admitted
by the VM and Lean, with 729 peak qubits, a 36,450 ns authored lower bound and a
36,800 ns concrete upper bound. Three other bandwidth settings and changing-width
loops test the same rule. This closes the physical allocation bandwidth blocker;
it does not prove the complete encoded-state preparation, paper gadget or factory.

The subsequent [encoded-Y preparation fragment](../../../../Examples/GE2021Preparation/README.md)
now compiles through the production QEC reader to 166,868 instructions and passes the independent
VM: 1,457 peak qubits and 9,813,580 ns on that identical machine. Its program contract states a
9,743,500 ns routing-work lower bound. An independent forward stabilizer audit checks the
actual encoder projection against all 728 checks and logical Y. The large Lean resource
certificate remains open. The current SysProg milestone concerns resource admission and bounds;
quantum-state semantics and physical fault-tolerance guarantees are separate obligations.
Lean now proves the exact expansion of all 166,868 preparation instructions and their count,
alongside the machine binding and program budget. The local source checks are exported separately;
the final link uses whole-file equality to avoid expensive source-tree conversion. Separate
kernel proofs now establish exact work on all six service axes, the 9,813,580 ns completion,
and lower bounds of 729 qubits and 9,743,500 ns for every independently admitted retiming.
`LowerBounds.every_machine_schedule` retains each service capacity explicitly. The canonical
completion is only 70,080 ns above the routing-work floor. `SchedulingGap` proves a factor of
at most 1.0072 relative to every admitted schedule of this same workload. A feasible upper-bound
certificate is still needed before claiming an approximation guarantee for the emitted schedule.
The canonical Lean lifetime and routing/decoding interpreters also accept the trace, but that
runtime check does not yet supply a kernel admission certificate. All six shared-service proofs
and the complete trace's support, factory-contract, register-bound and header checks now pass
the independent audit: 78 declarations, 156 clean-check invocations. The gate is
`audit_resource_proofs.py --services --local-admission`. Historical SSA, the memory/protocol
certificates and the large admitted upper-bound witness still need completion.
The small budget regression and two bandwidth-boundary text programs have complete Lean
resource certificates. Their upper/lower bounds agree with the independent VM; doubling the
boundary example's ancilla bandwidth halves its work floor.
The standalone preparation currently returns its whole block to the pool. Reusing it inside
`cPrepMasked` also needs a resource interface that leaves the prepared block live for its caller.

The real [distance-27 extraction component](../../../../Examples/GE2021Round/README.md) now has
a complete exported and independently imported Lean certificate: 1,358 peak qubits and
365,800 ns for one extraction plus its decoder, with a 729-qubit/351,000-ns lower bound
over all admitted retimings of the same instructions. Its proof checks all six service
axes, memory release, protocol completion, source ownership, SSA, and machine/program
bindings. The compiler's schedule is proved within 5% of every admitted retiming in that
class. The saved local execution can also repeat for arbitrary round counts while retaining
all pending syndrome records. `RepetitionResource.certified` now admits the complete
physical repeated family plus its sized decoder, including all six services and memory
release. Its 27-round instance has a 1,358-qubit/9,666,975-ns upper bound and a
729-qubit/9,477,000-ns lower bound. These formulas are written parametrically in
`repetition.sysprog`. Its exact parametric caller expansion, opaque whole-call ownership,
and global SSA are now proved. `RepetitionParsedResources.source_and_bounds` connects the
actual source arithmetic and parameter environment to both bounds.
`RepetitionCertificate.certificate` now packages register-width, source-completion and opaque
caller service/memory obligations into the complete canonical VM wrapper for every positive
round count. Its caller composes saved gadget contracts and the sized decoder, retaining
the exact 1,358-qubit reservation peak and returning only the 729 original data qubits.
The full readout passes the independent VM at its small
default witness, and Lean binds its source to this exact extraction implementation.

The readout's complete source assembly now uses its actual root arguments and all outer
iterations (`GE2021Readout.ReadoutAssembly.root_source`). At its three-encoded-qubit test
witness, Lean proves a routing floor of 85,293,000 ns, emitted physical completion by
107,127,345 ns, and containment in the printed 116,787,945-ns call reservation. The VM
observes 1,481,505 instructions and 2,871 peak qubits. The source and maintenance timing
rules quantify over caller bindings and reuse saved component proofs. Whole-readout
execution transport, ownership/SSA and final memory admission are still required; these timing
theorems are not a complete upper resource certificate or an RSA-2048 result. The focused
evidence is in `Examples/GE2021Readout/READOUT_ASSEMBLY_AUDIT.json`.

`GE2021Readout.ReadoutServices.root` additionally proves the full readout's service profile
at its actual caller frames: 12 gates, zero factories, one decoder, 192 bits/us classical,
12 qubits/us routing and 20 qubits/us ancilla preparation. All six service axes and positive
primitive durations are checked, reusing local phase contracts without expanding extraction
loops. The entire 116,787,945-ns call interval is reserved. Original, tight and wider capacity
instances reuse the same theorem. Doubling routing capacity halves this routing-work floor
to 42,646,500 ns, while retaining the existing concrete schedule. The memory peak remains
an explicit separate obligation; this service theorem is not a full readout or paper resource
certificate. `READOUT_SERVICES_AUDIT.json` records its independent VM and proof checks.
Including surgery gives the exact full-readout routing work 1,026,432,000 and strengthens
the floor to 85,536,000 ns (42,768,000 ns with routing capacity 24). The independent VM reports
the same routing floor. `ReadoutRoutingWork.every_schedule` proves the necessary inequality
for any admitted retiming/reordering on any supplied machine. `READOUT_WORK_AUDIT.json`
records the fresh combined proof import and the VM comparison; full memory/protocol/SSA
and the complete paper theorem remain open.

The actual preparation/surgery/active-extraction prefix now also has an execution contract
at arbitrary caller addresses and times (`GE2021Readout.CallerPrefixExecution.enter`). It
preserves earlier records exactly and returns its 55 live surgery ancillas explicitly.
`CallerPrefixInstances.from_caller` applies that contract at all three actual root positions,
retaining all 2,187 data qubits within a 2,871-qubit bound. Its entry state is the caller's
actual ready ledger and history; only port separation and fresh record intervals are required.
This closes prefix transport, not the remaining maintenance/finalization transport or the
outer-loop memory/protocol composition. The generic `ReadyCallTransport` rule is shared
infrastructure for subsequent arithmetic and factory calls.

The extraction component's two contracts do not cover the 33 arithmetic gadgets.
`qec_sys` now lists all missing source-gadget contracts before physical lowering,
preserving the old target on refusal. Pairing this whole QEC with the component
contracts is an intentional negative test, not a proposed full-paper specification.

Next work is to supply and prove local arithmetic gadget contracts, complete the
scalar/table inputs for the selected workload, discharge the resource-relevant layout
and parameter obligations, admit preparation/factory/idle-maintenance protocols, and compose the
full program. Both a concrete scheduled upper bound and a schedule-independent
causal lower bound must be stated in its eventual program contract and proved.

**Complete paper resource theorems: 0/3.** Universal compiler quantum correctness remains
open as a separate workstream; it is not a premise of the SysProg resource milestone.

The later `Examples/GE2021Readout/VM_BOUNDARY_AUDIT.json` supersedes the partial
readout checkpoints above: the complete **small readout file** now has a canonical
Lean VM resource certificate and an independent VM comparison. Its bounds include
2,871 peak qubits, a 116,787,945-ns call-return upper bound, and an 85,536,000-ns
scheduling-independent routing floor. Attaching the authored public interfaces
and extending the three-position control to the full RSA-2048 workload remain
open; this is not the complete paper resource theorem.

The preparation implementation now has proved resource/protocol/SSA transport for
arbitrary qubit bases, syndrome bases and entry times (`RetainedRelocation`),
including all service axes and scheduling-independent lower bounds. The readable
`Examples/GE2021PreparationShared/relocated.sysprog` calls it twice with distinct
address ranges and explicit caller releases; the VM reports 1,358 peak qubits and
22,792,727 ns. This is a source-refactoring control. Its exact syntax transformation
is checked. The subsequent `RelocatedResources.source_resource_contract` now also
proves universal wrapper expansion and source-linked physical bounds for every
ancilla/syndrome base and entry epoch: 729 returned ready qubits, at most 1,358
qubits, elapsed time at most 11,396,320 ns, and a scheduling-independent floor of
9,743,500 ns on the fixed machine. All machine axes, SSA and the written decoded
record interface are covered. Source transport preserves loops and reuses the
saved extraction proof. See `Examples/GE2021PreparationShared/SOURCE_AUDIT.json`.

`RelocatedCall.certificate` now assembles the public source-call contract at any
ancilla base, syndrome base and entry epoch. It retains the wrapper's saved opaque
child actions, checks the actual authored interface and all service axes, and
exposes one ownership action and one service reservation to its caller. Its
large-coordinate instance reuses the same theorem. The preparation boundary audit
checks this assembly against the live source and the independent VM.

The enclosing two-call program now has the full canonical Lean VM certificate
and a fresh independent VM comparison described above. Integration into
`cPrepMasked` and the whole GE2021 resource theorem remain open. Separate capacity controls reuse
the same proof with 1,358 qubits, zero factories and routing capacity 24 qubits/us;
the actual paper machine is unchanged. See the preparation README for the exact
boundary and remaining obligations.
