# GE2021 encoded-Y preparation on the fixed machine

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`input.qec` allocates one distance-27 Surface block and prepares its logical Y+ state,
including 27 rounds of extraction and nine bandwidth-limited decoder jobs. These are the
first two operations of an active `cPrepMasked` iteration in the regenerated paper QEC,
specialized to logical-ancilla block zero. This is not the complete `cPrepMasked` gadget.

This standalone program releases its 729-qubit block before termination. Its eventual closed
resource certificate cannot be used unchanged as a gadget that returns a live prepared block.
That caller interface must retain the block, transfer its lifetime to the caller, and release
only private workspace at the gadget boundary. This is a resource-composition obligation.
The existing `CallLifetimeContract` and `CallMemoryReturn` rules already support such returned
leases; the remaining task is to instantiate those rules for the paper preparation interface.

`input.machine` is a byte-identical copy of the existing GE2021Surface27 component machine.
Its values remain fixed engineering assumptions. This work changes scheduling and program
contracts; it does not tune or strengthen the machine assumptions.

| Result for the actual emitted file | Value |
|---|---:|
| Primitive instructions | 166,868 |
| Maximum simultaneously allocated qubits | 1,457 |
| Authored qubit lower bound | 729 |
| Time lower bound embedded in this listing (proved for it) | 9,743,500 ns |
| Authored program time floor in `input.sysspec` (since 2026-10-01) | 9,568,125 ns |
| Concrete scheduled upper bound | 9,813,580 ns |
| Original input schedule | 59,407,720 ns |

The VM admits the actual text against every machine capacity, latency, bandwidth, lifetime,
routing and decoding obligation it models. The lower bound uses routing work, independently
of the selected timestamps. A Surface-27 round has 52 weight-2 boundary checks and 676
weight-4 bulk checks. Their routing corridors include the check ancilla and reserve respectively
2 and 4 qubits/us for 1,500 ns. The encoder has 1,066 two-qubit routes, each reserving
2 qubits/us. Thus routing work is

`(27 * (52 * 2 + 676 * 4) + 1066 * 2) * 1500 = 116922000`,

which requires at least `116922000 / 12 = 9743500 ns` on the fixed routing bandwidth.
The 729-qubit lower bound follows from the collective release of the complete encoded block.

**Authored claim, 2026-10-01.** 9,743,500 ns is a bound for this listing, whose encoder routes
2 sites for each of its 1,066 two-qubit gates. It is not a bound for the program: the source
says only `prepare |Y+>`, and the staged `.qec -> .sysprog` compiler's certified encoder needs
only 9,611,750 ns. `input.sysspec` therefore now claims the program floor. Every block qubit lies
in a stabilizer of weight at least 2, so any encoder routes a two-qubit gate on each of the 729
qubits: `(27 * 2808 + 729) * 1500 / 12 = 9568125` ns. The checked-in `input.sysprog` was
compiled by an earlier compiler from the earlier spec and still embeds 9,743,500 ns. The proofs
and audits below are about that listing. Today's R2 compiler no longer accepts this flat input
(it requires extraction contracts, as in `../GE2021PreparationShared`), so the listing is kept
as it is rather than regenerated or hand-edited.
`LowerBounds.lean` now proves both authored lower bounds for every independently admitted
retiming and reordering of this workload. `Work.lean` proves exact work on all six service axes,
and `Timing.lean` proves the actual 9,813,580 ns completion and legal primitive durations.
Completion becomes a feasible upper-bound witness only after full admission. The complete large
resource certificate remains open. No complete paper resource theorem is claimed.
`SchedulingGap.lean` proves that the recorded completion is 70,080 ns above the work floor and
at most 1.0072 times the completion of any admitted schedule of the same instructions. Once
this schedule's admission is proved, that establishes a runtime within 0.72% of optimal on
the fixed machine. The comparison alone does not prove feasibility or optimality.

At the SysProg level the target is resource correctness. Source expansion links the exact
instructions to the audited file; it does not require a quantum-state correctness theorem.
The upper-bound obligations are machine timing, shared services, qubit lifetimes and peak
storage, and resource-valid routing/decoding. Lower bounds quantify over admissible schedules
of the same instruction workload. Quantum semantics and physical error guarantees are separate.

`audit_resource_bounds.py` runs the full preparation through `ftq_vm`, computes work on all
six service axes, and rejects six independent insufficient-capacity controls. The stored machine
is unchanged. There are no factory requests in this fragment, so its factory work is zero;
factory admission must be exercised by a different component. `RESOURCE_AUDIT.json` records
these resource-only checks without claiming Lean admission.

`Input.lean` imports the complete source and checks its machine binding and authored budget.
Its executable fidelity check compares the parsed header, parameter bindings, declared widths,
exact sequence shape and every instruction field. It avoids constructing two complete printed
copies. The source audit requires both a matching small file and a rejected changed-header control.
`LinkedInput.lean` represents the same file with the parser's canonical instruction-list spine;
its importer compares every field of all 166,868 instructions against the parsed file. Missing,
extra or reordered instructions are rejected. Calls, guards and noncanonical sequences use the
existing general importer instead; the primitive importer refuses them.

`LocalChecks.lean` checks local normalization in bounded chunks and exports those proofs
separately. Exact list equalities connect the shared chunks to the original list. `Trace.lean`
then proves the complete declarative source expansion and the exact instruction count through
the generic whole-file transport rule. This avoids reducing the whole source tree while matching
theorem arguments. The local-check artifact is about 6 MB, and the final trace-link module about
12 KB. Producing the underlying source/data artifacts remains expensive; this does not establish
whole-program proof scaling or resource admission.

`ImportControls.lean` proves exact source equality for factory, guarded and small-budget inputs.
`PrimitiveImportControls.lean` reuses the complete small-budget resource certificate through the
new representation and exercises multiple chunks. The kernel rejects false properties in both
the first and final chunks. These controls do not replace global capacity and lifetime checks.

After building the modules, `audit_source_import.py` checks their build records and reimports all
24 clean declarations in a separate process, for 48 clean-check invocations. Its report covers
exact source expansion and machine/budget binding, with large resource admission still open.
The earlier scratch service/lower-bound wrappers are superseded by the observation modules
and the separately exported service checks described below.

## Resource proof checkpoints

`OperationListFold` combines bounded kernel calculations through the canonical work definition
and completion maximum. Supplied numerical candidates are checked individually, including the
final partial chunk and empty suffix. They are neither assumptions nor native Boolean proofs.
`WorkCandidates.lean` is untrusted data produced by `generate_work_candidates.py`.

`ReleaseFloor.lean` proves that the actual collective return requires 729 live identities.
`LowerBounds.every_machine_schedule` keeps all six capacities explicit for any independently
admitted candidate schedule with the same primitive timing table. Its fixed-machine specialization
proves 729 qubits and 9,743,500 ns, without assuming the emitted timestamps are optimal.

`ServiceSweepChunks` reuses the canonical sweep. It checks each compact interval list against
the original instructions, then checks both the local run and outgoing active reservations.
Exact list equalities compose the pieces. A chunk cannot silently drop an occupied service.
The six `ServiceGates`/`ServiceFactories`/`ServiceDecoders`/`ServiceClassical`/`ServiceRouting`/
`ServiceAncilla` modules are separate checkpoints; `Services.lean` assembles them. All six have
passed the independent audit for the complete 166,868-instruction trace. Re-run the audit with
`--services` to require these checkpoints after any input or proof change.
`ServiceCandidates.lean` and `ServiceProfiles/*.json` are candidate data, not certificates.

`LocalAdmission.lean` checks supported instructions, all required factory contracts and every
quantum/classical identity against the declared register widths. It also checks the explicit
parameter witness, closed widths and timing header. Run the audit with `--local-admission` to
require this additional checked checkpoint. It neither establishes historical SSA nor replaces lifetime
or protocol execution. A negative control rejects an out-of-range ancilla in the final partial chunk.

`audit_resource_proofs.py` independently reimports the resource declarations. Its default report
covers lower bounds, exact work/completion, and small complete examples; `--services` additionally
requires all six large capacity proofs. It records timeouts in Lean's optional premise-suggestion
statistics separately and requires a clean independent import. These statistics are unrelated
to kernel proof checking. The report claims no large lifetime/protocol or whole-Shor certificate.
Both audits check source and artifact fingerprints before and after verification. A removed or
changed input prevents a new success report. Hashing streams the large files to limit memory use.
The complete current resource audit passes 78 declarations and 156 clean-check invocations,
including an independent import, six rejected proof controls and the two complete boundary examples.
The source audit separately passes 48 invocations and its metadata-fidelity controls. An admitted
large-program witness remains unproved; the lower-bound theorems quantify over admitted candidates.

The canonical Lean lifetime and routing/decoding interpreters also accept the large trace in
`compiler/_scratch/resource-review/GE2021AdmissionProbe.lean`, matching peak 1,457 and return of
all ancillas. The probe proves equality of its compact timing/environment to the source inputs,
but its execution result is runtime evidence, not a kernel resource certificate. Slow full-list
replay reinforces the need to reuse local gadget contracts for the paper.

## Small boundary and machine-sensitivity tests

`chunk_linear.sysprog` requests 65 distinct ancillas in consecutive 400 ns intervals, then
releases all 65 at 26,000 ns. Each request reserves `ceil(1000/400) = 3 qubits/us`. On a 3-qubit/us
machine, the 78,000 units of reservation work require at least 26,000 ns. `ChunkInputs.lean` and
`ChunkBounds.lean` prove a complete admitted execution and both authored bounds (65 qubits,
26,000 ns). The time bound is attained.

`chunk_overlap.sysprog` moves the last request to 25,400 ns and supplies 6 qubits/us. It overlaps
the previous request across the 64-instruction proof boundary. Its complete certificate still
observes 65 qubits and 26,000 ns; its proved time floor falls to 13,000 ns. These hand-written
timestamps are not claimed optimal. `ftq_vm` agrees and rejects reducing its bandwidth to 5.

`SweepControls.lean` checks the same text-derived instructions with the segmented sweep. Negative
controls reject lost boundary reservations, false local work, false totals and omitted intervals.
`FoldControls.lean` also changes gate/preparation latencies: work changes, including the integral
bandwidth-rounding effect. Its repeated arithmetic lists test folds only; complete admitted
executions are provided by the text examples.

The independent encoder audit reads the actual scheduled gates acting within the encoded
block and the declared QEC operators. It evolves a complete stabilizer basis forwards using
integer bitsets, then checks signed subgroup membership of all 728 checks and logical Y.
This differs from the compiler's backwards observable validator. Removing S or changing it
to S-dagger fails. This checks the encoder projection, not a complete noisy preparation or
a proof of the interleaved maintenance instruments.

## Compiler fixes exercised here

The scheduler now treats a concrete program qubit budget as a search constraint. Previously
it searched using only the 20-million-qubit machine capacity, chose an 18,264-qubit candidate,
and rejected the valid 1,457-qubit program budget afterward. The machine declaration itself
is unchanged.

Ready instructions with equal duration, demand and private-storage shape share capacity
checks. Their individual quantum ownership is still checked. Instructions with internal
service phases stay in separate groups. Grouped selection preserves the original priority
ordering among feasible instructions. The printer traverses sequences using an explicit
work list, avoiding quadratic copying and recursion through a 100,000-instruction spine.

`budget.qec` is a small regression on this same machine: three distinct virtual ancillas
are prepared, used for a 40 ns H, and returned. A one-qubit program budget produces three
440 ns intervals, for 1,320 ns total. `Budget.lean` proves the complete text-linked VM resource
certificate, the upper bound, and the authored conservative lower bounds (1 qubit, 400 ns).
Those lower bounds quantify over all independently admitted schedules on the machine,
without additionally restricting candidate schedules to the one-qubit program upper budget.

Run from the repository root:

```text
python FormalRV/Examples/GE2021Preparation/audit.py
python FormalRV/Examples/GE2021Preparation/audit_resource_bounds.py
python FormalRV/Examples/GE2021Preparation/audit_proofs.py
python FormalRV/Examples/GE2021Preparation/audit_chunk_controls.py
python FormalRV/Examples/GE2021Preparation/audit_source_import.py
python FormalRV/Examples/GE2021Preparation/audit_resource_proofs.py --services --local-admission
```

`VM_AUDIT.json` records fresh byte-equal compilations, fixed-machine/source hashes, the
forward encoder check, and controls rejecting missing routing, missing decoding, or a
program budget below the emitted peak. `LEAN_AUDIT.json` records 22 clean checks, including
a separate import of the small budget certificate. Large preparation admission is VM-audited
and checked by Lean's executable interpreters; its kernel certificate remains open. The small
budget and both boundary programs are also certified in Lean.
