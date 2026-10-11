# Small code and scheduling certificates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

LP2 [[6,2,2]] and Steane [[7,1,3]] fixtures expose scheduling costs before paper-scale composition. A weight-four X check costs `1000 + 100 + 1000 + 4*200 + 1000 = 3900 ns` on the test machine; a Z check omits H. Disjoint calls can overlap only when their ownership and service constraints allow it.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `PulseFamily.lean`. Those claims do not provide a current certificate.

Current local source: [Bounds.lean](Bounds.lean), [Codes.lean](Codes.lean), [DirectInputs.lean](DirectInputs.lean), [InputPrograms.lean](InputPrograms.lean), [lp2_one.lean](lp2_one.lean), [lp2_parallel.lean](lp2_parallel.lean), [lp2_serial.lean](lp2_serial.lean), [lp2_slow.lean](lp2_slow.lean), [lp2_two.lean](lp2_two.lean), [lp2Source.lean](lp2Source.lean). See [the directory](./) for the remaining modules. File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Bounds.lean](Bounds.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.ScheduledExtraction.Bounds
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These fixtures exercise LP2 `[[6,2,2]]` and Steane `[[7,1,3]]` before attempting paper-sized
programs. Every positive `.sysprog` has an explicit machine, gadget contracts and program budget.
The latencies and capacities are test assumptions, not claims about physical hardware.

| Fixture | Physical and reserved peak | Finish (ns) |
|---|---:|---:|
| LP2, one round | 7 | 17,400 |
| LP2, two rounds | 7 | 32,800 |
| LP2, slower reset/decoder | 7 | 23,400 |
| Steane, one round | 8 | 25,100 |
| Steane, two rounds | 8 | 48,200 |
| Steane, slower reset/decoder | 8 | 33,100 |
| Two disjoint LP2 calls, two gate slots | 14 | 17,400 |
| Two disjoint LP2 calls, one gate slot | 13 | 32,800 |
| Nonzero record-frame producer and decoder | 1 | 3,000 |

An X check of weight four takes `1000 + 100 + 1000 + 4*200 + 1000 = 3900 ns`.
A Z check omits the H and takes `3800 ns`. LP2 has two rows of each kind; Steane has three.
The decoder adds 2000 ns. The slow machines double reset and decoder latency. The two-round
cases write twice as many syndrome bits into fresh identities and issue one explicit decoder
request; its larger input pays the corresponding classical bandwidth.

## Compiler correction

[resource_schedule.ml](../../../compiler/lib/legacy_r2/resource_schedule.ml) now summarizes `Sys_ast.gadget_body_for_export ~gadgets g`,
the same address transformation used by the renderer. Previously it summarized raw R2 bodies,
which still have implicit local-zero ancilla and record frames. This produced both spurious
dependencies between disjoint calls and missing dependencies on a nonzero returned record base.

The LP2 pair is now scheduled by the real optimizer: `32800 -> 17400 ns` when two gate slots
are available. It stays at 32800 ns with one slot. `record_frame.sysprog` checks the other
failure mode: measurement writes `c[3]`, and the decoder reading `c[3]` starts at 1000 ns.
Gadgets still reserve their complete intervals and do not share borrowed data qubits.

## Formal claims and boundaries

Each positive extraction module contains the canonical full `VMResources.ScheduledCertificate`,
exact observed time/space, all-axis capacity bounds, syntactic parameter scope, fresh syndrome
writes and fresh ancilla allocations. `Codes.lean` checks the actual exported code declarations.
`QecInputs.lean` independently reads the code sections of all six actual `.qec` inputs and proves
that their parsed stabilizers are exactly those used by the scheduled circuit proofs.
`InputPrograms.lean` additionally reads the complete six inputs, including every extraction,
decoder, round count and explicitly named ancilla/syndrome band.
`ScheduledExtraction.check` recognizes each complete extraction region in stable timestamp order;
its generic theorem connects that order to the existing CSS per-check observable semantics.

`OrderControls.lean` records why the ordering obligation matters. The deliberate negative fixture
`late_h.sysprog` moves the first ancilla H after its CNOTs. Its unsorted token sequence still
matches, but execution-order recognition and named-stream preservation both reject it. The Python
VM reports `DEPENDENCY_ORDER`. The resource VM validates the listing (17,400 ns, 8 qubits) and
counts nothing for it in `protocol_findings`: it orders events by time and does not check source
order, one of the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
This is not an accepted program.

`Bounds.lean` proves schedule-independent primitive-work floors: 4000 ns on the parallel machine
and 6800 ns on the one-gate machine. Every schedule of the parallel fixture also needs at least
13 qubits: twelve persistent data qubits and an extraction ancilla. These lower bounds do not use
authored gadget runtime ceilings and are not claims that the displayed upper schedules are optimal.

The quantum claim remains per-check ideal observable correctness. This does not establish a full
scheduled quantum channel, noisy fault tolerance, universal OCaml compiler refinement, or universal
QEC/SSA correctness. Both declarations and direct-extract bodies are independently read, but
universal whole-program input-to-output refinement remains open. The reader reconstructs
printer-erased metadata rather than asserting equality with an OCaml cache. Non-CSS and signed-row
compiler regressions are also run separately; their coverage is not promoted to a universal theorem.

## Work/time-parametric local proof reuse

`../CallMemory/PulseFamily.lean` and `pulse_family.sysprog` prove the actual pulse-loop source
for every natural `n` and `epoch`, using `SourceLoopAssembly.assemble` and the existing
`SingleGateCall` local proof. The constructor may receive an iteration-dependent, nested body;
it does not enumerate a finite set of proof seeds or run body interpreters.

The pulse family proves physical execution with one qubit, exact completion `100*n + epoch`
for nonempty loops, and a `100*n` ns lower bound for every legal retiming on its one-gate machine.
`file_family` binds this to the actual machine and program spec whenever
`100*n + epoch <= 1000000000`. A million-call application uses these theorems without reducing
a million-instruction checker. The independent VM tests zero through 10,000 calls at several
epochs and rejects overlapping calls that borrow the same qubit.

The universal results are source-block construction and physical file certificates. The complete
opaque VM bundle is checked for the concrete pulse witness; synthesizing every opaque memory and
protocol contract for arbitrary work-changing composite gadgets remains open. No universal resource
or compiler claim follows just from the new loop constructor.

## Regeneration and checks

With the repository's OCaml environment loaded, build `test/scheduled_extraction.exe` under
`compiler/`, then run it with this directory as its output argument. It emits six actual R2
`.qec`/`.machine`/`.spec`/`.sysprog` cases, the two optimizer comparisons, the record-frame case,
and the two source-code AST modules. `late_h.sysprog` is a deliberately edited negative control.

Build the extraction example modules, `QecInputs`, `InputPrograms`, `OrderControls`, `RecordFrame`,
`Bounds`, and
`FormalRV.Examples.CallMemory.PulseFamily` with Lake. Run
`dune runtest --root ftq_vm/ocaml` for the focused VM cases
(`ftq_vm/ocaml/test/cases/scheduled_extraction.cases`).
The broader regression command is `python -m unittest discover -s ftq_vm -p 'test_*.py'`.
Audit output and artifact hashes are in
`compiler/_scratch/resource-review/SCHEDULED_EXTRACTION_AUDIT.json`.

The current validation passed all 204 VM tests. The fresh audit checked 26 compiler scheduler
fixtures, nine positive examples above, the pulse witness and the expected late-H refusal.
All 29 regenerated artifacts matched the fixture bytes in this example directory exactly.
The compiler's circuit regressions also passed 128 readout pullbacks, 1868 preserved observables
and 392 rejected mutations; its SSA, lifetime, scheduler, renaming and local-scaling controls passed.

</details>
