# Small code and scheduling certificates

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

LP2 [[6,2,2]] and Steane [[7,1,3]] fixtures expose scheduling costs before paper-scale composition. A weight-four X check costs `1000 + 100 + 1000 + 4*200 + 1000 = 3900 ns` on the test machine; a Z check omits H. Disjoint calls can overlap only when their ownership and service constraints allow it.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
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

The deliberate negative fixture
`late_h.sysprog` moves the first ancilla H after its CNOTs. The Python
VM reports `DEPENDENCY_ORDER`. The resource VM validates the listing (17,400 ns, 8 qubits) and
counts nothing for it in `protocol_findings`: it orders events by time and does not check source
order, one of the rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
This is not an accepted program.

Non-CSS and signed-row
compiler regressions are also run separately; their coverage is not promoted to a universal theorem.

## Regeneration and checks

With the repository's OCaml environment loaded, build `test/scheduled_extraction.exe` under
`compiler/`, then run it with this directory as its output argument. It emits six actual R2
`.qec`/`.machine`/`.spec`/`.sysprog` cases, the two optimizer comparisons, the record-frame case.
`late_h.sysprog` is a deliberately edited negative control.

Run
`dune runtest --root ftq_vm/ocaml` for the focused VM cases
(`ftq_vm/ocaml/test/cases/scheduled_extraction.cases`).
The broader regression command is `python3 -m unittest discover -s ftq_vm -p 'test_*.py'`.

The current validation passed all 204 VM tests.
The compiler's circuit regressions also passed 128 readout pullbacks, 1868 preserved observables
and 392 rejected mutations; its SSA, lifetime, scheduler, renaming and local-scaling controls passed.

</details>
