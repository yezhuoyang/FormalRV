# Scheduling with retained records and conditional feedback

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Disjoint qubits alone do not justify reordering: a frame may read an outcome produced earlier.

## Check this example

No Lean module checks the files of this folder.

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

## Complete small fixtures

These are hand-authored physical SysProg fixtures, not claimed QEC compiler outputs or
fault-tolerant algorithms. Both files have explicit unit-bearing machine and program specs.

| Machine input | fast.sysprog | slow.sysprog |
| --- | ---: | ---: |
| Qubits | 2 total | 2 total |
| Parallel gates | 2 total | 2 total |
| Decoders | 1 total | 1 total |
| Decoder latency | 200 ns | 700 ns |
| Classical bandwidth | 10 bits/us | 10 bits/us |
| Measurement duration | 100 ns | 100 ns |
| Frame update duration | 100 ns | 100 ns |
| Verified completion | 800 ns | 1800 ns |
| Verified peak physical qubits | 2 | 2 |

The program applies parallel H gates, measures two data qubits into `c[0]` and `syndrome[0]`,
decodes both records, and applies an X frame controlled by `c[0]`. The actual scheduled order
is `[0,1,2,4,5,3,6]`; only the independent second measurement crosses the first decoder/frame.
The classical rate and decoder constraints are checked by the normal resource certificates.
The fixtures use no factory, ancilla preparation, or routing work; zero demand on those axes
does not demonstrate their nonzero behavior. Existing SystemAudit and SplitBinding cases cover it.

## Independent audit and reproduction

`ftq_vm/test_record_schedule.py` checks full resource admission and branch comparisons
on both machines. The floating-point oracle uses two data qubits entangled with a spectator.
It compares all four outcome assignments under all four initial record assignments, checking
both final records and unnormalized quantum branches. The branch weights sum to one.

A negative test uses commuting operators on different quantum wires with a shared control
record. Swapping them changes the quantum branch even though the final recorded bits agree.
Other tests reject insufficient classical bandwidth, decoder count, gate count, premature
feedback, and a selector bound to the wrong register. The text VM now rejects legacy `adaptive`
flags, matching the current compiler grammar; record-dependent frame updates use
`c[0] -> pauli_frame_update X data[0]`.

```text
dune runtest --root ftq_vm/ocaml
python3 -m unittest discover -s ftq_vm -p 'test_*.py'
```

## Still required for the universal compiler endpoint

The current text VM
still refuses retained block guards. These fixtures exercise an atomic record-dependent frame,
not general block-guard execution or branch joins.

</details>
