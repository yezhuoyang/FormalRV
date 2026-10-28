# Mixed physical and conditional-frame ordering

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These hand-authored SysProg files isolate chronological reordering of measurement,
decoding, conditional Y, routing, a two-iteration H loop, CNOT and unconditional Z.
They are scheduling audit cases, not new complete QEC compiler exports. Both files
have explicit machine units and a program resource specification.

| Quantity | Slow | Fast |
|---|---:|---:|
| Live qubits | 4 | 4 |
| Measurement duration | 700 ns | 400 ns |
| Decoder duration | 1,100 ns | 600 ns |
| Frame duration | 500 ns | 250 ns |
| Route duration, two qubits | 900 ns | 500 ns |
| One-qubit gate duration | 130 ns | 70 ns |
| CNOT duration | 270 ns | 150 ns |
| Classical capacity | 2 bits/us | 4 bits/us |
| Routing capacity | 3 qubits/us | 4 qubits/us |
| Concrete completion upper bound | 2,300 ns | 1,250 ns |
| Measurement/decoder lower bound | 1,800 ns | 1,000 ns |

The measurement and route begin together on disjoint data. Measurement completion
allows decoding; decoding completion allows the conditional Y frame. On the other
two qubits, route completion allows two consecutive H instructions, then CNOT and Z.
That second chain finishes at 1,930/1,040 ns. The complete schedule finishes when
the conditional frame's reserved window ends. Routing bandwidth charges two qubits
over the route duration: the required integer capacities are 3 and 4 qubits/us.
The frame reads one classical bit over 500/250 ns, requiring 2/4 bits/us.
Unused ancilla/factory service parameters remain explicit but are not exercised here.

The source listing places the conditional Y before the independent route/gate/Z
chain. The chronological schedule moves the latter earlier.

No Lean module checks the files of this folder.

The independent Python audit executes both source and chronological instruction
orders on all 16 computational-basis inputs and an entangled complex input, retaining
both measurement outcomes. It compares them with a manual result (the two H gates
cancel), detects moving Y before its measurement writer, and mutates the active
machine capacities, latencies, routing bandwidth and classical bandwidth separately.
Missing route and decode calls are also rejected by the resource VM.

Run `python3 -m unittest ftq_vm.test_mixed_frame_ordering` from the repository root.

## Check this example

From the repository root:

```sh
python3 -m unittest ftq_vm.test_mixed_frame_ordering
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
