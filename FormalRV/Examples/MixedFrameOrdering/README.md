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
chain. The chronological schedule moves the latter earlier. `Certificate.lean`
links the parsed loop body to its actual materialization and proves that the complete
chronological outcome multiset equals the source execution for every input matrix
and record state. `SystemMixedOrdering` obtains every inverted-pair commutation
from preserved named streams and a strict per-occurrence footprint audit. It does
not ask the example to provide a table of quantum pair proofs. Measurements retain
both outcomes, their records, multiplicity and zero-weight branches.

Physical pairs reuse `SystemNativePairs`. Frame/physical pairs reuse signed Pauli
matrix locality and the existing guard-stability framework. A measurement writing
the condition's bit is excluded even when its data qubit is disjoint from the frame.
Frame/frame pairs use disjoint support and retain the original grouped predicates.
Protocol and machine admission remain separate, mandatory resource certificates.

`Bounds.lean` quantifies over every source-order-preserving retiming admitted by the
protocol interpreter. Its lower bound uses the mandatory measurement/decode record
dependency and machine durations, with no emitted start or loop-period premise.
The bound is not tight; these examples do not claim global schedule optimality.

The independent Python audit executes both source and chronological instruction
orders on all 16 computational-basis inputs and an entangled complex input, retaining
both measurement outcomes. It compares them with a manual result (the two H gates
cancel), detects moving Y before its measurement writer, and mutates the active
machine capacities, latencies, routing bandwidth and classical bandwidth separately.
Missing route and decode calls are also rejected by the resource VM.

Run `lake build FormalRV.Examples.MixedFrameOrdering.Bounds` and
`python -m unittest ftq_vm.test_mixed_frame_ordering` from the repository root.

This extends chronological verification of the current supported physical alphabet;
it does not prove the OCaml optimizer or every QEC lowering branch correct. The
mixed reader currently constructs native-width frame words and support lists, so
use it on local gadget bodies. The separate local-chart theorem transports such
proofs to larger callers; whole-paper sparse mixed-ordering inference is not asserted.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.MixedFrameOrdering.Certificate
python -m unittest ftq_vm.test_mixed_frame_ordering
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
