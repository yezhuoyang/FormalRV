# Resource counters: read the circuit, count the work

This layer provides reusable structural counters over circuit representations. Semantic proofs establish what a circuit computes; counters establish what that same syntax contains.

## A small example

For a sequential circuit, $`T(C;D)=T(C)+T(D)`$. Physical time need not equal this count times one latency: parallelism, preparation, routing and decoding also constrain the schedule.

Use the [VM](../../ftq_vm/README.md) for a timed machine audit. Do not promote a count identity into a full-paper resource result without the workload and lowering links.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [GateCount.lean](GateCount.lean)
- [UComCount.lean](UComCount.lean)
- [QECCircuitCount.lean](QECCircuitCount.lean)
- [Interface.lean](Interface.lean)
- [ControlCount.lean](ControlCount.lean)
- [PPMCount.lean](PPMCount.lean)
- [RotationCount.lean](RotationCount.lean)
