# Machine with a checked CCZ supply (F27)

[Inputs](../RuntimeGap/execution.inputs) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Factory supply rule](../../../../../../docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md)

The [title machine](../RuntimeGap/paper_title.machine) read under the factory supply rule (`qec_sys_staged --opt factory-supply`), with every per-tile service raised to carry the always-on factories (owner decision, 2 November 2026).

**The supply.** The AutoCCZ contract gains `output_period: 135000 ns`, the factory's own latency (P = L), and `delivery: 100 ns`, one route at the machine's `route_latency_ns` (ours). Its 28 factories are the paper's CCZ factories, 14 per piece (main.tex l.799-800); the paper states no T factory count, so the T and CCZ contracts keep the stored hold model. Under the rule every factory of a supply contract is charged for the whole run, with one latency of warm-up, and the VM refuses a listing whose requests need more than 28 states in any 135 µs.

**The raised services (ours).** On the title machine, the 28 always-on factories and the maintenance of the 9,493 data blocks do not fit: the compile is refused (`one operation demands 1 of max_parallel_gates, above the machine's 0`; issue #33). The title machine's services are per-tile figures of the paper's layout script (12,276 tiles), not values the paper states. Each is raised by exactly the 28 factories' whole-run load:

| Service | Title machine | Here | Added: 28 × the AutoCCZ contract |
|---|---:|---:|---|
| `max_parallel_gates` | 8,936,928 | 11,586,848 | 28 × 94,640 gates |
| `decoders` | 12,276 | 15,916 | 28 × 130 |
| `classical_data_bandwidth` | 17,873,856 bits/µs | 23,173,696 bits/µs | 28 × 189,280 |
| `qubit_routing_bandwidth` | 1,862,784 qubits/µs | 2,046,492 qubits/µs | 28 × 6,561 |
| `ancilla_bandwidth` | 35,747,712 qubits/µs | 35,791,364 qubits/µs | 28 × ⌈1000 · 210,401 / 135,000⌉ = 28 × 1,559 (the factory's held qubits per latency) |

The qubit count stays the title machine's 19,248,768: it is the paper's layout, factories included. A figure on this machine is the supply figure on our raised services, not the paper's machine.

**A second machine, with qubits raised (ours, 3 November 2026).** On `GE2021.machine`, the closure recipe with `factory-supply` reaches the root under VM `070b95d3`, and is refused there on qubits alone: `CAPACITY_NOT_ADMITTED peak qubits 22,967,972 > 19,248,768`. The 28 factories' workspace held for the whole run (28 × 142,688 = 3,995,264 qubits) does not fit in the paper's layout beside the compiled program. [`GE2021_qubits.machine`](GE2021_qubits.machine) is the same machine with qubits raised by exactly that workspace, to 23,244,032. A figure on it is the supply figure on our raised services and qubits. On it, the closure recipe with `factory-supply` (compiler 744e75475) is `RESOURCE_VALIDATED` under VM `070b95d3`, strict: 842,041,222,388,460 ns (233.9 h), 22,967,972 qubits. That is ×0.685 of the stored row (341.6 h) and ×46.3 of the paper's 5.05 h.
