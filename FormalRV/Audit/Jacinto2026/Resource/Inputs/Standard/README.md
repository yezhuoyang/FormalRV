# Jacinto2026: the machine of the seven-audit standard

[Inputs](../README.md) · [Paper point](../../Reports/PaperPoint/) · [System row](../../Reports/HierarchicalRuntime/Jacinto2026.system.json)

[`Jacinto2026.machine`](Jacinto2026.machine) (md5 `d7ffe18830dd9b1aff751ec1289cab60`) is the machine of the
paper point and of the System row, at the paper's monolithic column. It follows the standard the owner set
on 10 November 2026 for the machines of all seven audits (ResourceVC, supplement table
`tab:machine-standard`): a value the paper states comes first, then a value computed from the paper's
numbers, then one shared value per hardware type; capacities are sized from the paper's board, one decoder
per block and every check qubit busy.

The execution inputs are unchanged ([`monolithic.inputs`](../monolithic.inputs)). The fields that differ
from [`monolithic.machine`](../monolithic.machine), the machine before the standard:

| Field | Before | Standard | Source |
|---|---:|---:|---|
| `measure_ns` | 475 ns | 550 ns | shared superconducting value |
| `decoder_latency_ns` | 10,000 ns | 9,450 ns | computed: the paper's 10 µs reaction time less the 550 ns readout |
| `decoders` | 100,000 | 12,361 | board: one decoder per block |
| `decoder_bandwidth` | 100,000 bits/µs | 1,224 bits/µs | board: a decoder reads one `d = 35` block's 1,224 checks each 1 µs cycle |
| `max_parallel_gates` | 16,020,045 | 15,129,864 | board: every check qubit busy |
| `classical_data_bandwidth` | 100,000,000 bits/µs | 39,218,796 bits/µs | board-sized, raised to the program's peak |
| `ancilla_bandwidth` | 100,000,000 qubits/µs | 60,519,456 qubits/µs | board-sized |
| `qubit_routing_bandwidth` | 100,000,000 qubits/µs | 32,039,712 qubits/µs | board-sized |

The other fields are the paper's (32,040,090 qubits, two factories at 109.3 µs a CCZ state, the 1 µs
cycle) or already the standard's (25 ns one-qubit gate, 50 ns two-qubit gate computed from the cycle,
250 ns reset, 100 ns route, 40 ns frame update).

On this machine a step of the listing takes 7,718 ms against 6,368 ms: 1,075 ms more waiting for decoder input (each decoder takes the board's 1,224 bits/µs, so a 35-round decode waits 35 µs for its input before its latency starts; the compiler's streamed decode is off in this recipe), 241 ms more from the 1,075 ns check round against the paper's 1 µs cycle (the 475 ns readout before hid it), and 0.1 points from the readout and decoder latency (45.1 days a run against 37.2). The
[Sensitivity](../../Sensitivity/README.md) points vary `monolithic.machine`.
