# Beverland2022: the machine of the seven-audit standard

[Assumed point](../Assumed/README.md) · [System row](../../Reports/HierarchicalRuntime/Beverland2022.system.json)

[`Beverland2022.machine`](Beverland2022.machine) (md5 `8bfa6df4a856c751e57481195bf9d70b`) is the machine of the
System row. It follows the standard the owner set on 10 November 2026 for the machines of all seven audits
(ResourceVC, supplement table `tab:machine-standard`): a value the paper states comes first, then a value
computed from the paper's numbers, then one shared value per hardware type; the decoder comes from the
literature when the paper states neither a decoder nor a reaction time that bounds it; capacities are sized
from the paper's board. Its fields are in canonical order, as the compiler's `derive-contracts` requires
(`qec_sys_staged --canonical-machine`).

The execution inputs are unchanged ([`Assumed.inputs`](../Assumed/Assumed.inputs) for the compile,
[`AssumedListing.inputs`](../Assumed/AssumedListing.inputs) for the VM). The fields that differ from
[`assumed_ns_e4.machine`](../Assumed/assumed_ns_e4.machine), the machine of the listing before:

| Field | Before | Standard | Source |
|---|---:|---:|---|
| `route_latency_ns` | 400 ns | 100 ns | shared superconducting value |
| `decoder_latency_ns` | 10,000 ns | 4,021 ns | literature: one 13-round window of the `d = 13` surface code's 168 checks at the speed of Barber et al.'s FPGA decoder (Nature Electronics 8, 84 (2025): 0.81 µs per round at `d = 21`, 1.84 ns per check-round) |
| `decoder_bandwidth` | absent | 420 bits/µs | board: a decoder reads one block's 168 checks each 0.4 µs cycle |
| `max_parallel_gates` | 4,306,289 | 4,280,808 | board: every check qubit busy |
| `classical_data_bandwidth` | 43,062,890 bits/µs | 42,808,080 bits/µs | board-sized |
| `ancilla_bandwidth` | 43,062,890 qubits/µs | 42,808,080 qubits/µs | board-sized |

The other fields are the paper's (8.72 million qubits, 50 ns gates, 100 ns readout, 18 factories and the
72.8 µs T state) or computed from them (the 100 ns reset), and the 40 ns frame update is the shared value.
