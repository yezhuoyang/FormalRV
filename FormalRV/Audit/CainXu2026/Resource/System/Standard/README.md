# CainXu2026: the machine and system contracts of the seven-audit standard

[System resources](../README.md) · [Inputs before the standard](../Full/README.md) · [Piece receipts](../Pieces)

[`CainXu2026.machine`](CainXu2026.machine) (md5 `50e3c5dbbe9888076aba7e55125ff926`) and
[`CainXu2026.sysspec`](CainXu2026.sysspec) (md5 `db53852b5e23d3a181aed923040b9f82`) are the machine and the
system contracts of the installed listing `CainXu2026.sysprog/`. They follow the standard the owner set on
10 November 2026 for the machines of all seven audits (ResourceVC, supplement table `tab:machine-standard`):
a value the paper states comes first, then a value computed from the paper's numbers, then one shared value
per hardware type (neutral atoms: Zhou 2025's Table I); the decoder comes from the literature when the paper
states neither a decoder nor a reaction time that bounds it; capacities are the program's peaks rounded up.
The paper point's execution inputs are unchanged
([`../Full/CainXu2026.paper_point.inputs`](../Full/CainXu2026.paper_point.inputs)).

The fields that differ from [`../Full/CainXu2026.machine`](../Full/CainXu2026.machine), the machine before the
standard:

| Field | Before | Standard | Source |
|---|---:|---:|---|
| `gate1q_ns` | 10,000 ns | 1,000 ns | shared neutral-atom value |
| `gate2q_ns` | 20,000 ns | 31,250 ns | computed: the paper measures X and Z checks one after the other (`main.tex` l.213), so Zhou's gate, readout and reset times are scaled by 0.3125 to fit two in the paper's 1 ms cycle |
| `measure_ns` | 400,000 ns | 156,250 ns | the same scaling of Zhou's 500 µs readout |
| `reset_ns` | 100,000 ns | 31,250 ns | the same scaling of Zhou's 100 µs reset |
| `route_latency_ns` | 1,000 ns | 500,000 ns | shared neutral-atom value (Zhou's atom transport) |
| `decoder_latency_ns` | 1,000,000 ns | 25,480 ns | literature: one decoding window of the paper's LP24 code at the speed of IBM's Relay-BP FPGA decoder (arXiv:2510.21600 Sec. 7) |
| `pauli_frame_update_ns` | 1,000 ns | 40 ns | shared value |
| `decoder_bandwidth`, `decoder_window_rounds` | absent | 4 bits/µs, 10 | board-sized decoder input; the standard's 10-round window |
| factory latency (T state) | 1,000 ns | 5,000,000 ns | the paper's 5 ms |
| `qubits` | 10¹² | 401,000 | the program's peak (400,371) |
| `max_parallel_gates` | 10¹² | 148,000 | the program's peak (147,837) |
| `decoders` | 10¹² | 58 | the program's peak |
| `classical_data_bandwidth` | 1,000,000 bits/µs | 173,000 bits/µs | the program's peak, rounded up |
| `qubit_routing_bandwidth` | 1,000,000 qubits/µs | 27,300 qubits/µs | the program's peak |
| `ancilla_bandwidth` | 1,000,000 qubits/µs | 173,000 qubits/µs | the program's peak on this machine's times: the compiler's C6 check needs 172,005 (172,000 was refused, 11 November 2026) |

The system contracts restate these capacities in every budget line in place of the 10¹² of the machine before.
Two runtime budgets are raised: `cxModExp` to 1.5·10²⁰ ns and the program to 1.51·10²⁰ ns, since on this
machine the exponentiation's reservation is 1.41·10²⁰ ns, above the 10²⁰ ns of the contracts before (the VM's
`GADGET_BUDGET` refusal of piece 5, 11 November 2026). The 1,160 factories per batch are the paper's.
