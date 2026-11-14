# Pinnacle: the machine of the seven-audit standard

[Inputs](../README.md) · [Assumed point](../Assumed/README.md) · [System row](../../Reports/HierarchicalRuntime/Pinnacle.system.json)

[`Pinnacle.machine`](Pinnacle.machine) (md5 `649609ba02eb73fe5309279c61220246`) is the machine of the System row.
It follows the standard the owner set on 10 November 2026 for the machines of all seven audits (ResourceVC,
supplement table `tab:machine-standard`): a value the paper states comes first, then a value computed from
the paper's numbers, then one shared value per hardware type; the decoder comes from the literature when
the paper states neither a decoder nor a reaction time that bounds it; capacities are sized from the
paper's board and raised to the program's peak where the compiled program needs more. The paper names no
hardware, so the machine sits with the 1 µs superconducting devices, at the paper's p = 10⁻⁴ point.

The execution inputs are unchanged ([`Assumed.inputs`](../Assumed/Assumed.inputs) for the compile,
[`AssumedListing.inputs`](../Assumed/AssumedListing.inputs) for the VM). The fields that differ from
[`assumed_us_e4.machine`](../Assumed/assumed_us_e4.machine), the machine of the earlier System listing:

| Field | Earlier | Standard | Source |
|---|---:|---:|---|
| `gate1q_ns` | 100 ns | 25 ns | shared superconducting value |
| `gate2q_ns` | 100 ns | 33 ns | computed: six two-qubit layers, a 550 ns readout and a 250 ns reset fill the paper's 1 µs cycle |
| `measure_ns` | 200 ns | 550 ns | shared superconducting value |
| `reset_ns` | 200 ns | 250 ns | shared superconducting value |
| `route_latency_ns` | 1,000 ns | 100 ns | shared superconducting value |
| `decoder_latency_ns` | 10,000 ns | 1,270 ns | literature: one 18-round window of the 254-check code at the speed of IBM's Relay-BP FPGA decoder (480 ns per 12-round window of the 144-check gross code, arXiv:2510.21600 Sec. 7); the paper's 10 µs reaction time counts from the start of an 18-cycle logical measurement, so it does not set the decoder |
| `decoder_bandwidth` | absent | 254 bits/µs | board: a decoder reads one block's 254 checks each 1 µs cycle |
| `qubits` | 86,031 | 84,000 | board, raised to the program's peak (83,596) |
| `max_parallel_gates` | 40,132 | 41,036 | board: every check qubit of the paper's board busy |
| `qubit_routing_bandwidth` | 84,136 qubits/µs | 239,000 qubits/µs | the program's peak: on the 100 ns route the 158 maintained blocks reserve 238,310 qubits/µs, which the VM refused against 84,136 (owner's decision, 12 November 2026, issue #27) |

The other fields (166 decoders, one factory, the classical data and ancilla bandwidths, the 18 µs T state,
the 40 ns frame update, the 10-round decoder window, the factory contract and the maintenance input) are
those of the earlier machine.
