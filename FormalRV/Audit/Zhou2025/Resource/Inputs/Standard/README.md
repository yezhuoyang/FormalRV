# Zhou2025: the machine of the seven-audit standard

[Inputs](../README.md) · [Paper point](../../Reports/PaperPoint/) · [System row](../../Reports/HierarchicalRuntime/Zhou2025.system.json)

[`Zhou2025.machine`](Zhou2025.machine) (md5 `77d705ce93b229e0f112c69110b97f18`) is the machine of the paper point and of the
System row, at Table II's point. It follows the standard the owner set on 10 November 2026 for the
machines of all seven audits (ResourceVC, supplement table `tab:machine-standard`): a value the paper
states comes first, then a value computed from the paper's numbers, then one shared value per hardware
type; capacities are sized from the paper's board, one decoder per block and every check qubit busy,
and raised to the program's peak where the board's value is below it.  The listing is compiled with
`--opt classical-headroom=440000`, which plans 440,000 bits/µs of classical data below the capacity,
because the compiler plans the classical step of `cPrepMasked` to the whole capacity and the root's
whole-window sum lands about 430,000 bits/µs above whatever capacity it is given (owner, 15 November 2026).

The execution inputs are unchanged ([`paper.inputs`](../paper.inputs)). The fields that differ from
[`paper.machine`](../paper.machine), the machine before the standard:

| Field | Before | Standard | Source |
|---|---:|---:|---|
| `qubits` | 100,000,000 | 19,032,000 | the program's peak, in place of the paper's 19,000,000 atoms (Table II), which the listing exceeds by 0.17% (owner, 15 November 2026) |
| `reset_ns` | 1,000 ns | 100,000 ns | computed: the 1 ms cycle less four 100 µs two-qubit gate layers and the 500 µs readout |
| `decoder_latency_ns` | 1,000,000 ns | 500,000 ns | the paper's 500 µs decoding (Table I), the 1 ms reaction time less the 500 µs readout |
| `decoders` | 100,000 | 19,444 | board, raised to the program's peak |
| `decoder_bandwidth` | 100,000 bits/µs | 1 bit/µs | board: a decoder reads one `d = 27` block's 728 checks each 1 ms cycle (0.728 bits/µs, rounded up) |
| `max_parallel_gates` | 50,000,000 | 13,688,576 | board, raised to the program's peak |
| `classical_data_bandwidth` | 100,000,000 bits/µs | 14,155,232 bits/µs | board, raised to the program's peak; the listing compiled with `classical-headroom=440000` |
| `ancilla_bandwidth` | 100,000,000 qubits/µs | 13,319,140 qubits/µs | board, raised to the program's peak |
| `qubit_routing_bandwidth` | 100,000,000 qubits/µs | 3,172,608 qubits/µs | board, raised to the program's peak |
| `spec factory` (`\|T⟩`) latency | 7,000,000 ns | 11,000,000 ns | computed: the paper's 1.5 × 10⁴ qubit-rounds per cultivated `\|T⟩` (main.tex:533) on one `d = 27` patch's 1,458 qubits, 11 rounds of 1 ms |

The other fields are the paper's (192 factories, 1 µs one-qubit gate, 500 µs readout, 500 µs route) or
computed from them (100 µs two-qubit gate: the paper's "around 400 µs" of gates a cycle over four
layers), the shared 40 ns frame update, the 10-round decoder window, and the `|CCZ>` and `|AutoCCZ>`
factories at 34 ms, the standard's one assumed value ([`../README.md`](../README.md#papermachine)).

On this machine the listing takes 9,018.74 days a run against 4,359.07 days on the machine before
(×2.069): each 27-round merge decode waits 19.7 ms for its input (each decoder takes the board's 1 bit/µs;
the compiler's streamed decode is off in this recipe), the check round takes 1.201 ms against the paper's
1 ms (two 100 µs resets on its critical path), and `classical-headroom=440000` adds 0.85% (8,942.47 days
without it, a listing above this machine's parallel gates, decoders, classical data and ancilla supply). VM `0a2ebfcc`, `RESOURCE_VALIDATED`
([PaperPoint](../../Reports/PaperPoint/)): 779,219,265,470,382,416 ns, peak 19,031,802 qubits; 19,432
decoders, 13,660,696 gates, 66 factories, 14,146,496 bits/µs of classical data, 3,096,063 qubits/µs of
routing, 13,310,920 qubits/µs of ancilla supply (4,629 cpu-s). The [Sensitivity](../../Sensitivity/README.md) points vary `paper.machine`.
