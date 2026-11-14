# GidneyEkera2021: the machine of the seven-audit standard

[Resource audit](../../README.md) · [Paper point](../../Reports/PaperPoint) · [System row](../../Reports/HierarchicalRuntime/GE2021.system.json)

[`GE2021.machine`](GE2021.machine) (md5 `8c5bf90aae28743995d91a6e17c5f762`) is the machine of the paper point
and of the System row. It follows the standard the owner set on 10 November 2026 for the machines of all
seven audits (ResourceVC, supplement table `tab:machine-standard`): a value the paper states comes first,
then a value computed from the paper's numbers, then one shared value per hardware type; capacities are
sized from the paper's board.

It is the title-estimate machine of the listing before,
[`RuntimeGap/paper_title.machine`](../RuntimeGap/paper_title.machine), with one field changed:

| Field | Before | Standard | Source |
|---|---:|---:|---|
| `decoder_latency_ns` | 10,000 ns | 9,450 ns | computed: the paper's 10 µs reaction time less the shared 550 ns superconducting readout |

Every other field already met the standard: the paper's 1 µs cycle, distance 27, 28 factories and
135 µs CCZ and T states, the shared 25 ns one-qubit gate, 550 ns readout, 250 ns reset, 100 ns route and
40 ns frame update, the 50 ns two-qubit gate computed from the cycle, and the board's capacities. The
execution inputs are unchanged ([`RuntimeGap/execution.inputs`](../RuntimeGap/execution.inputs)).

The [Sensitivity](../../Sensitivity/README.md) points vary `paper_title.machine`, the machine before the
standard.
