# Gidney2025: paper system machine

[Back to resource index](../../README.md)

`paper.machine` and `gadgets.sysspec` are written by
[`make_paper_machine.py`](../../Tools/Staged/make_paper_machine.py) from the paper,
`Library/2505.15917/source/main.tex`. They follow the rule of the GE2021 system machine
(`FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap`):

- **Shared fields** are fields the paper states. They match the paper.
- **Extension fields** are fields the paper does not state. Each one is the steady-state demand of
  the paper's own board, as the VM charges it.
- Wherever a faithful schedule needs more than this machine provides, the excess is a candidate gap.
  It is reported together with the assumption behind it.

## The board

The board is the paper's spatial mock-up (figure `space-overview`, `assets/man/spatial-mock-up.png`):

| Region | Size | Source |
|---|---|---|
| Compute | 7 × 18 hot patches: six CCZ factories of 3 × 4 patches, plus three columns of workspace | l.1165–1166 |
| Hot storage | 8 × 18 hot patches (131 used) | l.1164, figure |
| Cold storage | 1280 logical qubits yoked by a 2D parity-check code, 430 physical qubits each | l.1147–1149, 1163 |
| Slack | 75K physical qubits | figure, l.1172–1176 |

A hot patch is a d = 25 surface code patch of 2(d + 1)² = 1352 physical qubits (l.1161–1162). It
has d² − 1 = 624 measure qubits, each measured once per 1 µs cycle.

## Shared with the paper

| Field | Value | Source |
|---|---|---|
| `qubits` | 1,000,000 | l.1168–1172: 897,864 qubits, reported as one million with slack |
| `gate1q/gate2q/measure/reset_ns` | 25 / 50 / 550 / 250 | 4 × 50 + 550 + 250 = 1 µs, the paper's cycle (l.1223); the same composition as GE2021's machine |
| `factories` | 6 | l.1166: six magic state factories |
| `magic_state_latency_ns`, `factory_ccz` `latency` | 150,000 | l.1185–1189: 114.7 rounds per CCZ, rounded up to 150 rounds of 1 µs |
| `factory_ccz` `workspace_qubits` | 16,224 | l.1166: 3 × 4 hot patches × 1352 |
| `factory` (T) `latency`, `workspace_qubits` | 23,000 ns, 1352 | l.1183: one cultivated T state costs 30,000 qubit-rounds; on one 1352-qubit patch that is 23 rounds. Only the phase-gradient preparation consumes T states, through the certified synthesis words. |
| factory `output_qubits` | 625 (T), 1875 (CCZ) | one, or three, `Surface [[625,1,25]]` blocks of the `.qec` |

## Extension fields

| Field | Value | Derivation |
|---|---|---|
| `max_parallel_gates` | 461,136 | 739 tile-equivalents of the one-million-qubit board (10⁶ / 1352) × 624 measure qubits, each in one gate of the densest layer |
| `ancilla_bandwidth` | 1,844,544 qubits/µs | the same measure qubits, each reset within one 250 ns reset |
| `classical_data_bandwidth` | 922,272 bits/µs | the same outcomes, each sent within its 550 ns readout (2 bits/µs per readout, as the VM counts it) |
| `decoders` | 1550 | one streaming decoder per patch: 126 compute + 144 hot storage + 1280 cold logical qubits |
| `decoder_bandwidth` | 624 bits/µs | one d = 25 patch's syndrome stream per cycle |
| `decoder_window_rounds` | 10 | owner decision 2026-10-06, the same value as GE2021's machine: a decoder may batch at most 10 rounds of syndrome. The compiler derives each maintenance contract's decoder count and batch from it (`derive-decoders`), and the VM checks them. Below 9 a d = 25 patch needs two decoders per block. |
| `qubit_routing_bandwidth` | 121,680 qubits/µs | the routing area: 3 workspace columns × 18 (l.1166) and the six hot-storage corridors of about 6 patches (figure), 90 patches × 1352, reconnected once per µs |
| `route_latency_ns` | 100 | an engineering assumption; the paper does not model routing. GE2021's headline uses the same value. |
| `decoder_latency_ns` | 10,000 | the per-job decoder latency only. The paper assumes a 10 µs control-system reaction time (l.1223). In this model a reaction is derived: the syndrome transfer at `decoder_bandwidth`, then this latency, plus queueing for a free decoder. The paper's uniform reaction time is therefore a gap the audit tests, not an input. |
| `pauli_frame_update_ns` | 40 | a classical control-system update, as for GE2021 |

## What this machine does not model

- **Cold storage.** The `.qec` language has one code family per file, and nothing can express yoked
  surface codes or streaming between cold and hot storage (see
  `docs/design/QEC_STORAGE_SURGERY_CAPABILITIES.md`). Every logical qubit of the compiled program
  is therefore a hot d = 25 block. The 1280 exponent qubits that the paper keeps at 430 physical
  qubits each cost 625 data qubits plus their maintenance here. A qubit-capacity refusal at this
  machine's one million qubits is caused by this language gap. It is not a gap in the paper.
- **Factory internals.** Cultivation and 8T→CCZ distillation are contracts (latency, footprint,
  output), not compiled programs.

## Files

- `paper.machine`: the machine line and the `factory` and `factory_ccz` contracts.
- `gadgets.sysspec`: one contract per gadget of `Gidney2025.qec`, at the machine's service
  capacities, with qubits and runtime unbounded. This is the loose system specification the staged
  compiler needs, as for GE2021.
