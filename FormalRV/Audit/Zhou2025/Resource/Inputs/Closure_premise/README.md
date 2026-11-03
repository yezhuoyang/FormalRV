# Machine with the paper's premises declared (gap attribution)

[Inputs](../README.md) · [Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · [Premise layer](../../../../../../docs/design/PREMISE_LAYER.md) · [Gap attribution method](https://github.com/yezhuoyang/FormalRV/issues/27#issuecomment-6605721869)

This is the [paper machine](../paper.machine) with the premises Zhou2025 states declared on it:

- `spec premise.one_round_prep`, which has a lowering;
- `spec premise.pipelined_round`, which has no lowering yet.

A figure compiled with `qec_sys_staged --opt premise=NAME` is conditional on each premise it uses; the audited figure is the one without. A declared premise that no option selects is listed in the verdict with 0 executions and changes nothing.

## `one_round_prep` (F18)

- **The claim** (arXiv:2505.15907, `main.tex`:507–509): the |0⟩/|+⟩ input states "are prepared by initializing all constituent physical qubits in |0⟩/|+⟩ and performing a single SE round", which "was shown to be sufficient … when correlated decoding is applied". Correlated decoding at this scale is assumed, not demonstrated (F28).
- **`latency: 1004000 ns`**: the machine's `reset_ns` (1,000 ns) plus one SE round of the stored machine (1,003,000 ns, the VM's `round_ns` of the listing). The round count, one, is the paper's; the round's time is **ours**, the stored machine's.
- **Workspace and services 0**: **ours**; the preparation holds the block it prepares.

The lowering replaces a fresh block's |0⟩ or |+⟩ preparation, and the re-preparation of an existing block, by the premise; ours re-encodes over d rounds. Measured on `gLaRunwayAt` at bits = 8, d = 27 (2 November 2026, `RESOURCE_VALIDATED --require-specs`): 22,112.8 ms audited; 20,978.9 ms with the premise (4 sites, 42 executions); 386,869 qubits both.

## `pipelined_round` (lowered, 048b629fa)

- **The claim** (`main.tex`:640, 706–708): "the syndrome extraction can be pipelined". The gates of a QEC cycle take "around 400 µs". Moving a code patch takes "around 500 µs, which is equal to the measurement time, thereby allowing pipelining of the ancilla measurements to happen simultaneously with the moves for transversal gates". This is not demonstrated.
- **`latency: 400000 ns`**: the paper's 400 µs of round gates. The measure-qubit readout (500 µs, the machine's `measure_ns`) stays **ours** and writes the round's records.
- **Workspace and services 0**: **ours**.
- **The lowering** (`Sysc_expand`, shared):
  - **Replaces:** each block's SE round after a transversal gate (`transversal CX c t; extract c rounds=1; extract t rounds=1`), in a single-code program with no phase or member range.
  - **By:** the premise on the block's data and measure qubits, writing nothing. Then our readout of the measure qubits, 500 µs, which writes the round's syndrome bits and keeps the measure-qubit group held through it. The block's next `route` may run beside the readout. The decode stays ours.
  - **Every block's round:** the first version covered the control block's round only. Since lane mac's r11 change (announced on #27) it covers every block's round of the run.
  - **Not covered:** the CZ target's 3-round extraction through H̄ (`rounds=3`), and maintenance rounds (VM rule 5).

## Inventory of the paper's premises

Every claim the paper relies on without demonstrating it that bears on runtime or qubits:

- **(a)** already a value of the stored machine or of the stored lowering;
- **(b)** an existing premise kind;
- **(c)** a new premise kind;
- **(d)** no cost stated, so it stays an authors' gap with no number.

| Claim | `main.tex` | Stated cost | Class | In the audit |
|---|---|---|---|---|
| One SE round per transversal gate, on correlated decoding | 227, 248, 684 | one round after each gate | (a) | the `transversal-gates` lowering: one round per physical layer the block sees |
| One-round \|0⟩/\|+⟩ preparation, on correlated decoding | 507–509 | one SE round | (b) | `one_round_prep` |
| SE measurement pipelined with the next transversal move | 640, 706–708 | 400 µs of gates; the 500 µs measurement under the 500 µs move | (c) | `pipelined_round`, declared; lowering above |
| A QEC cycle's gates | 706 | about 400 µs | (a) | `gate2q_ns` 100 µs over the round's four CNOT layers |
| Moving a patch one logical qubit | 708 | about 500 µs | (a) | `route_latency_ns` |
| Reaction time | 710 | 1 ms | (a) | `decoder_latency_ns` |
| A storage QEC round every 8 ms | 690 | 8 ms | (a) | `Closure_idle/`'s `idle_period`; no runtime effect at the paper point (F30) |
| H and S moves take a transversal entangling gate's time | 240, 642 | a transversal CNOT's time | (a) | H̄ is a gate layer and a relabelling; the program has no S (its stored and closure `.qec` stages have transversal CX, CZ and XCX only) |
| The 8T→CCZ factory with cultivated \|T⟩ | 513–533 | 1.5 × 10⁴ qubit rounds per \|T⟩; 8 copies in a 12d × 1d row; no latency | (a) for the footprint, (d) for the latency | `spec factory_ccz` workspace from the stated layout; its 34 ms latency is **ours** |
| At most 192 factories | Table II | 192 | (a) | `factories` |
| Auto-corrected CCZ states | 463, 557–559 | none beyond the factory | (a) | `spec factory_autoccz` |
| One rotation per bit in the semi-classical QFT | 311 | none (the paper's cost leaves it out) | (d) | F08: our rotations are certified words; one rotation per bit needs online synthesis the paper does not construct |
| The Ekerå–Håstad exponent length | 309 | not stated | (d) | Z1: GE2021's split, n_e = 3029 |
| Correlated decoding at this scale (joint windows, a linear decoding volume) | 248–252, 289–293 | only the 1 ms reaction time | (d) | the machine's decoder count and bandwidths are non-binding |

**Constructions the paper describes and we build:** the GHZ fan-out (`transversal-ghz`) and the Bell-pair segments offset by the reaction time (`pipeline-carry`, F14). These are ours, not premises.

**Error-only claims:** Λ = 10, C = 0.1, the decoding factor α, the 5% CCZ budget and ideal factory Cliffords bear on success, not on runtime or qubits. The expected-attempts rows take the paper's rates.

## Small point (3 November 2026)

Figures from compiler `048b629fa` with lane mac's r11 change, VM `070b95d3`, `RESOURCE_VALIDATED --require-specs`, through `premise_attribution.exe`:

- **Setup:** `gLaRunwayAt` at bits = 8, d = 27, with the closure recipe (late-requests), `SYSC_C4=report`.
- **Machines:** C uses `paper.machine`; A uses this machine with the premises named.

| Figure | Premises granted | Runtime | Peak qubits | Executions |
|---|---|---:|---:|---:|
| C, audited | none | 2,424.4 ms | 714,175 | |
| A | `one_round_prep` | 1,434.9 ms | 714,175 | 314 |
| A | `pipelined_round` | 2,408.6 ms | 767,380 | 417 |
| A | both | 1,419.1 ms | 767,380 | 314 + 417 |

- **The premises' share (C − A, both):** 1,005.4 ms (41.5%). `one_round_prep` alone takes 989.5 ms, and `pipelined_round` alone 15.9 ms (0.7%).
- **`pipelined_round` fires but saves little.** Each premised round ends its readout 103 µs sooner than our 1,003 µs round (400 + 500 µs), and the block may move during the readout. But the gate's decode (the 1 ms reaction) still waits for the readout, so on this point's path the transversal steps stay reaction-limited.
- **Before the r11 change:** 346 executions and 2,413.0 ms, the control's round only.
- **Peak qubits** rise by 53,205 with `pipelined_round`. The premise's measure-qubit groups are held through the readouts. This is not attributed further.
