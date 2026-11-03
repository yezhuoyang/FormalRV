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

## `pipelined_round` (declared; no lowering yet)

- **The claim** (`main.tex`:640, 706–708): "the syndrome extraction can be pipelined". The gates of a QEC cycle take "around 400 µs". Moving a code patch takes "around 500 µs, which is equal to the measurement time, thereby allowing pipelining of the ancilla measurements to happen simultaneously with the moves for transversal gates". This is not demonstrated.
- **`latency: 400000 ns`**: the paper's 400 µs of round gates. The measure-qubit readout (500 µs, the machine's `measure_ns`) stays **ours** and writes the round's records.
- **Workspace and services 0**: **ours**.
- **The lowering it needs** (a new premise kind; shared code, to be announced on #27 before it is written):
  - **Replaces:** an SE round that follows a transversal gate (`extract F[b][0] rounds=1`, expanded by the round helper `surfaceRound`, 1,003,000 ns over the block's data and measure qubits).
  - **By:** `premise name=pipelined_round` on the block's data and measure qubits for 400 µs, writing nothing. Then our readout of the measure qubits: 500 µs, holding only the measure qubits, writing the round's syndrome records. The block's next `route` may therefore run beside the readout. The decode reads the records at the readout's end, as now.
  - **Does not cover maintenance rounds:** VM rule 5 refuses a premise in a round body, and storage rounds are charged as a rate.
  - **Shared files:** `compiler/lib/qec_to_sys/sysc_expand.ml` (`premise_kinds`, the extract expansion through the round helpers), `compiler/test/premise_layer.ml` (a case), `docs/design/PREMISE_LAYER.md` (the kinds table). The VM's premise rule is generic and needs no edit.
  - **Open point:** the round helper requests and releases its measure qubits inside the round, so the readout after the premise needs those qubits held from the premise into the readout.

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

Figures from compiler `7ce3d49b1`, VM `4323ff7e`, `RESOURCE_VALIDATED --require-specs`:

- **Setup:** `gLaRunwayAt` at bits = 8, d = 27, with the closure recipe (late-requests), `SYSC_C4=report`.
- **C, `paper.machine`:** 2,424.4 ms, 714,175 qubits.
- **A, this machine plus `--opt premise=one_round_prep`:** 1,434.9 ms, 714,175 qubits. The verdict is `conditional_on_premises`, with `one_round_prep` at 314 executions and `pipelined_round` at 0.
- **The premises' share (C − A):** 989.5 ms (40.8%), all `one_round_prep`, since `pipelined_round` has no lowering yet.
