# Beverland2022: layer runtimes as longest paths, and success row by row

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take). How to set these up: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The point is our assumed one ([`../Inputs/Assumed/`](../Inputs/Assumed/)): the paper's (ns, 10⁻⁴) surface-code example at d = 13, with the exponent length `nA + ehL = 3072` that we chose. `HierarchicalRuntime.lean` reads the files and pins the assumptions, the established bound and its exact gap to the paper. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/). The paper's success model is [`Beverland2022.success`](Beverland2022.success).

## Toffolis, as the paper counts them

The paper implements a Toffoli with four T states (Eq. 9, html:2071) in three logical time steps, one Pauli measurement per qubit of its support (html:2045). The stages follow it:

- `.prog`: each Toffoli is priced at three steps of τ(13) = 5.2 µs (`psspc_toffoli`, 15.6 µs).
- `.qppm` (root, the PSSPC stage of `prepare_beverland_psspc --materialize-boundaries --data-axis-synthesis --external-ccz`): every Toffoli calls a four-T Jones helper (`psspcExternalCCZ*`); the earlier generic stage's seven-T bodies are gone.
- `.qec` (root, `prepare_qec` on that stage, two-tile `SurfaceTwoQubit [[338,2,13]]` data blocks for the fast-block layout and single-tile `Surface [[169,1,13]]` ancillas): 0 CCZ-type requests and 10,921,505,308 T states. That is 4 × 2,728,213,246 Toffolis = 10,912,852,984, plus 8,652,324 for the readout's synthesized rotations.

The 2,728,213,246 Toffolis are against the paper's M_Tof = 3.73·10⁹. The paper does not print its exponent length. Ours is 3072 bits; scaled to 4096, the census would be 3.64·10⁹, within 2.5% of the paper. The html prints M_Tof = 3.73·10¹⁰ (html:2328). Its own C_min = 1.23·10¹⁰ and M = 1.49·10¹⁰ fit only 3.73·10⁹ (Eq. 8 and 9), so that is the paper's typo.

## The runtime table

| Row | Runtime | Status |
|---|---:|---|
| Paper: t = τ(d) C | 17.717 h | html:2334; C = C_min = M_meas + 3 M_Tof (Eq. 8) |
| `.prog` | 11.706 h (42,142,042,534,800 ns) | established (`Beverland2022.prog.json`, 2,728,213,246 Toffolis covered) |
| `.qppm` | none | not established: the walk does not finish (below) |
| `.qec` | none | not established: plans in 1,237 s, but its units do not recur either (below); the lookup control alone is busy about 65 days |
| System `D_sys` | none | not established: the VM needs about 25–30 GB for the whole listing ([Validation](../Reports/Validation.md)) |

### Why each row is what it is

- **Program, ×0.661 of the paper.** Three causes, each measured:
  - The census holds 0.731 of the paper's Toffolis (exponent length, above).
  - The paper's C also spends one step on each of its M_meas = 1.08·10⁹ measurements; at this layer a measurement is free (×0.912).
  - The longest path lets independent Toffolis overlap: 11.706 h against 3 × 2,728,213,246 × 5.2 µs = 11.823 h (×0.990).
- **PPM: frame-limited, no recurrence.**
  - The plan applies 3.17·10⁹ units: each lookup is five units, applied 5.27·10⁸ times, plus the Jones helper inside it (`--hrs busy`). GE2021's plan has the same shape, 2.08·10⁹ applications, and walks in 38 minutes, because its units recur and are memoized: 129 certificates in all.
  - Here no unit's relative frontier recurs. In each Cuccaro adder, the Pauli-frame records of the 4,185 wires advance 33,492 ticks per adder while the wires advance 23,013 (a key-difference diagnostic over the first 994 units). A Jones helper writes its frame corrections only after its last measurement, so the frame chain is longer than the wire chain. Every unit is new: 1,855 certificates for 1,856 units, about 6 MB each.
  - So the PPM program is limited by its frame corrections even at zero reaction time. Its row is not established until the walk can compose frame-limited units without enumerating them.
- **QEC: the same, one layer down.**
  - The plan (89 forms, 256,920 instances, 1.55·10⁷ unit applications) is ready after 1,237 CPU-seconds.
  - The walk again finds no unit that recurs: 0 memo hits and a new certificate for each unit, about 7.5 MB apiece. It was stopped at 1,280 units with a 17 GB heap and 6 GB of the machine free.
- **What would establish both rows.** The walker keys a unit by its frontier relative to its earliest wire, and raises only *lagging* wires. A frame-limited stage needs the key taken relative to the latest record mark as well, with wires lagging those marks raised. Raising only delays, so the result would still be a checked upper bound. This changes the walker for every paper and is proposed, not done.

### QEC lowering and the general passes

GE2021's QEC is compiled with the general passes `fuse-fanout`, `grid-layers`, `dead-port-read`, `fuse-cx-pair` and `pipeline-carry` (its System report). They were tried on this stage:

- **`fuse-fanout` and `fuse-cx-pair` find nothing to fuse.** The recompiled QEC is byte-identical to the installed one. Here every table bit of a lookup is three quarter-rotation Pauli-product measurements with `|Y+>` ancillas on the lookup's control: the PSSPC Cliffords are charged, not eliminated (owner decision of 20 October). Neither pass recognizes that form inside the guarded table-bit blocks.
- **The plan.** It walks 1.55·10⁷ units. The lookup control alone is busy 1.41·10¹³ rounds of 400 ns, about 65 days (`--hrs busy`), which bounds the QEC row from below.
- **Three passes are refused under the two-tile layout:**
  - `pipeline-carry` lowers only through R1, which cannot place the layout;
  - `dead-port-read` turns the Jones helper's reused ancilla into a destructive readout;
  - `grid-layers` makes `maskedPhaseParity`'s wire indices non-affine for the family assignment.

## Success probability, row by row

`export_hierarchy.exe --expected-attempts . <out.json> FormalRV/Audit/Beverland2022/Resource/Runtime/Beverland2022`. Each row changes one assumption of the row above.

**No source success is proved for this program at this point.** The paper takes one run of the noiseless algorithm to succeed: it does not count sampling repeats (html:2220-2222). The rows from "source" down are therefore *conditional* on that assumed success of 1.

| Row | Λ | Success | Expected attempts | Expected time |
|---|---:|---:|---:|---:|
| Paper's estimate (budget ε = 1/3) |  | 2/3 | 1.50 | 26.6 h |
| Paper's formula, recomputed from its inputs |  | 2/3 | 1.50 | 26.6 h |
| Paper's inputs as a stochastic-fault bound | 0.1022 | 0.8025 | 1.246 | 22.1 h |
| + the paper's source success 1 (not proved) | 0.1022 | 0.9028 | 1.108 | 19.6 h |
| + synthesis error E = 0.00524 | 0.1022 | 0.8981 | 1.113 | 19.7 h |
| + the `.qppm`'s logical measurements and states | 0.1031 | 0.8973 | 1.114 | 19.7 h |
| + idle over the full program's longest path | 0.0296 | 0.9657 | 1.036 | 12.1 h |
| + idle over the PPM, QEC and System rows | | | | not established (rows above) |

- **Paper's estimate, recomputed exactly.**
  - The paper keeps ε_log + ε_dis + ε_syn ≤ ε = 1/3 (Eq. 10). The terms are:
    - ε_log = Q C P(d) = 25,481 tiles × 1.23·10¹⁰ steps × 3·10⁻¹⁶ = 0.0940;
    - ε_dis = M P_T = 1.49·10¹⁰ × 5.51·10⁻¹³ = 0.0082;
    - ε_syn = ε/3, since synthesis takes its whole share.
  - The product of the three survivals is 0.7987. The paper states only the budget, so its error is written rounded up to a multiple of 1/3, which gives 2/3 exactly.
- **The same inputs as a stochastic-fault bound, ×0.80.** `exp(−Λ)` over the idle and distillation locations, times the synthesis survival 8/9.
- **Source, ×0.89.** The paper's own algorithm success, 1, replaces its synthesis factor. This is an assumption, not a proof.
- **Synthesis.** Every synthesized rotation request has certified error at most 2·10⁻⁹ (`CliffordTSpec.ctEps_le`). The `.qppm` makes 2,619,904 requests, so E ≤ 0.00524. That is far below the paper's ε/3 share: the paper budgets M_R = 12 rotations, while our semiclassical readout synthesizes 2.6 million.
- **The `.qppm`'s locations, ×1.00.** They replace the paper's distillation count:
  - 1.02·10¹³ logical measurements and `|Y+>` preparations at P(13) = 3·10⁻¹⁶ (Λ 0.0031; the paper's Q·C idle covers them);
  - 1.09·10¹⁰ T states at 5.51·10⁻¹³ (Λ 0.0060, against the paper's 0.0082 for 1.49·10¹⁰).
- **Idle over the program's runtime, ×0.93.**
  - The register is 4,231 two-tile blocks (8,462 logical qubits) for 11.706 h, 4.46·10¹⁴ block-rounds of 400 ns (Λ 0.0206).
  - The paper charges 25,481 tiles for 17.7 h (Λ 0.0940).
  - Our logical qubits are fewer than the paper's Q_alg = 12,581 (its unavailable Rust/QIR program), and the program's longest path is shorter.
  - The rows below charge the same blocks for longer runtimes, so they are where success falls; they wait for the PPM, QEC and System rows.
