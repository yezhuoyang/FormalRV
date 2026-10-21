# Gidney2025: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take), reserved tables and specialized inputs. How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/Gidney2025/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/Gidney2025/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report; `--hrs settle` compares a bound written by hand. `--hrs generate` and `--hrs check` run the two halves separately (a check reuses the plan cached beside the certificate). `--hrs busy <certificate>.plan` gives each program wire's busy time, which explains what a row waits for. The installed reports were made by binaries built from clean archives of commits `2da6c34c` and `b36c4753` (Cain–Xu's QEC stage) and settled at `d7bffb90`, whose `.runtime` files carry the planning lines the tool held before.

| Stage | Bound (ns) | Hours | Report |
|---|---:|---:|---|
| `.prog` | 13,471,868,200,000 | 3.742 | `Gidney2025.prog.json` |
| `.qppm` | 152,019,319,386,000 | 42.228 | `Gidney2025.qppm.json` |
| `.qec` (cold storage) | 111,177,031,349,000 | 30.883 | `Gidney2025.qec.json` |
| System `D_sys` (strict VM) | 609,553,334,398,122 | 169.320 | `Gidney2025.system.json` |

The per-prime tables `Pmod` and `Pm1` are reserved both ways at every layer. The System row is the written program deadline the compiler derives for the cold-storage QEC program (`derive-contracts`), validated by the VM in strict mode (`--require-specs`); the listing, its machine input and the verdict are in [`../Inputs/Strict_q1054k_shares/`](../Inputs/Strict_q1054k_shares/README.md), with the per-block maintenance shares it assumes (routing 8,000 qubits/µs, classical data 20,000 bits/µs).

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. The earlier figures, 50.001 h and 61.302 h, ordered every unit's first record write after every earlier record access. Two defects were fixed with the change. The 14 adder calls the PPM stage places by a shift were moved by the shift in qubits rather than in wires, so they landed on other qubits; with per-record marks they would give 30.886 h, not 42.228 h. At the QEC stage, the frame updates of `gLoop1` and `gLoop3Step` sit in a fan-out loop after the run that decodes the bands they read, and those reads were dropped; they now wait for the decode.

## Why each row is what it is

- **Program, 3.742 h, against the paper's 12.227 h.** At 25 µs per Toffoli, the 2-ms addition and lookup budgets leave slack on the dependency path.
- **PPM, ×11.3.** Table-controlled writes and fanouts, free in the program, become joint measurements that share the lookup's control qubit.
- **QEC, ×0.73.** The lowering fuses those fanouts into merges that reach many targets at once. Its 607 data blocks are busy 5.8 at a time on average (`--hrs busy`).
- **System, ×5.48.** The background rounds of the cold blocks and the program share one routing network. With 1,000 instead of 8,000 qubits/µs of routing for each cold block's rounds, the deadline is 11.10 days.

## Success probability, row by row

The shot count is proved at the `.qppm` layer (`../../Semantic/Compilation/StochasticSuccess.lean`):
`E[N] <= 1/(exp(-Λ)·b)`, `Λ` summed over the `.qppm`'s fault locations at the paper's published
rates. The layers below are assumed to realise these rates; they supply only the time of an attempt,
which fixes the idle locations (every logical qubit, one location per round). Each row changes one
assumption of the row above, so each gap names its cause. The table is `export_hierarchy.exe
--expected-attempts` (ResourceVC `figures/expected_attempts.json`); the paper's own model is [`Gidney2025.success`](Gidney2025.success).

| Row | Λ | Success per useful pair | Expected attempts per useful pair | Gap | Expected time (nine pairs) |
|---|---:|---:|---:|---:|---:|
| Paper's estimate |  | 0.9127 | 1.1 |  | 5.0 d |
| Paper's formula, recomputed from its inputs |  | 0.9127 | 1.1 | ×1.00 | 5.0 d |
| Paper's inputs as a stochastic-fault bound | 0.06912 | 0.9129 | 1.1 | ×1.00 | 5.0 d |
| + proved source success | 0.06912 | 0.1167 | 8.57 | ×7.83 | 38.8 d |
| + synthesis (approximation) error | 0.06912 | 0.1167 | 8.57 | ×1.00 | 38.8 d |
| + the `.qppm`'s logical measurements and states | 8.474 | 2.61·10^-5 | 3.83·10^4 | ×4,471 | 475 yr |
| + idle over the full program's longest path | 8.429 | 2.73·10^-5 | 3.66·10^4 | ×0.96 | 141 yr |
| + idle over the PPM program's longest path | 9.588 | 8.57·10^-6 | 1.17·10^5 | ×3.19 | 5,062 yr |
| + idle over the QEC program's longest path | 8.602 | 2.30·10^-5 | 4.36·10^4 | ×0.37 | 1,381 yr |
| + idle over the System deadline (VM) | 9.486 | 9.49·10^-6 | 1.05·10^5 | ×2.42 | 1.83·10^4 yr |

- **Paper's estimate, recomputed exactly.** `(1 − 10⁻¹⁵)^(6.912·10¹³)` = 0.93322 (1,600 logical qubits
  for 12 hours), printed as 93.3%, times the per-sample factor 9/9.2 (`E(shots)` = 9.2 for nine
  samples): 8397/9200 per useful pair, the paper's 9.86 shots and 4.96 days.
- **The same inputs as a stochastic-fault bound, ×1.00**, apart from the paper's rounding.
- **Proved source success, ×7.83.** One useful pair (a nonzero first word meeting the Ekerå–Håstad
  accuracy) is proved with probability at least 1/8. The paper assumes each shot is a usable sample with
  probability 9/9.2; its multi-sample recovery is not proved. **Synthesis error, ×1.00:** `E ≤ 6.4·10⁻⁸`.
- **The `.qppm`'s logical errors, ×4,471.** The `.qppm` keeps 12.0 million of its 809 million Toffolis
  as seven-T bodies: 84 million `|T>` states at 10⁻⁷, Λ 8.40. At the paper's rates a `|T>` state is
  10⁵ times noisier than a CCZ state; the QEC lowering fuses each body into one CCZ state, but the shot
  count is the `.qppm`'s. Its 1.89·10¹¹ logical measurements add 0.005.
- **Idle, each layer.** Every row charges the 415 hot blocks at 10⁻¹⁵ and the 7 cold blocks at
  194·10⁻¹⁵ per 1-µs round for that row's runtime, instead of 1,600 logical qubits for 12 hours. The
  program's longest path (3.74 hours, Λ 0.024 against the paper's 0.069) slightly lowers the bound;
  the PPM program (42.2 hours, with its fresh qubits) raises it ×3.2, the QEC program (30.9 hours)
  lowers it again, and the System deadline (7.06 days, Λ 1.08, mostly the cold blocks) gives
  1.05·10⁵ shots per useful pair: 18,300 years for nine pairs, against the paper's 4.96 days.
