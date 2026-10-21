# GE2021: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take), reserved tables and specialized inputs. How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/GidneyEkera2021/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/GidneyEkera2021/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report; `--hrs settle` compares a bound written by hand. `--hrs generate` and `--hrs check` run the two halves separately (a check reuses the plan cached beside the certificate). `--hrs busy <certificate>.plan` gives each program wire's busy time, which explains what a row waits for. The installed reports were made by binaries built from clean archives of commits `2da6c34c` and `b36c4753` (Cain–Xu's QEC stage) and settled at `d7bffb90`, whose `.runtime` files carry the planning lines the tool held before.

| Stage | Bound (ns) | Hours | Report |
|---|---:|---:|---|
| `.prog` | 17,936,222,975,500 | 4.982 | `GE2021.prog.json` |
| `.qppm` | 57,748,659,299,921,000 | 16,041.3 | `GE2021.qppm.json` |
| `.qec` | 94,178,989,472,000 | 26.161 | `GE2021.qec.json` |
| System `D_sys` | 1,229,886,185,045,626 | 341.635 | `GE2021.system.json` (VM, `--require-specs`) |

The PPM program writes every table bit of a lookup with its own joint measurement on the lookup's control, and every table bit is reserved as taken; the QEC lowering fuses those fanouts.

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. The earlier figures, 16,094.8 h and 26.478 h, ordered every unit's first record write after every earlier record access. The PPM figure is now within 1.6 h of the program's dependencies without any cross-unit record wait (16,039.7 h, a diagnostic run that is not a bound).

## Why each row is what it is

- **Program, 4.982 h, 1.3% below the paper's 5.046 h.** The reaction-limited additions and the lookup cadence fit the program's dependencies.
- **PPM, ×3,220.** Table-controlled writes and fanouts, free in the program, become joint measurements on the lookup's control qubit, with every table bit reserved. These are the program's own dependencies: without any wait between units on a classical record (a diagnostic run, not a bound) the longest path is 16,039.7 h, 0.01% below the bound.
- **QEC, ×0.0016.** The lowering fuses the fanouts into merges that reach many targets at once. Its 9,492 data blocks are busy 312 at a time on average (`--hrs busy`: their busy times add up to 312 times the longest path).
- **System, ×13.06.** The listing serializes lookup-node work and decodes in batches.

## Success probability, row by row

The shot count is proved at the `.qppm` layer (`../../Semantic/Compilation/StochasticSuccess.lean`):
`E[N] <= 1/(exp(-Λ)·b)`, `Λ` summed over the `.qppm`'s fault locations at the paper's published
rates. The layers below are assumed to realise these rates; they supply only the time of an attempt,
which fixes the idle locations (every logical qubit, one location per round). Each row changes one
assumption of the row above, so each gap names its cause. The table is `export_hierarchy.exe
--expected-attempts` (ResourceVC `figures/expected_attempts.json`); the paper's own model is [`GE2021.success`](GE2021.success).

| Row | Λ | Success | Expected attempts | Gap | Expected time |
|---|---:|---:|---:|---:|---:|
| Paper's estimate |  | 0.69 | 1.45 |  | 7.3 h |
| Paper's formula, recomputed from its inputs |  | 0.69 | 1.45 | ×1.00 | 7.3 h |
| Paper's inputs as a stochastic-fault bound | 0.3233 | 0.711 | 1.41 | ×0.97 | 7.1 h |
| + proved source success | 0.3233 | 0.7165 | 1.4 | ×0.99 | 7.0 h |
| + synthesis (approximation) error | 0.3233 | 0.7163 | 1.4 | ×1.00 | 7.0 h |
| + the `.qppm`'s logical measurements and states | 0.9425 | 0.3857 | 2.59 | ×1.86 | 13.1 h |
| + idle over the full program's longest path | 0.936 | 0.3882 | 2.58 | ×0.99 | 12.8 h |
| + idle over the PPM program's longest path | 1,481 | 10^-643 | 1.35·10^643 | ×10^643 | 2.46·10^643 yr |
| + idle over the QEC program's longest path | 1.66 | 0.1882 | 5.31 | ×10^-642 | 5.8 d |
| + idle over the System deadline (VM) | 12.44 | 3.91·10^-6 | 2.56·10^5 | ×10^5 | 9,962 yr |

- **Paper's estimate, recomputed exactly.** The estimator multiplies four survivals: topological
  error 0.17672 (its board cells for 5.05 hours at 10⁻¹⁵), distillation 0.14658 (2.70·10⁹ CCZ states at
  5.43·10⁻¹¹), runway deviation 0.0077 and post-processing 0.01. Their product, 0.6902, is printed as
  0.69 (total error rounded up to 0.31). From the same inputs the tool gets 69/100 exactly.
- **The same inputs as a stochastic-fault bound, ×0.97.** `exp(-Λ)` combines independent faults; the
  estimator subtracts each category's summed error, which is more pessimistic, and rounds up.
- **Proved source success, ×0.99.** `1 − ehTail − 2^−ehB ≥ 0.99` replaces the estimator's deviation and
  post-processing factors (0.982). **Synthesis error, ×1.00:** `E < 0.000281`.
- **The `.qppm`'s logical errors, ×1.86.** The estimator charges one CCZ state per Toffoli. The `.qppm`
  also makes 9.72·10¹² logical measurements and `|Y+>` preparations (3,580 per Toffoli: table-controlled
  writes and fanouts are joint measurements), each one logical measurement's 27 rounds at the memory
  rate (Λ 0.26); and it keeps 1.09·10⁹ of its 2.71·10⁹ Toffolis as seven-T bodies, 7.62·10⁹ `|T>`
  states (Λ 0.41, where the estimator's states give 0.15).
- **Idle, each layer.** Every row charges the program's 9,493 blocks for that row's runtime, one round
  per µs at 10⁻¹⁵, instead of the estimator's cells for 5.05 hours. The program's longest path is
  4.98 hours (Λ 0.170 against the estimator's 0.177). The PPM program's 16,041 hours give 548, and its
  fresh qubits' lifetimes 932: 10⁶⁴³ attempts, because the PPM program measures each table-controlled
  write on the shared control qubit in turn. The QEC lowering fuses them: 26.2 hours, 5.3 attempts.
  The System deadline, 14.23 days, gives 11.68: 2.56·10⁵ attempts, each hour of the 9,493 blocks
  adding 0.034 to Λ. With the runtime, the expected time grows from the paper's 7.31 hours to
  9,962 years.
