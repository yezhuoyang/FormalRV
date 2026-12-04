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

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report; `--hrs settle` compares a bound written by hand. `--hrs generate` and `--hrs check` run the two halves separately (a check reuses the plan cached beside the certificate). `--hrs busy <certificate>.plan` gives each program wire's busy time, which explains what a row waits for. The installed `.prog` report was made at `a4861fa9` (a binary built in a worktree of that commit), the `.qppm` report at `115b6650` (a clean archive), after the open Toffoli windows. The `.qec` report was recomputed at `a3902a195` after the QEC planner fix of 2026-10-23 (`b74939be5`: the data base `rv_database` is keyed by its value, not bound to the relocation base): the same 94,178,989,472,000 ns, with a byte-identical certificate (723 s, a peak footprint of 8.6 GB with `OCAMLRUNPARAM=o=40`). A report names its program by the md5 of the program text without carriage returns (`program_md5`), so it checks from a clone with any line endings.

| Stage | Bound (ns) | Hours | Report |
|---|---:|---:|---|
| `.prog` | 17,936,222,975,500 | 4.982 | `GE2021.prog.json` |
| `.qppm` | 57,601,240,479,443,000 | 16,000.3 | `GE2021.qppm.json` |
| `.qec` | 94,178,989,472,000 | 26.161 | `GE2021.qec.json` |
| System `D_sys` | 1,224,263,449,561,664 | 340.073 | `GE2021.system.json` (VM, `--require-specs`; the machine of the seven-audit standard) |

The PPM program writes every table bit of a lookup with its own joint measurement on the lookup's control, and every table bit is reserved as taken; the QEC lowering fuses those fanouts.

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. The earlier figures, 16,094.8 h and 26.478 h, ordered every unit's first record write after every earlier record access. The PPM figure is now within 1.6 h of the program's dependencies without any cross-unit record wait (16,039.7 h, a diagnostic run that is not a bound).

**The planner of 17 November 2026.** The three layer rows were regenerated on 3 December 2026 with `--hrs both` and `--hrs pin` by `export_hierarchy` (program row: built from 66e31ef6f, a clean archive; PPM row: the same build, run at d31e3b730; QEC row: the same archive with `source_events.ml` of 42b7740e8, which keeps a unit's cell needs in a hash set and builds its refusal text lazily, certificates byte-identical) after the planner fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of the stage into units could drop a dependency). The PPM row rose by 0.064% (from 15,990.1 h); the program and QEC rows are unchanged. The System row, a VM verdict, does not use the planner and is unchanged.

## Why each row is what it is

- **Program, 4.982 h, 1.3% below the paper's 5.046 h.** The reaction-limited additions and the lookup cadence fit the program's dependencies.
- **PPM, ×3,211.** Table-controlled writes and fanouts, free in the program, become joint measurements on the lookup's control qubit, with every table bit reserved. These are the program's own dependencies: on the stage before `S-ACCX-OPEN`, without any wait between units on a classical record (a diagnostic run, not a bound), the longest path was 16,039.7 h, 0.01% below its bound of 16,041.3 h.

**Every Toffoli takes one CCZ-type state (2026-10-20).** The `.qppm` is compiled with `S-ACCX-OPEN` ([`docs/design/CCZ_SELECTION_PASS.md`](../../../../../docs/design/CCZ_SELECTION_PASS.md) §8.16, owner decision): each Cuccaro `UMA`, whose CX on the carry merged away the Toffoli window's closing quarter, takes one `|AutoCCZ>` state where it was a seven-T body. The `.qppm` row falls from 16,041.3 h; the `.qec` row (the lowering had fused those bodies) and the System listing's deadline, recompiled and judged again by the VM, are unchanged.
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
| + the `.qppm`'s logical measurements and states | 0.5874 | 0.5501 | 1.82 | ×1.30 | 9.2 h |
| + idle over the full program's longest path | 0.5809 | 0.5536 | 1.81 | ×0.99 | 9.0 h |
| + idle over the PPM program's longest path | 1,448 | 10^-629 | 7.60·10^628 | ×10^628 | 1.39·10^629 yr |
| + idle over the QEC program's longest path | 1.305 | 0.2685 | 3.72 | ×10^-628 | 4.1 d |
| + idle over the System deadline (VM) | 12.03 | 5.89·10^-6 | 1.70·10^5 | ×4.6·10^4 | 6,591 yr |

- **Paper's estimate, recomputed exactly.** The estimator multiplies four survivals: topological
  error 0.17672 (its board cells for 5.05 hours at 10⁻¹⁵), distillation 0.14658 (2.70·10⁹ CCZ states at
  5.43·10⁻¹¹), runway deviation 0.0077 and post-processing 0.01. Their product, 0.6902, is printed as
  0.69 (total error rounded up to 0.31). From the same inputs the tool gets 69/100 exactly.
- **The same inputs as a stochastic-fault bound, ×0.97.** `exp(-Λ)` combines independent faults; the
  estimator subtracts each category's summed error, which is more pessimistic, and rounds up.
- **Proved source success, ×0.99.** `1 − ehTail − 2^−ehB ≥ 0.99` replaces the estimator's deviation and
  post-processing factors (0.982). **Synthesis error, ×1.00:** `E < 0.000281`.
- **The `.qppm`'s logical errors, ×1.30.** The estimator charges one CCZ state per Toffoli, and so does
  the `.qppm`: 2.71·10⁹ CCZ-type states at 5.44·10⁻¹¹ (Λ 0.148, against the estimator's 0.15), and
  2.56·10⁷ synthesized `|T>` states (0.0014). It also makes 9.69·10¹² logical measurements and `|Y+>`
  preparations (3,569 per Toffoli: table-controlled writes and fanouts are joint measurements), each one
  logical measurement's 27 rounds at the memory rate (Λ 0.26). Before `S-ACCX-OPEN` the `.qppm` kept
  the 1.09·10⁹ Cuccaro `UMA`s as seven-T bodies, 7.62·10⁹ `|T>` states (Λ 0.41), and the row was ×1.86:
  an error of our compilation that the row exposed.
- **Idle, each layer.** Every row charges the program's 9,493 blocks for that row's runtime, one round
  per µs at 10⁻¹⁵, instead of the estimator's cells for 5.05 hours. The program's longest path is
  4.98 hours (Λ 0.170 against the estimator's 0.177). The PPM program's 16,000 hours give 547, and its
  fresh qubits' lifetimes 901: 10⁶²⁸ attempts, because the PPM program measures each table-controlled
  write on the shared control qubit in turn. The QEC lowering fuses them: 26.2 hours, 3.7 attempts.
  The System deadline, 14.17 days, gives 11.62: 1.70·10⁵ attempts, each hour of the 9,493 blocks
  adding 0.034 to Λ. With the runtime, the expected time grows from the paper's 7.31 hours to
  6,591 years.
