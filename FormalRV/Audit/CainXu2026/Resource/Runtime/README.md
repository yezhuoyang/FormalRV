# CainXu2026: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take), reserved tables and specialized inputs. How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/CainXu2026/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/CainXu2026/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report; `--hrs settle` compares a bound written by hand. `--hrs generate` and `--hrs check` run the two halves separately (a check reuses the plan cached beside the certificate). `--hrs busy <certificate>.plan` gives each program wire's busy time, which explains what a row waits for. The installed `.prog` report was made at `a4861fa9` (a binary built in a worktree of that commit), the `.qppm` report at `115b6650` (a clean archive), after the open Toffoli windows. The `.qec` report was recomputed at `41a8629b1` after the QEC planner fix of 2026-10-23 (`b74939be5`: the data base `rv_database` is keyed by its value, not bound to the relocation base; 3,357 cpu-s, a peak footprint of 9.3 GB with `OCAMLRUNPARAM=o=40`, the spec unchanged): 3,794,858,754,316,000,000 ns, 1.9% longer than the 3,723,451,244,693,000,000 ns before, with the same 289,132 unit instances, 2,092,850,655 unit applications and coverage. A report names its program by the md5 of the program text without carriage returns (`program_md5`), so it checks from a clone with any line endings.

The rows below are of the stages with an address zone per lookup window (`.qppm` `5259c83d`, `.qec` `befbb061`),
which stood in the paper folder until 2026-10-23, at `Resource/System/Full/CainXu2026.paper_point.inputs`. The
installed stages share one zone among the windows (`.qppm` `fe4056ef`, `.qec` `e9861327`); they are not planned
yet, and their longest paths can be longer, because a window's lookup now waits for the previous window's
unlookup to clear the zone.

| Stage | Bound (ns) | Days | Report |
|---|---:|---:|---|
| `.prog` | 1,884,588,680,000,000 | 21.812 | `CainXu2026.prog.json` (11,078,678,128 Toffolis) |
| `.qppm` | 48,216,454,368,333,334 | 558.06 | `CainXu2026.qppm.json` (checked: 144,649,363,105,000,000/3 ns; the bound is its ceiling, settled) |
| `.qec` | 3,794,858,754,316,000,000 | 43,922.0 | `CainXu2026.qec.json` (recomputed after the QEC planner fix; 43,095.5 before) |
| System `D_sys` | not established | | `CainXu2026.system.json`: no System lowering of the paper's parallel backend |

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. Under the earlier rule, which ordered every unit's first record write after every earlier record access, the PPM and QEC bounds were 28,343,811,539,774,000,000 ns (328,053 days) and 3,806,817,865,258,000,000 ns (44,060 days).

## Why each row is what it is

- **Program, 21.81 days.** 11,078,678,128 Toffolis at 40 ms take 5,129 days of Toffoli time; the dependencies allow 235 of them in flight on average. The paper's 97 days include repetitions, so no ratio to it is formed.
- **PPM, ×25.6.** Table-controlled writes and fanouts, free in the program, become joint measurements. Each of a lookup's 1,024 table-write rows measures every target bit against the row's flag, and the rows share the target register. These are the program's own dependencies: on the stage before `S-CCX-OPEN`, with every wait between units on a classical record removed (a diagnostic run, not a bound), the PPM program's longest path was 554.33 days, 2.2% below its bound of 566.68 days. The planner walks each row as a unit, and the rows of every window's lookup as one shared call. A row's outcomes are named as two runs of consecutive indices, each taken as one record, which keeps the plan at 6 GB.
- **QEC, ×78.7.** The lowering keeps the program's logical qubits in 44 LP24 data blocks, and a block takes part in one surgery at a time. `--hrs busy` sums each block's busy time through the whole program: 34,013 days in all, 0.77 times the longest path. So on average fewer than one block is busy at any moment of the critical path, where the program layer keeps 235 Toffolis in flight. The busiest block alone works 8,258 days. Even all the blocks' work end to end would fill only 77% of the path, so at least a fifth of it is work on no data block (decoding, magic-state production, operations on logical ancillas). The same diagnostic gives 312 busy blocks on average for GE2021's 9,492 and 3.9 for Gidney2025's 371.
- **System.** No System lowering of the paper's parallel backend exists. The serial LP24 listing of the current compiler, 2,541 years per attempt ([`../System/README.md`](../System/README.md)), follows the same account as the rows above:
  - one Toffoli step takes 3.4976 s on that construction, 87.4 times the 40 ms the program row assumes;
  - the listing performs one step at a time, where the program's dependencies allow 235 on average;
  - its 2.29·10^10 step durations are 2.07 times the program's Toffolis, the remainder being the rest of its serial work ([the gap guide](../README.md));
  - 21.81 days × 87.4 × 235 × 2.07 ≈ 2,541 years.

**Every Toffoli takes one `|CCZ>` state (2026-10-20).** The `.qppm` is compiled with `S-CCX-OPEN` ([`docs/design/CCZ_SELECTION_PASS.md`](../../../../../docs/design/CCZ_SELECTION_PASS.md) §8.16, owner decision): each of the coset preparations' 8.87 million Cuccaro `UMA`s, whose CX on the carry merged away the Toffoli window's closing quarter, takes one `|CCZ>` state where it was a seven-T body. The `.qppm` row falls from 566.68 days; the `.qec` row, whose lowering had fused those bodies, is unchanged.

## Cost of the runs

Planning the program stage took about 1.7 hours on the per-window stages: each of the 418 windows of a multiply-add had its own address zone, so its lookup was a separate 2.1-million-event unit. The plan is cached beside the certificate (`<certificate>.plan`), so a check or a restart does not plan again.

| Stage | Planning | One walk | Peak memory |
|---|---:|---:|---:|
| `.prog` | 1.7 h | 5 to 8 min | 7.4 GB |
| `.qppm` | 22 min | about 40 min | 11.8 GB |
| `.qec` | 23 min | about 31 min (2.1 billion unit applications) | 13.9 GB |

The QEC stage names 2.1 million host-input cells that no unit writes, and 37,030 bands that no unit reads across units. They order nothing and are dropped before the walk (commit `b36c4753`); with them, a walk took about 39 hours.

## Success probability, row by row

The shot count is proved at the `.qppm` layer (`../../Semantic/Compilation/StochasticSuccess.lean`):
`E[N] <= 1/(exp(-Λ)·b)`, `Λ` summed over the `.qppm`'s fault locations at the paper's published
rates. The layers below are assumed to realise these rates; they supply only the time of an attempt,
which fixes the idle locations (every logical qubit, one location per round). Each row changes one
assumption of the row above, so each gap names its cause. The table is `export_hierarchy.exe
--expected-attempts` (ResourceVC `figures/expected_attempts.json`); the paper states no success model for its 97-day point.

| Row | Λ | Success | Expected attempts | Gap | Expected time |
|---|---:|---:|---:|---:|---:|
| Paper's estimate | | n.s. | n.s. | | |
| Paper's formula, recomputed from its inputs | | n.s. | n.s. | | |
| Paper's inputs as a stochastic-fault bound | | n.s. | n.s. | | |
| + proved source success |  | 0.99 | 1.01 |  |  |
| + synthesis (approximation) error |  | 0.9897 | 1.01 | ×1.00 |  |
| + the `.qppm`'s logical measurements and states | 1,455 | 10^-632 | 1.03·10^632 | ×10^632 |  |
| + idle over the full program's longest path | 1,456 | 10^-632 | 2.19·10^632 | ×2.13 | 1.31·10^631 yr |
| + idle over the PPM program's longest path | 3,557 | 10^-1,545 | 5.64·10^1,544 | ×10^912 | 8.62·10^1,544 yr |
| + idle over the QEC program's longest path | 2,973 | 10^-1,291 | 1.77·10^1,291 | ×10^-254 | 2.13·10^1,293 yr |
| + idle over the System deadline (VM) | | n.e. | n.e. | | |

- **The paper states no success estimate** for its 97-day point, so there is nothing to reproduce;
  the hierarchy starts from the proved source success, 0.99, less the synthesis error `E < 0.000281`.
- **The `.qppm`'s logical errors, ×10⁶³².** The `.qppm` makes 1.00·10¹³ logical measurements and `|Y+>`
  preparations (904 per Toffoli), each one code surgery's 14 cycles at the block's 10⁻¹¹ per cycle:
  Λ 1,402.8. Its 25.6 million synthesized `|T>` states at 2·10⁻⁶ give 51.2, and its 11.08·10⁹ CCZ
  states, one per Toffoli, 1.24. The paper budgets its Toffolis, not the measurements its lookups and
  arithmetic make. Before `S-CCX-OPEN` the coset preparations' 8.87 million `UMA`s were seven-T bodies,
  62.1 million more `|T>` states (Λ +124, ×10⁵⁴): an error of our compilation that this row exposed.
- **Idle, each layer.** The program's 40 LP24 blocks at 10⁻¹¹ per 1-ms round: 0.75 over the full
  program's 21.81 days (×2.1); over the PPM program's 558.1 days 19.3, and its fresh qubits 2,082 (each
  one logical qubit, at the block rate over a block's 1,480); over the QEC program's 43,922 days, 1,518.
  No System lowering of the paper's parallel backend exists.
