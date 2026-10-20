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

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report; `--hrs settle` compares a bound written by hand. `--hrs generate` and `--hrs check` run the two halves separately (a check reuses the plan cached beside the certificate). `--hrs busy <certificate>.plan` gives each program wire's busy time, which explains what a row waits for. The installed reports were made by binaries built from clean archives of commits `2da6c34c` and `b36c4753` (Cain–Xu's QEC stage) and settled at `d7bffb90`, whose `.runtime` files carry the planning lines the tool held before.

The stages are the installed per-window programs at `Resource/System/Full/CainXu2026.paper_point.inputs`.

| Stage | Bound (ns) | Days | Report |
|---|---:|---:|---|
| `.prog` | 1,884,588,680,000,000 | 21.812 | `CainXu2026.prog.json` (11,078,678,128 Toffolis) |
| `.qppm` | 48,961,213,035,000,000 | 566.68 | `CainXu2026.qppm.json` |
| `.qec` | 3,723,451,244,693,000,000 | 43,095.5 | `CainXu2026.qec.json` |
| System `D_sys` | not established | | `CainXu2026.system.json`: no System lowering of the paper's parallel backend |

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. Under the earlier rule, which ordered every unit's first record write after every earlier record access, the PPM and QEC bounds were 28,343,811,539,774,000,000 ns (328,053 days) and 3,806,817,865,258,000,000 ns (44,060 days).

## Why each row is what it is

- **Program, 21.81 days.** 11,078,678,128 Toffolis at 40 ms take 5,129 days of Toffoli time; the dependencies allow 235 of them in flight on average. The paper's 97 days include repetitions, so no ratio to it is formed.
- **PPM, ×26.** Table-controlled writes and fanouts, free in the program, become joint measurements. Each of a lookup's 1,024 table-write rows measures every target bit against the row's flag, and the rows share the target register. These are the program's own dependencies: with every wait between units on a classical record removed (a diagnostic run, not a bound), the PPM program's longest path is 554.33 days, 2.2% below the bound. The planner walks each row as a unit, and the rows of every window's lookup as one shared call. A row's outcomes are named as two runs of consecutive indices, each taken as one record, which keeps the plan at 6 GB.
- **QEC, ×76.** The lowering keeps the program's logical qubits in 44 LP24 data blocks, and a block takes part in one surgery at a time. `--hrs busy` sums each block's busy time through the whole program: 34,085 days in all, 0.79 times the longest path. So on average fewer than one block is busy at any moment of the critical path, where the program layer keeps 235 Toffolis in flight. The busiest block alone works 8,879 days. Even all the blocks' work end to end would fill only 79% of the path, so at least a fifth of it is work on no data block (decoding, magic-state production, operations on logical ancillas). The same diagnostic gives 312 busy blocks on average for GE2021's 9,492 and 5.8 for Gidney2025's 607.
- **System.** No System lowering of the paper's parallel backend exists. The historical serial LP24 listing, 3,169 years per attempt ([`../System/README.md`](../System/README.md)), follows the same account as the rows above:
  - one Toffoli step takes 3.4976 s on that construction, 87 times the 40 ms the program row assumes;
  - the listing performs one step at a time, where the program's dependencies allow 235 on average;
  - its 2.86·10^10 step durations are 2.6 times the program's Toffolis, the remainder being the rest of its serial work ([the gap guide](../README.md));
  - 21.81 days × 87 × 235 × 2.6 ≈ 3,169 years.

## Cost of the runs

Planning the program stage takes about 1.7 hours: each of the 418 windows of a multiply-add has its own address zone, so its lookup is a separate 2.1-million-event unit. The plan is cached beside the certificate (`<certificate>.plan`), so a check or a restart does not plan again.

| Stage | Planning | One walk | Peak memory |
|---|---:|---:|---:|
| `.prog` | 1.7 h | 5 to 8 min | 7.4 GB |
| `.qppm` | 22 min | about 40 min | 11.8 GB |
| `.qec` | 23 min | about 31 min (2.1 billion unit applications) | 13.9 GB |

The QEC stage names 2.1 million host-input cells that no unit writes, and 37,030 bands that no unit reads across units. They order nothing and are dropped before the walk (commit `b36c4753`); with them, a walk took about 39 hours.
