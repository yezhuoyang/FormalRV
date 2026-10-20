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
