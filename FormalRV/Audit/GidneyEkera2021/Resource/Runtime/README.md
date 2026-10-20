# GE2021: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file and the written bound in ns.

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . <report>.json <certificate>
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker. `--hrs generate` and `--hrs check` run the two halves separately; `--hrs settle` compares a bound written after a check with the checked runtime.

| Stage | Bound (ns) | Hours | Report |
|---|---:|---:|---|
| `.prog` | 17,936,222,975,500 | 4.982 | `GE2021.prog.json` |
| `.qppm` | 57,748,659,299,921,000 | 16,041.3 | `GE2021.qppm.json` |
| `.qec` | 94,178,989,472,000 | 26.161 | `GE2021.qec.json` |
| System `D_sys` | 1,229,886,185,045,626 | 341.635 | `GE2021.system.json` (VM, `--require-specs`) |

The PPM program writes every table bit of a lookup with its own joint measurement on the lookup's control, and every table bit is reserved as taken; the QEC lowering fuses those fanouts.

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. The earlier figures, 16,094.8 h and 26.478 h, ordered every unit's first record write after every earlier record access. The PPM figure is now within 1.6 h of the program's dependencies without any cross-unit record wait (16,039.7 h, a diagnostic run that is not a bound).
