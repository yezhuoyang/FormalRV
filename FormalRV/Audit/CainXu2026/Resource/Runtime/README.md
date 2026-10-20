# CainXu2026: layer runtimes as longest paths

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

The stages are the installed per-window programs at `Resource/System/Full/CainXu2026.paper_point.inputs`.

| Stage | Bound (ns) | Days | Report |
|---|---:|---:|---|
| `.prog` | 1,884,588,680,000,000 | 21.812 | `CainXu2026.prog.json` (11,078,678,128 Toffolis) |
| `.qppm` | not established | | `CainXu2026.qppm.json`: the lookup's table-write loop is split into one unit per iteration |
| `.qec` | not established | | `CainXu2026.qec.json`: planning did not finish (10,380 cpu-s, 10.45 GB) |
| System `D_sys` | not established | | `CainXu2026.system.json`: no System lowering of the paper's parallel backend |

Planning the program stage takes about 1.9 hours (each of the 418 windows of a multiply-add has its own address zone, so its lookup is a separate 2.1-million-event unit); the plan is cached beside the certificate (`<certificate>.plan`), so a check or a restart does not plan again.
