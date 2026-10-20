# Gidney2025: layer runtimes as longest paths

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
| `.prog` | 13,471,868,200,000 | 3.742 | `Gidney2025.prog.json` |
| `.qppm` | 152,019,319,386,000 | 42.228 | `Gidney2025.qppm.json` |
| `.qec` (cold storage) | 111,177,031,349,000 | 30.883 | `Gidney2025.qec.json` |
| System `D_sys` (strict VM) | 609,553,334,398,122 | 169.320 | `Gidney2025.system.json` |

The per-prime tables `Pmod` and `Pm1` are reserved both ways at every layer. The System row is the written program deadline the compiler derives for the cold-storage QEC program (`derive-contracts`), validated by the VM in strict mode (`--require-specs`); the listing, its machine input and the verdict are in [`../Inputs/Strict_q1054k_shares/`](../Inputs/Strict_q1054k_shares/README.md), with the per-block maintenance shares it assumes (routing 8,000 qubits/µs, classical data 20,000 bits/µs).

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. The earlier figures, 50.001 h and 61.302 h, ordered every unit's first record write after every earlier record access. Two defects were fixed with the change. The 14 adder calls the PPM stage places by a shift were moved by the shift in qubits rather than in wires, so they landed on other qubits; with per-record marks they would give 30.886 h, not 42.228 h. At the QEC stage, the frame updates of `gLoop1` and `gLoop3Step` sit in a fan-out loop after the run that decodes the bands they read, and those reads were dropped; they now wait for the decode.
