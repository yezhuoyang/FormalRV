# Audit/Resource: machine inputs and physical components shared by the audits

[FormalRV](../../../README.md) · [Paper audits](../README.md) · [Shared semantic rules](../Semantic/README.md)

This folder holds resource inputs that more than one audit or tool reads: paper architecture profiles, physical
components (one code block's extraction on a declared machine) and the explicit code constructions of the Cain–Xu
codes. It holds no paper's result: each paper's resource findings and its System-level verdict are in that
paper's own `Resource/` folder, reached from the [audit index](../README.md).

| Path | What it holds |
|---|---|
| [`PaperInputs/`](PaperInputs/README.md) | The catalog: the architecture each paper point preserves and why its machine inputs must be explicit; [`profiles.json`](PaperInputs/profiles.json) (source-backed roles and parameters, not machine certificates) and [`readiness.json`](PaperInputs/readiness.json) |
| [`PaperInputs/components/`](PaperInputs/components/README.md) | Extraction components on declared machines: GE2021's distance-27 surface block, Gidney2025's distance-25 hot block, Cain–Xu's distance-7 surface block, each with `.qec`, `.machine`, `.sysspec` and the scheduled `.sysprog` |
| [`PaperInputs/components/CainXu2026Codes/`](PaperInputs/components/CainXu2026Codes/README.md) | The LP24 and BB18 code constructions and their logical representatives, read by the CainXu2026 audit and its two fixed studies |
| [`PaperInputs/GE2021/`](PaperInputs/GE2021/README.md) | Dated investigations of GE2021's preparation, capacity and execution inputs |

Resource evidence has three scales, and only the last is a whole-program result:

| Scale | Example | What it can establish |
|---|---|---|
| Logical program | Counts of lookup and addition calls | Source-level operation budgets |
| Physical component | One LP24 extraction round | The component's cost on a declared machine |
| Full listing | Every scheduled call plus resident data and maintenance | A whole-program resource verdict, if the VM admits it |

A passing component cannot be multiplied into a full-paper result: caller overlap, storage, ancilla lifetimes,
factory supply and background maintenance change the peak demand.

## Readers and checks

The resource VM's cases read these inputs (`ftq_vm/ocaml/test/cases/{paper_surface_components,resource_paper_scale,scalable_resources,surface25_repetition,surface25_source_normalization,cainxu_code_blocks}.cases`),
and so do the reproduction scripts of [CainXu2026](../CainXu2026/README.md),
[CainXuFixedFixCode](../CainXuFixedFixCode/README.md) and [CainXuFixedSmallerCode](../CainXuFixedSmallerCode/README.md).
From the repository root:

```
dune runtest --root ftq_vm/ocaml
```
