# FormalRV/Compile: Lean proofs about the compilers

This folder holds the Lean side of compiler verification for two steps of the language stack:
`.qppm` (QParamPPM) to `.qec` (QParamQEC), and `.qec` to `.sysprog` (QParamSys). It contains two
generations of proofs. Counts, components and import graphs come from the code map:

```sh
python scripts/codemap/codemap.py area FormalRV/Compile
python scripts/codemap/codemap.py module FormalRV/Compile/<File>.lean
```

At the time of writing, `area` reports 948 Lean modules: 826 flat files in this directory,
106 in `Passes/` and 16 in `SysPasses/`. 54 of the `Passes/` modules are in the default build
(`FormalRV.lean`); no `SysPasses/` module is imported by `FormalRV.lean` or by any
`FormalRV/Targets/*.lean` aggregator. Re-run `area` rather than trusting these numbers.
[docs/codemap/README.md](../../docs/codemap/README.md) explains the code map.

## Current generation: verified pass chains

| Folder | Step | OCaml twin | Design |
| --- | --- | --- | --- |
| [Passes/](Passes/README.md) | `.qppm` -> `.qec` | `compiler/lib/lower_*.ml` | [QPPM_TO_QEC_PASSES.md](../../docs/design/QPPM_TO_QEC_PASSES.md) |
| `SysPasses/` | `.qec` -> `.sysprog` (staged) | `compiler/lib/sysc_*.ml` | [QEC_TO_SYS_PASSES.md](../../docs/design/QEC_TO_SYS_PASSES.md) |

- `Passes/` is the rulebook and soundness proof for the staged lowering (hygiene, desugar,
  select, the optional readout and fuse passes, layout as resolve plus allocate, translation
  validation and the allocation ledger). The headline theorem is `EndToEnd.compile_sound`;
  [Passes/README.md](Passes/README.md) describes it and its certified form.
- `SysPasses/` proves the checkers of the staged `.qec` -> `.sysprog` compiler sound
  (syscalls, scheduling order, capacity, layout, records, spans, the certificate tree).
  `compiler/lib/sysc_lean.ml` emits Lean terms that import it. It has no README yet; the
  module headers name the OCaml file each module mirrors.

New pass proofs go to `Passes/` or `SysPasses/`. Do not add new flat files to this directory.

## Older generation: flat files

The flat `*.lean` files validate individual artifacts produced by the older back ends:
R1 (`compiler/lib/rules1.ml`, `.qppm` -> `.qec`) and R2 (`compiler/lib/rules2.ml`,
`.qec` -> `.sysprog`). They check one emitted file, or the plan exported by
`compiler/lib/lowering_plan_export.ml`, against its source; they do not prove the compiler
correct for all inputs. Several families are still core and are imported by `Passes/`,
other library code or OCaml emitters:

- `Artifact*`: the total reader and renderer for emitted `.qppm`/`.qec` text, and the
  commands that embed artifact text as Lean data. New code that parses emitted artifacts
  belongs with them.
- `Native*`: validation of the plan exported by the R1 lowering walk and its call-graph
  resource composition. `scripts/CheckQecPlan.ps1` runs this endpoint.
- `Code*`: the QEC `code` declaration as signed Paulis, GF(2) rank certificates and exact
  encoders.
- `Pauli*` (with `Addressed*`): matrix semantics of addressed multi-block Pauli products.

The code map also marks the stabilizer-code, magic and observation foundations (`Signed*`,
`Selected*`, `Rotation*`, `Surgery*`) as core. It marks the other flat components as active,
legacy or unknown. Many are active
(for example calls and relocation, resource windows, loop records, recursion admission and
syndrome extraction). The legacy ones include the scoped lowering mirror (`Scoped*`), the record
compiler (`Record*`), the whole-file certificate endpoints and the R2 system certificates
(`System*`). Check the component status before reusing or deleting a file. Do not delete by
filename alone.

## Planned subfolder layout

[docs/codemap/moves/COMPILE.md](../../docs/codemap/moves/COMPILE.md) assigns the flat files to
subject folders that form dependency layers; `docs/codemap/moves/compile.tsv` is the exact
old-to-new path list. The move is designed but not applied. It needs a build slot; see
phase 5 of [REPO_CLEANUP_PLAN_2026-10-02.md](../../docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md).
`Passes/` and `SysPasses/` keep their places.

## Documents in this folder

These describe the older R1/R2 validation work (the M5 resource-verification milestone).

- [COMPLETION_PLAN.md](COMPLETION_PLAN.md): the M5 roadmap with acceptance gates D1-D5.
- [PASS_ARCHITECTURE.md](PASS_ARCHITECTURE.md): the R1 pass interfaces and the OCaml/Lean
  boundaries between them.
- [VERIFIED_WORKFLOW.md](VERIFIED_WORKFLOW.md): the public `scripts/CheckQecPlan.ps1` workflow
  and its trust boundary.
- [D5_RELEASE.md](D5_RELEASE.md): the D5 release record over
  `FormalRV/Examples/CORPUS_MANIFEST.tsv`.
- [SOURCE_COVERAGE.md](SOURCE_COVERAGE.md): D1 ledger of the `.qppm` constructors and the checks
  each needs.
- [LOCAL_PROTOCOL_CONTRACTS.md](LOCAL_PROTOCOL_CONTRACTS.md): D2 local QEC protocol contracts.
- [ROTATION_CONTRACT.md](ROTATION_CONTRACT.md): the exact symbolic rotation contract shared by
  QPPM and QEC.
- [RESOURCE_CONTRACT.md](RESOURCE_CONTRACT.md): the R2 lowering and virtual-machine resource
  contract.
- [SERVICE_PORT_DESIGN.md](SERVICE_PORT_DESIGN.md): shared factory and decoder service ports.
- [CANONICAL_CONTRACT_CHECKPOINT.md](CANONICAL_CONTRACT_CHECKPOINT.md): canonical service
  contracts for factories, linked from the service-port design.
- [ARTIFACT_CERTIFICATES.md](ARTIFACT_CERTIFICATES.md): checked association of raw artifact
  files with their certificates.

Per-step checkpoints, superseded plan archives, the review handoff, the 2026-09-19 progress
audit and the proof-pruning record are in [docs/history/compile/](../../docs/history/compile/).
They may describe retired APIs.
