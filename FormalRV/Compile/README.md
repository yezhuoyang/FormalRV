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
  resource composition. `scripts/drivers/CheckQecPlan.ps1` runs this endpoint.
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

## Subfolders

The former flat files sit in subject folders that form dependency layers (moved on 2026-10-04 in `ef3b6dd0`; design: [docs/codemap/moves/COMPILE.md](../../docs/codemap/moves/COMPILE.md)). A folder imports only folders listed above it, never one below. `Passes/` and `SysPasses/` are unchanged. Do not add files at this directory's top level; `python scripts/codemap/codemap.py where "<what you are writing>"` names the folder.

| Folder | What it holds |
|---|---|
| `Validation/` | Translation validation of one emitted R1 measurement (lattice-surgery) block, plus the four-namespace call-frame algebra that validation is stated over.. |
| `Index/` | Natural-number index normal forms, lexical scope invariance, sum bounds and scalar-environment agreement.. |
| `Code/` | Signed and addressed Pauli matrices and the stabilizer code declaration: interpretation, GF(2) rank certificates, exact encoder isometry and completeness.. |
| `Execution/` | Source and target execution semantics and their matching: every *Execution file, simulation laws, encoded/checked execution, guarded, dynamic and parametric replay.. |
| `Artifact/` | Total reader and renderer for emitted .qppm/.qec text and the commands that embed artifact text as Lean data.. |
| `System/Protocol/` | R2 (.sysprog) protocol-block certificates and the primitives they use: surgery and extraction blocks, check and controlled primitives, key addressing, tensor embedding/permutation, magic delivery ports, the merged-surgery declaration.. |
| `Preparation/` | Ideal Kraus models of T/Y/CCZ magic-state preparation and delivery: states, trace, positivity, delivery layout.. |
| `CodeBlock/` | Certified code blocks: block tensor encoders, matrix encoders, logical encoder search and completeness from rank.. |
| `Register/` | Quantum register layouts and observation charts: block registers, inventory layouts, logical subsystems, partial and disjoint layouts, cursor-derived registers, wire observation, signed resource charts and delivery, encoded resets.. |
| `Lowering/Resources/` | Resource windows and bounds: reservation traversal, loop pitch suprema, resource frames and relocation, the certified symbolic bound walk.. |
| `Source/` | Source side (.qppm): scope, call fuel, index translation, renaming/normalization and compositional source derivations.. |
| `Lowering/Records/` | Exported record ledger: newest-writer histories, record families, symbolic last-writer lookup, affine loop summaries, port history, call-argument substitution in exported indices.. |
| `Target/` | Target side (.qec) compositional decoding: target fuel, composition, continuation, derivation producers, sparse replay with reservation gaps.. |
| `FileCertificate/` | Whole-file quantum certificates: file structure, coverage, probability, fuel independence, decoded-artifact endpoints, cursor replay over a file.. |
| `Injection/` | Consumption of magic states: exact channel equations for T/Y injection and quarter rotations with external records, and the selected-data instruments built on them.. |
| `Lowering/Walk/` | Lean reference of the R1 lowering walk with a threaded compiler context: factors, local sequences, guards, hierarchical bodies, parameter choices, source write effects, loop entry and binder contexts.. |
| `Lowering/Calls/` | QEC calling convention above the walk: call return and binder substitution, local operands, framed operand normalization, public and declaration calls.. |
| `Lowering/Loops/` | Loop body lowering: body slots and re-entry, compiled loop iterations and exits, loop record/port histories, port barriers, loop reservation and declaration ceilings.. |
| `Lowering/Scoped/` | Scope-aware mirror of the lowering walk with origin-tagged records and ports: every Scoped*/Placed* file plus the recursive record histories and relocated surgery they depend on.. |
| `SyntaxComparison/` | Finite structural comparison of a lowering result against emitted .qec body syntax: per-construct matchers, replay equivalence, target body production and shape inversion.. |
| `Lowering/RecordCompiler/` | Compositional record-compiler receipts on top of the scoped mirror: record contexts, receipt composition for loops, choices, counter and descending loops, call entry and callee-body construction.. |
| `Admission/` | Lean twins of the per-concern OCaml admission checks named in emitted certificates: .qec scope, families and capacities, the recursion contract (ranked calls, resource envelope, reported multiplicity), source passes.. |
| `Extraction/` | Syndrome extraction and maintenance: direct, scheduled, signed and contracted extraction, storage bands, measurement counts, decoder resources, explicit maintenance checks.. |
| `System/Physical/` | R2 physical execution certificates: native-address frame execution, guard assembly, physical instruments and channels, preparation plans, encoder Clifford words, decode scope. |
| `NativePlan/` | Validation of the plan exported by the actual OCaml lowering walk and its call-graph resource composition; the authoritative R1 endpoint.. |

## Documents in this folder

These describe the older R1/R2 validation work (the M5 resource-verification milestone).

- [COMPLETION_PLAN.md](COMPLETION_PLAN.md): the M5 roadmap with acceptance gates D1-D5.
- [PASS_ARCHITECTURE.md](PASS_ARCHITECTURE.md): the R1 pass interfaces and the OCaml/Lean
  boundaries between them.
- [VERIFIED_WORKFLOW.md](VERIFIED_WORKFLOW.md): the public `scripts/drivers/CheckQecPlan.ps1` workflow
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
- [CANONICAL_CONTRACT_CHECKPOINT.md](../../docs/history/compile/CANONICAL_CONTRACT_CHECKPOINT.md): canonical service
  contracts for factories, linked from the service-port design.
- [ARTIFACT_CERTIFICATES.md](ARTIFACT_CERTIFICATES.md): checked association of raw artifact
  files with their certificates.

Per-step checkpoints, superseded plan archives, the review handoff, the 2026-09-19 progress
audit and the proof-pruning record are in [docs/history/compile/](../../docs/history/compile/).
They may describe retired APIs.
