# Documentation guide

[FormalRV](../README.md) · [Paper audits](../FormalRV/Audit/README.md) · [Scripts](../scripts/README.md)

Design documents state the rules of the languages, the compiler passes and the resource VM, and how each rule
is checked. Dated reports under each paper's `Resource/Reports` record what was actually run. Start with a
small example, then follow the stage that answers your question.

## Read by question

| Question | Read next |
|---|---|
| What does a program specification mean? | [Worked examples](../FormalRV/Examples/README.md), [source specifications](../FormalRV/QParamSpec/README.md) |
| How is the compiler structured? | [Compiler guide](../compiler/README.md) and the pass-chain documents below |
| What makes a resource estimate admissible? | [VM guide and syscall reference](../ftq_vm/README.md), [machine fields](../MachineSpectable.md) |
| How is the runtime of a `.prog`, `.qppm` or `.qec` stage defined? | [Resource counters and layer runtimes](../FormalRV/Resource/README.md), [hierarchical runtime](design/HIERARCHICAL_RUNTIME.md) |
| Which paper claims have been reproduced? | [Audit index](../FormalRV/Audit/README.md), then the paper's `Resource` and `Semantic` pages |
| Which further Shor estimates could we audit, and why select them? | [Literature survey and audit selection](reference/SHOR_AUDIT_LITERATURE_2026-10-17.md) |
| Where should a new component go, and how is it named? | [Code map](codemap/README.md), [conventions](reference/CONVENTIONS.md), [repository rules](../AGENTS.md) |
| Which checks run in CI, and which scripts write tracked files? | [Scripts](../scripts/README.md) |

## Folders

| Folder | Holds |
|---|---|
| [`design/`](design) | One document per language feature, compiler pass chain or VM rule (below), and `python_budget.txt`, the number of tracked Python files CI allows |
| [`reference/`](reference) | [Conventions](reference/CONVENTIONS.md), [glossary](reference/GLOSSARY.md), [architecture and dependency rules](reference/ARCHITECTURE.md), the literature survey |
| [`maintenance/`](maintenance) | Dated inventories still being worked through: the [reorganization record and open items](maintenance/REORGANIZATION_2026-10-28.md), the [duplication inventory](maintenance/DUPLICATION_INVENTORY_2026-10-10.md) with its raw lists, the [soundness audit](maintenance/SOUNDNESS_AUDIT_2026-10-10.md), the [evaluator inventory](maintenance/EVALUATOR_INVENTORY_2026-10-11.md) and the [Python-only VM rules](maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md); the [feature closure ledger](maintenance/FEATURE_CLOSURE_2026-11-01.md) and its [two-computer verification split](maintenance/CLOSURE_SPLIT_2026-11-02.md); two decision records ([Gidney2025 closure](maintenance/GIDNEY2025_CLOSURE_2026-09-30.md), [semiclassical readout](maintenance/SEMICLASSICAL_READOUT_HANDOFF_2026-10-17.md)) |
| [`codemap/`](codemap/README.md) | The code map's curated data: components, findings, path claims, known build failures, the modules outside every build target |
| [`readme-figures/`](readme-figures/README.md) | Figures of the root README: LaTeX sources, the build script and the rendered SVG and GIF |
| [`QEC_PROGRAM.pp.txt`](QEC_PROGRAM.pp.txt) | The printed `.qec` program that `scripts/emitters/print_qec_program.lean` writes |

## Design documents

| Subject | Documents |
|---|---|
| The pass chains | [`.prog` → `.qppm`](design/PROG_TO_QPPM_PASSES.md), [`.qppm` → `.qec`](design/QPPM_TO_QEC_PASSES.md), [`.qec` → `.sysprog`](design/QEC_TO_SYS_PASSES.md), [staged-compile speed](design/STAGED_COMPILE_SPEED.md) |
| Gates and measurements | [CCZ selection](design/CCZ_SELECTION_PASS.md), [Clifford frames](design/CLIFFORD_FRAME_PBC.md), [located noise](design/LOGICAL_NOISE_LOCATIONS.md), [selective measurement and joint surgery](design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md), [record-parity guards](design/RECORD_PARITY_GUARD.md) |
| Noise and logical error rates | [Stim export and simulated rates](design/STIM_LER_EXPORT.md), [why schedule-derived noise](design/SCHEDULE_NOISE_JUSTIFICATION.md) |
| Codes and surgery | [`.qec` surface](design/QEC_SURFACE_DESIGN.md), [multiple-code layout](design/MULTICODE_LAYOUT.md), [transversal gates](design/TRANSVERSAL_GATES.md), [covering blocks for a heavy logical operator](design/COVER_ACCESS_PROPOSAL.md), [cat-state measurement on high-rate blocks](design/CAT_STATE_BLOCKS_PROPOSAL.md), [cold storage and heterogeneous surgery](design/QEC_STORAGE_SURGERY_CAPABILITIES.md), [yoked cold storage](design/YOKED_COLD_STORAGE_PROPOSAL.md), [fuse-fanout and its Lean link](design/FUSE_FANOUT_LEAN_LINK.md), [canonical lifted-product codes and thickened hypergraph surgery](design/CANONICAL_LP_SURGERY.md) |
| System calls and machines | [system layer](design/SYSTEM_LAYER_DESIGN.md), [system-model assumptions](design/SYSTEM_MODEL_ASSUMPTIONS.md), [generated contracts](design/SYSPROG_GENERATED_CONTRACTS.md), [maintenance interface](design/SYSPROG_MAINTENANCE_INTERFACE.md), [streamed decode](design/STREAMED_DECODE.md), [declared trip clocks](design/DECLARED_TRIP_CLOCKS.md), [hierarchical runtime](design/HIERARCHICAL_RUNTIME.md) |
| Resource VM rules | [summary caches that change no verdict, statuses and exit codes](design/VM_NEUTRAL_CACHE.md), [record readiness](design/VM_RECORD_READINESS.md), [source record order](design/VM_SOURCE_RECORD_ORDER.md), [step-loop trip placement](design/VM_STEP_TRIP_PLACEMENT.md), [peak staircase](design/VM_PEAK_STAIRCASE.md), [per-instance footprints](design/VM_PER_INSTANCE_FOOTPRINTS.md), [reuse by translation](design/VM_REUSE_BY_TRANSLATION.md), [abstract table argument](design/VM_ABSTRACT_TABLE_ARGUMENT.md), [bounded table trips](design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md), [cross-trip identity](design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md), [GE2021 refinements](design/VM_GE2021_REFINEMENTS.md) |
| Opt-in VM rules, each selected by its syntax or option | [frame table, factory supply and idle cadence](design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md), [per-trip idle windows](design/VM_IDLE_TRIPS_DRAFT.md), [expected time of a reactive run](design/VM_REACTIVE_EXPECTED_TIME.md), [a program's round of a block as its maintenance round](design/VM_MERGE_MAINTENANCE_PROPOSAL.md), [case over records](design/VM_RECORD_CASE_DRAFT.md), [one check basis](design/VM_ONE_BASIS_DRAFT.md), [set-bit certificates of bounded tables](design/VM_TABLE_CERT_DRAFT.md), [premises priced at the paper's claim](design/PREMISE_LAYER.md) |
| Checking VM and compiler changes | [performance changes](design/VM_COMPILER_PERFORMANCE.md) with its [benchmark receipt](design/VM_COMPILER_BENCHMARK_2026_10_13.json), [differential campaign](design/VM_DIFFERENTIAL_CAMPAIGN.md) |
| Artifacts and tooling | [program stage folders and machine points](design/PROGRAM_STAGE_FOLDERS.md), [symbolic arithmetic](design/SYMBOLIC_ARITHMETIC_PLAN.md), [Python to OCaml](design/PYTHON_TO_OCAML_MIGRATION.md) (`python_budget.txt` is its ratchet), [full-program compilation](design/PAPER_PIPELINE_CONTINUATION.md) |
| Gidney 2025 | [phase-up parity](design/GIDNEY2025_PHASEUP_PARITY.md), [S2 repair](design/GIDNEY2025_S2_REPAIR.md) |

A design document records a rule and how it is checked; it does not establish that every paper artifact is
covered. Read its status together with the current code and the paper's recorded run.

## Locate an implementation

From the repository root:

```sh
python3 scripts/codemap/codemap.py where "decoder readiness"
python3 scripts/codemap/codemap.py area FormalRV/Compile
python3 scripts/codemap/codemap.py search "CCZ"
```

[areas.json](codemap/areas.json) records component purposes and entry points;
[owners.json](codemap/owners.json) records active work. Follow the
[code-map rules](codemap/README.md) before editing or relocating components.
