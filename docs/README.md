# Repository documentation

This is the index of `docs/`. For where code lives, ask the code map first
([docs/codemap/README.md](codemap/README.md); shell: `python scripts/codemap/codemap.py area <dir>`,
`module <path>`, `where "<words>"`, `stats`). Agent rules are in [AGENTS.md](../AGENTS.md). The machine
specification is [MachineSpectable.md](../MachineSpectable.md). Paper programs and their proofs are
indexed in [FormalRV/Audit/README.md](../FormalRV/Audit/README.md). Retired lanes are listed in
[archive/README.md](../archive/README.md).

Each document keeps its own date and scope. A status below is the one the document states about
itself. No design document marks itself as superseded as a whole; where a part is marked
superseded, the entry says so.

## Design (`docs/design`)

One document per compiler stage or language feature. The three `*_PASSES.md` documents describe the
stage-by-stage compilers of the language stack `.prog` -> `.qppm` -> `.qec` -> `.sysprog`.

| Document | What it covers | Status stated in the document |
|---|---|---|
| [PROG_TO_QPPM_PASSES.md](design/PROG_TO_QPPM_PASSES.md) | `.prog` -> `.qppm` as a chain of verified passes (`qppmc progc`, `compiler/lib/{prog,progc,ppmc,ctrl_elim}.ml`) | 2026-10-02: the OCaml pass chain is the production compiler; Lean rules of P3-P6 and the allocation theorem proved |
| [QPPM_TO_QEC_PASSES.md](design/QPPM_TO_QEC_PASSES.md) | `.qppm` -> `.qec` as a chain of verified passes (`Rules1`); Lean rulebook `FormalRV/Compile/Passes/` | Adopted 2026-09-26; §8 stage split approved 2026-09-28 |
| [QEC_TO_SYS_PASSES.md](design/QEC_TO_SYS_PASSES.md) | `.qec` -> `.sysprog` staged compiler (`compiler/lib/sysc_*.ml`, `qec_sys_staged`); Lean rulebook `FormalRV/Compile/SysPasses/` | Adopted 2026-09-28 |
| [PROGRAM_STAGE_FOLDERS.md](design/PROGRAM_STAGE_FOLDERS.md) | A program stage as a folder: header, one file per gadget and spec, `main`, and the `sources` build list | Owner decision 2026-10-01 |
| [CCZ_SELECTION_PASS.md](design/CCZ_SELECTION_PASS.md) | Selection rule `S-CCZ`: one `\|CCZ>` state per Toffoli in the `.prog` -> `.qppm` front end | Plan (2026-10-02); not implemented |
| [CLIFFORD_FRAME_PBC.md](design/CLIFFORD_FRAME_PBC.md) | Pauli-based computation at `.qppm`: a Clifford-frame pass and frame-parameterized gadgets | Owner decision 2026-09-29 to implement both |
| [DECLARED_TRIP_CLOCKS.md](design/DECLARED_TRIP_CLOCKS.md) | Declared trip clocks, listing tables and synthesized rotations in `.sysprog`; loops summed symbolically, never unrolled | Owner decisions 2026-09-28; replaces the loop-peeling design of rotation synthesis |
| [STREAMED_DECODE.md](design/STREAMED_DECODE.md) | Streamed decoding and a reaction time derived from syndrome volume, in R2 and the VM | Installed 2026-09-29 in `compiler/lib` and `ftq_vm/ocaml` |
| [RECORD_PARITY_GUARD.md](design/RECORD_PARITY_GUARD.md) | The record-parity guard (`when ⊕ ...`) and its adoption in Lean, compiler and VM | Lean infrastructure installed 2026-09-29; its 2026-09-26 status section is marked superseded |
| [SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md](design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md) | Record-selected Pauli factors and joint surgery as general, opt-in compiler passes | Approved and implemented 2026-09-28; its earlier timing figures are marked superseded |
| [LOGICAL_NOISE_LOCATIONS.md](design/LOGICAL_NOISE_LOCATIONS.md) | Logical noise charged by spacetime location instead of per PPM instruction | Proposal with the mathematics proved (2026-09-29) |
| [MULTICODE_LAYOUT.md](design/MULTICODE_LAYOUT.md) | Fixed multiple-code compilation from PPM through the `--layout FILE` setting | Implemented 2026-09-20 in the OCaml compiler |
| [YOKED_COLD_STORAGE_PROPOSAL.md](design/YOKED_COLD_STORAGE_PROPOSAL.md) | Yoked cold storage for Gidney2025: what the languages cannot express, and extensions P1-P4 | Approved 2026-10-02; implementation staged |
| [VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md](design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md) | Upper-bound trip counts over bounded lookup tables in `resource_vm` | Proposal awaiting the owner's decision (2026-10-02); not implemented. A 2026-10-03 addendum records two further owner-approved VM changes |
| [QEC_STORAGE_SURGERY_CAPABILITIES.md](design/QEC_STORAGE_SURGERY_CAPABILITIES.md) | Capability audit: cold storage and heterogeneous surgery in executable `.qec` | Reviewed 2026-09-20; one earlier result file it cites is marked superseded |
| [PAPER_PIPELINE_CONTINUATION.md](design/PAPER_PIPELINE_CONTINUATION.md) | Full-program compilation of the three papers through `prepare_qec` and `qec_sys` | Checkpoint 2026-09-24; full-paper resource admissions 0/3 at that date |
| [SYMBOLIC_ARITHMETIC_PLAN.md](design/SYMBOLIC_ARITHMETIC_PLAN.md) | One verified normal form for parameter expressions | Plan (2026-09-21), with a later work log |
| [QEC_SURFACE_DESIGN.md](design/QEC_SURFACE_DESIGN.md) | Design of the `.qec` source language, from six worked examples | Dated 2026-08-22 |
| [SYSTEM_LAYER_DESIGN.md](design/SYSTEM_LAYER_DESIGN.md) | The system-level IR and the fault-tolerant VM: what they are and how they work | No status line; `QEC_TO_SYS_PASSES.md` calls it historical and says its opcode table predates the current `.sysprog` dialect |
| [SYSTEM_MODEL_ASSUMPTIONS.md](design/SYSTEM_MODEL_ASSUMPTIONS.md) | System-layer resource model: claims, evidence and assumptions | No status line |

The code map marks the last six documents in this table, from `QEC_STORAGE_SURGERY_CAPABILITIES.md`
on, as legacy (`docs/codemap/areas.json`, area "Design docs, older or historical").

## Maintenance (`docs/maintenance`)

| Document | What it covers |
|---|---|
| [REPO_CLEANUP_PLAN_2026-10-02.md](maintenance/REPO_CLEANUP_PLAN_2026-10-02.md) | Repository cleanup and restructuring plan; approved 2026-10-02, in execution |
| [BROKEN_MODULES_2026-10-03.md](maintenance/BROKEN_MODULES_2026-10-03.md) | Modules that failed in a build target: which were fixed and which were retired to `archive/broken_2026_10_03` |
| [PROG_TO_QPPM_HANDOFF_2026-10-02.md](maintenance/PROG_TO_QPPM_HANDOFF_2026-10-02.md) | Handoff prompt: formalize the `.prog` -> `.qppm` compilation |
| [QEC_TO_SYS_FORMALIZATION_HANDOFF_2026-10-02.md](maintenance/QEC_TO_SYS_FORMALIZATION_HANDOFF_2026-10-02.md) | Handoff prompt: formalize the `.qec` -> `.sysprog` compilation |
| [GIDNEY2025_COMPILE_HANDOFF_2026-10-01.md](maintenance/GIDNEY2025_COMPILE_HANDOFF_2026-10-01.md) | Handoff for compiling Gidney2025 through `.qppm`, `.qec` and `.sysprog` |
| [GIDNEY2025_CLOSURE_2026-09-30.md](maintenance/GIDNEY2025_CLOSURE_2026-09-30.md) | Gidney2025 source-layer closure: what is proved, what it assumes, how to undo the install, what stays open |
| [CONSOLIDATION_2026-09-29.md](maintenance/CONSOLIDATION_2026-09-29.md) | GE2021 consolidation: what was installed, how to undo it, which figures stand, what remains open |
| [CLEANUP_2026-09-19.md](maintenance/CLEANUP_2026-09-19.md) | Root cleanup of 2026-09-19: run artifacts deleted, documents moved under `docs/` |
| [TECHNICAL_DEBT.md](maintenance/TECHNICAL_DEBT.md) | Technical-debt ledger from 2026-07-24/25. Describes the older architecture (see below) |

## Reference (`docs/reference`)

| Document | What it covers |
|---|---|
| [ARCHITECTURE.md](reference/ARCHITECTURE.md) | Layer diagram and dependency rules, dated 2026-07-24 |
| [API_INDEX.md](reference/API_INDEX.md) | About 20 headline declarations to search first, keyed to `claims.yaml` |
| [GLOSSARY.md](reference/GLOSSARY.md) | Controlled naming vocabulary (paper keys, circuit-twin axis, status terms, prefixes) |

**These three files and `maintenance/TECHNICAL_DEBT.md` describe the older architecture.** None of
them mentions `.qppm`, `.qec`, `.sysprog`, the `Passes` rulebooks or `Descent`. They cite paths that
no longer exist, among them `FormalRV/Audit/HEADLINES.lean`, `FormalRV/Shor/Main.lean`, a
`ShorLanguage` layer, a `Public/` layer and the `.audit_digest.md` files. The code map marks the
three reference files as legacy. `ARCHITECTURE.md`, `API_INDEX.md` and `TECHNICAL_DEBT.md` stay in
place because CI runs `scripts/checks/check_layering.py`, `scripts/checks/check_closure.py` and
`scripts/checks/check_claims.py` (`.github/workflows/lean_action_ci.yml`), and those scripts cite them.
`GLOSSARY.md` is linked from many folder READMEs under `FormalRV/`. For the current layout, use the
code map and the design documents above.

## History (`docs/history/refactoring`)

Plans and session prompts from July and August 2026. They describe the tree as it was then.

| Document | What it covers |
|---|---|
| [REFACTOR_PLAN_SPEC_DRIVEN.md](history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md) | Spec-driven refactoring plan v3 (2026-07-24); supersedes v2. Cited by `claims.yaml` and the three CI check scripts |
| [REFACTOR_PLAN_LOWER_LAYERS.md](history/refactoring/REFACTOR_PLAN_LOWER_LAYERS.md) | Plan for parametric PPM, QEC and system source files with bundled proofs (2026-08-21); not implemented |
| [SYNTAX_PROPOSAL_2026-08-15.md](history/refactoring/SYNTAX_PROPOSAL_2026-08-15.md) | Proposal to declare register structure in syntax; parts of §3 and §5 marked refuted on 2026-08-16 |
| [HANDOFF_2026-08-15b.md](history/refactoring/HANDOFF_2026-08-15b.md) | Session handoff: state of `lake build Exercise` on 2026-08-15 |
| [EXERCISE_CONSOLIDATION_PLAN_2026-08-17.md](history/refactoring/EXERCISE_CONSOLIDATION_PLAN_2026-08-17.md) | Plan to close the five Exercises and use the language design in their programs |
| [PROMPT_QEC_LANGUAGE.md](history/refactoring/PROMPT_QEC_LANGUAGE.md) | Session prompt: consolidate `QParamQEC` and compile every `PPM/Examples` artifact to `.qec` |
| [PROMPT_QPARAMPPM_FRESH_SESSION.md](history/refactoring/PROMPT_QPARAMPPM_FRESH_SESSION.md) | Session prompt (2026-08-24): close the `.qppm` Examples and build the PPM semantics |
| [PPM_TO_SURGERY.md](history/refactoring/PPM_TO_SURGERY.md) | Compiling an arbitrary PPM to merge and split: the pipeline and what was implemented |

## History (`docs/history/compile`)

[docs/history/compile](history/compile) holds the dated checkpoints, completion plans, audits and
review handoffs of the Lean compiler in `FormalRV/Compile`, from 2026-09-07 to 2026-09-19.
`FormalRV/Compile/README.md` notes that they may describe retired APIs. The current plan is
[FormalRV/Compile/COMPLETION_PLAN.md](../FormalRV/Compile/COMPLETION_PLAN.md).

## Code map (`docs/codemap`)

| Document | What it covers |
|---|---|
| [README.md](codemap/README.md) | How to query the code map (MCP server `formalrv-codemap` or `scripts/codemap/codemap.py`) and how to keep it current |
| [moves/COMPILE.md](codemap/moves/COMPILE.md) | Planned move of `FormalRV/Compile` into subject folders; designed, not applied |

The curated data files are `areas.json` (components and their purpose), `findings.json` (legacy,
duplicate and delete candidates with verdicts), `owners.json` (paths claimed by live sessions),
`known_failures.tsv` (modules failing in the last full build) and `moves/compile.tsv` (the exact
old-to-new path list for `moves/COMPILE.md`).

## Generated program listings (`docs/`)

- [GE2021_PROGRAM.md](GE2021_PROGRAM.md): BNF of the Lean `Circ` AST and the printed GE2021 program
  `FormalRV.Shor.Program.GE2021Paper.ge2021FullShor`. It describes that Lean object, not the authored
  `FormalRV/Audit/GidneyEkera2021/GE2021.prog` stage folder. The module
  `FormalRV.Shor.Program.GE2021Paper` is no longer in the tree, and `scripts/emitters/print_ge2021.lean` still
  imports it, so the listing cannot be regenerated as is.
- `GE2021_PROGRAM.pp.txt`: the same program printed by `scripts/emitters/print_ge2021.lean`.
- `QEC_PROGRAM.pp.txt`: a rotated-surface-code QEC program at d = 27 printed by
  `scripts/emitters/print_qec_program.lean`.

## Figures

- `diagrams/`: PNG renders of gadgets, PPM rules and lattice-surgery blocks, with GLB models and the
  Blender scripts that produce some of them. `Example/README.md` embeds `diagrams/ls_adder2_blender.png`.
- `figures/pnas_submission/`: the PNAS figure package, with plotted CSV data and the generators
  ([README](figures/pnas_submission/README.md)).
- `tikz/formalrv_meeting_figures/`: TikZ sources and previews of the meeting figures
  ([README](tikz/formalrv_meeting_figures/README.md)).

## Elsewhere

- Numerical checks that were kept in `.recycle_design` are in
  [scripts/validation/legacy](../scripts/validation/legacy/README.md).
- The Gidney2025 paper's cost-model repository is under `Library/2505.15917/software/gidney2025-code`
  in local checkouts; `Library/` is git-ignored.
