# Planned move: subject groups for `FormalRV/Examples`

Status: **designed, not planned.** The grouping needs about 3,000 reference edits, about 1,000 of them in Lean files that read programs by path, plus regeneration of recorded audit JSON. The case folders already give one level of structure, so the code map and README index are used instead; revisit only if the folder count keeps growing.

Status: **designed, not applied.** Read-only design of 2026-10-04 on the code map index built at `3830e413` (2026-10-04 09:02).

## What changes

`FormalRV/Examples` has 137 case folders at one flat level (7,494 files) plus four root files. The design adds one grouping level, `Examples/<Group>/<Case>/`. It moves whole case folders. A folder keeps everything in it: program stage folders, JSON, Python harnesses, Lean files.

- **Moves now:** 111 case folders (4,534 files, 513 Lean files) into 13 groups. Exact list: `mapping.tsv` (`old_folder<TAB>new_folder`).
- **Stay for now, moving later:** 24 case folders. A claimed file names each of them, so the move would mean editing a file another session is working on. Their final group is in `mapping_deferred.tsv`; the reasons are in `stays.tsv`.
- **Stay for good:** `CompilerExport` and `GidneyReadoutHistory`, plus the root files `README.md`, `SYSTEM_SPECIFICATIONS.md`, `CORPUS_MANIFEST.tsv` and `PauliLadder.lean`.
- File-level check against the real listing: 7,494 files; 4,534 move and 2,960 stay. 0 files unmatched, 0 files claimed by two folders, 0 duplicate targets, 0 targets that already exist, and no group name equal to a case folder name.
- Namespaces never change. Only module names change (import lines, and strings that name a module or a path). 1,001 of the 1,341 Examples modules have a namespace `FormalRV.Examples.<Case>...` that will no longer match their module path. That mismatch is intended, so qualified names such as `FormalRV.Examples.CallMemory.Controls.foo` must **not** be rewritten.

## Import layering

The groups are dependency layers, following the precedent in `docs/codemap/moves/COMPILE.md`. Over the import edges between Examples folders:

| State | Directed folder pairs | Import edges | Two-way pairs between new folders |
|---|---|---|---|
| After this move (24 deferred folders still flat) | 37 | 80 | **0** |
| After the deferred moves | 11 | 31 | **0** |

The 4 two-way pairs that exist now (DJ-Grover, DJ-Primer, Grover-MeasAdder, Grover-Primer) are cycles among the algorithm folders that stay. They exist today and end up inside `Algorithms/`.

Import directions between groups (none is reversed):
- SystemScaling → SystemRouting, SystemGuards
- SystemRouting → SystemCalls
- SystemFrames → SystemCalls, Extraction
- SystemCalls → Extraction, SystemChecks
- QecLowering → Extraction, CompilerExport
- PauliLadder → Algorithms
- GE2021Components: internal only

## Folders

| Group | Cases now (later) | Files | Lean | Purpose | New code that belongs here |
|---|---|---|---|---|---|
| `Algorithms` | 0 (6) | (1,125) | | End-to-end algorithm programs (.prog → .qppm → .qec → .sysprog) with proof, resource and artifact-equation columns. QParamSpec, Arithmetic and the paper audits import them. | A new algorithm whose `.prog` is the subject of proofs; register it in `compiler/lib/progc.ml` `subject_of`. |
| `PauliLadder` | 0 (5) | (117) | | Minimal one-construct `.prog` programs, aggregated by `PauliLadder.lean`. | One more minimal construct example (one language construct per folder). |
| `Libraries` | 0 (3) | (301) | | Gadget-library units whose program is `nop`: `.qppm`/`.qec`/`.sysprog` stages only. | A gadget library compiled as a unit with no top-level program. |
| `GE2021Components` | 0 (6) | (549) | | Small-witness resource certificates of GE2021 paper components (surface round, readout, preparations), with their audit harnesses. | A component certificate of a paper `.qec` at small witnesses. It is never the paper result. |
| `QecPasses` | 11 | 163 | 0 | Tiny `.qppm`/`.qec`/`.sysprog` fixtures, without Lean, for the `.qppm → .qec` pass chain and contract inputs (FiveQubit*, PortEffects, ContractInputs). | A fixture that one `.qppm → .qec` pass or the contract-input reader runs on. |
| `QecLowering` | 15 | 258 | 36 | Lean-checked `.qppm → .qec` regressions against `FormalRV.Compile`: native plan, capacity, call summaries and records, code selection, source passes, scope and recursion admission, the QECLanguage samples. | A `.qppm`/`.qec` regression with a Lean check over the R1 output; add its row to `CORPUS_MANIFEST.tsv`. |
| `Extraction` | 10 | 603 | 106 | Syndrome extraction and encoders at both layers: emitted, contracted, signed, scheduled and paper extraction, extraction sequences and targets, encoder phases and words, split binding. | Any extraction-circuit or encoder case, whichever layer it is checked at. |
| `SystemCalls` | 27 | 1,131 | 113 | `.sysprog` call regressions: boundaries, returns, readiness, storage and memory, declarations, operand families, public gadget interfaces and services, lifetimes and leases, SSA, allocation extents and physical ranges. | A `.sysprog` case about calls, gadget interfaces, lifetimes or allocation. |
| `SystemGuards` | 10 | 451 | 96 | Guarded instruments, guard assembly and overlap, and record-conditioned scheduling in `.sysprog`. | A case about guards, selectors or record-dependent scheduling. |
| `SystemFrames` | 8 | 250 | 28 | Pauli-frame execution, materialization, native charts, traversal and ordering in `.sysprog`. | A Pauli-frame case. |
| `SystemPreparation` | 3 | 276 | 13 | Ancilla and shared state-preparation services and batched encoded delivery ports (DeliveryPorts) in `.sysprog`. | A preparation-service or magic/ancilla delivery case. |
| `SystemMaintenance` | 3 (+1) | 254 | 27 | Idle maintenance: idle extraction rounds; compiled, streaming and shared maintenance. | An idle-maintenance case. |
| `SystemDecoding` | 3 | 111 | 6 | Decoder services: response time, decoder ports, sized decode jobs. | A decoder bandwidth, port or reaction-time case. |
| `SystemScopes` | 5 (+2) | 112 | 5 | R2 binder and scope admission: a source name that used to collide with a generated binder (`*Scope` cases). | A capture or scope regression for the `.qec → .sysprog` lowering. |
| `SystemRouting` | 4 | 126 | 18 | Routing of two-qubit operations and its resource certificate. | A routing case. |
| `SystemScaling` | 6 | 508 | 57 | Scaling studies of the resource certificate: hierarchical and scalable bounds, assembly from saved local gadget proofs (LocalGadgetScaling), certificate phases, machine-parameter sweeps. | A study of how the certificate scales with size or machine parameters. |
| `SystemChecks` | 6 (+1) | 291 | 8 | End-to-end `.sysprog` examples checked in CI or by the VMs: demos, resource admission, hand-calculated audits, scheduling bounds, FTQVM specs, the symbolic VM, and (later) the QParamPPM chain. | A whole-program `.sysprog` that CI or a VM test checks end to end. |
| `CompilerExport` (unchanged) | n/a | 570 | 367 | Output directory of the OCaml Lean exporters, plus hand-written checks over those fixtures. It holds fixture files, not case folders, so it already is the fixtures group. | Only files written by `compiler/test/*` exporters and checks over them. |

That makes 17 subject groups plus `CompilerExport`, with one nesting level. `groups.json` lists every member.

### Where a case goes

Ordered rules. The first match wins.

1. It has a `.prog` that proofs bind: `Algorithms`. One-construct Pauli programs go to `PauliLadder`. A gadget library with a `nop` program goes to `Libraries`.
2. A paper component (`GE2021*`): `GE2021Components`.
3. `.qppm → .qec` level, without Lean: `QecPasses`. With a Lean check over R1 output: `QecLowering`. A `Call*` or `Guard*` name at this level still goes to `QecLowering` (CallSummaries, CallRecords, GuardReservation).
4. Extraction or encoder subject, at any layer: `Extraction`.
5. `.sysprog` level, by subject in this order: `*Scope` → `SystemScopes`, decode → `SystemDecoding`, maintenance → `SystemMaintenance`, preparation → `SystemPreparation`, routing → `SystemRouting`, scaling and parameter sweeps → `SystemScaling`, `Guard*`/selector/record scheduling → `SystemGuards`, `Frame*`/`*Frames` → `SystemFrames`, calls, gadgets, lifetimes and allocation → `SystemCalls`, whole-program CI/VM demos → `SystemChecks`.

A test, control or pin module is separated from library code only at whole-folder granularity. The `Algorithms` cases are the library-like part, because core layers import them. Everything else is a regression or a fixture. The `*Controls.lean` and `Bad` controls stay inside their case folder: separating them would split a folder.

## What stays, and why

| Folder | Reason | Later target |
|---|---|---|
| DJ, Grover | Claimed by formalrv-46: `*/ArtifactIsTheCompilation.lean` is under repair. | Algorithms |
| Lookup, MeasAdder | Imported by claimed `FormalRV/Audit/Gidney2025/**` and `Audit/Semantic/Shared/Composition/Hoare.lean` (formalrv-0e). Literal paths in `QParamSpec/{ParserCheck,QParamParser}.lean` (formalrv-46). | Algorithms |
| Primer, Shor, Pauli, PauliSeq, PauliLoop, PauliCond, PauliCall, Cuccaro, Gidney, ModMult | `compiler/lib/progc.ml` (claimed by formalrv-46) builds `"FormalRV/Examples/" ^ subject_of nm` from a name table. Shor also has a literal path there and in ParserCheck. | Algorithms / PauliLadder / Libraries |
| GE2021Readout, GE2021Masked, GE2021Const | Named in claimed `scripts/sweep_staged_witness.py` (formalrv-45). | GE2021Components |
| GE2021Round, GE2021PreparationShared, GE2021Preparation | The lane moves as one unit. Moving part of it creates a two-way pair: Readout ↔ Round, through PreparationShared. | GE2021Components |
| QParamPPM | Named in claimed `scripts/sweep_staged_witness.py` and `scripts/check_staged_corpus.py` (formalrv-45). | SystemChecks |
| ScalarScope, ExtractionScope | Named in claimed `scripts/sweep_staged_witness.py`. | SystemScopes |
| SharedMaintenance | Named in claimed `scripts/sweep_staged_witness.py`. | SystemMaintenance |
| CompilerExport | Already a single-subject fixtures group. Moving it would rewrite the fixed OCaml output paths and 167 imports in `FormalRV/Targets/Examples.lean` for no grouping gain. | none |
| GidneyReadoutHistory | Read by path from claimed `Audit/Gidney2025/Semantic/Readout/Graph/HoareReadoutGraphSyntax.lean`. It is a Gidney2025 lane input, not a regression, so its owner decides where it goes. | none |

Until the deferred moves happen, the Examples root mixes 13 group folders with 26 case folders that have not moved. `Examples/README.md` must say so.

## What the move must edit

Counts are rows, meaning one reference on one line. Kinds are defined in `analyze_refs.py`. The per-file lists are `refs_report.tsv` (files outside the moved folders) and `refs_report_groups.tsv` (files inside them, aggregated per group). Every reference is in `breaks.json`, and outgoing relative references are in `outgoing.tsv`.

| Class | Rows | Files | How |
|---|---|---|---|
| Lean `import FormalRV.Examples.<Case>...` | 418 | 302 | Mechanical. `scripts/codemap/move.py mapping_lean.tsv`: 392 lines inside the moved folders, 24 in `FormalRV/Targets/Examples.lean`, 1 in `FormalRV/Examples.lean`, 1 in `scripts/export_frame_traversal.lean`. |
| Literal paths and exact module names (code, CI, JSON, TSV) | 1,123 | 247 | Mechanical, by exact prefix replacement (see the tooling gap below). Includes 622 strings in 77 audit/manifest JSON files and 28 in 8 Python harnesses inside the moved folders, 106 in staying GE2021* audit JSON, 120 in `FormalRV/Audit/Resource/PaperInputs/components/SCALABILITY_AUDIT.json`, 176 in 125 `ftq_vm` files, 36 in 23 `scripts` files, 6 in `compiler`, and 7 in `.github/workflows/lean_action_ci.yml` (olean `-o` paths for SystemResources). |
| Paths relative to `FormalRV/Examples` in data | 57 | 8 | Mechanical, prefixing `<Group>/`: 15 rows of `CORPUS_MANIFEST.tsv`, `docs/codemap/{areas,findings}.json`, and audit JSON case keys. |
| Literal paths that Lean opens at elaboration time (`from`, `sys_def`, `sys_certify_*`, `sys_contract_fields`, `qec_def`, `artifact_text_def`, ...) | 1,055 | 261 | Mechanical, but only a build of each module proves it: 1,007 rows inside the moved folders; 41 in staying `CompilerExport/Passes*Certified.lean` (which read `FiveQubit*` .qec) and GE2021 lanes; `QParamQEC/FromQecPins.lean`, `QParamSpecQEC/Pins.lean`, `QParamSpecSys/Laws.lean`; `scripts/EmitPhysExtraction.lean` and `scripts/export_frame_traversal.lean`. |
| Paths constructed at run time | 194 | 44 | **Hand edit** (list below; 6 files added by the checker). |
| Markdown and comments | 469 | about 140 | Exact replacement. Nothing executes these. One is in claimed `docs/design/QEC_TO_SYS_PASSES.md` (formalrv-45: PaperExtraction, SharedPreparation, SplitBinding), so it goes stale until released. |
| `archive/` | 3,532 | 97 | Not rewritten (history, skipped by move.py). |
| No change | 1,561 | | Qualified names and emitted `namespace`/`end`/`open` text (for example `compiler/test/*.ml` writes `namespace FormalRV.Examples.<Case>`), and relative paths that resolve outside Examples. |

No claimed file needs a code edit for the 111 folders that move now. Two claimed Markdown files go stale: `docs/design/QEC_TO_SYS_PASSES.md` (formalrv-45) and, found by the checker, the untracked `FormalRV/Audit/CainXu2026/Resource/Reports/gap_audit_notes_2026_10_02/sens_compiled_notes.md` (formalrv-8e, two links to `Examples/GadgetServices/MACHINE_VARIANTS.md`).

### Hand edits: paths built at run time (44 files)

- `ftq_vm/audit.py`, `audit_boundary.py`, `audit_compiled_maintenance.py`, `audit_composition.py` and `audit_parameters.py` build `ROOT / 'FormalRV/Examples' / suite` and `f'FormalRV/Examples/{suite}/...'` from a suite name. The same name also builds the qualified Lean name `f'FormalRV.Examples.{suite}...'`, which must keep the old form. They need a suite → group lookup at each path site. The suite tables (112 bare names) stay as they are.
- `ftq_vm/test_{clock_translation,identity_transport,source_clock_transport,source_field_transport,source_scope_extension,ownership_clock_transport,scoped_offset,frame_traversal,compiled_maintenance,maintenance_quantum}.py` join an Examples-relative `'<Case>/x.sysprog'` to a variable that is the Examples root, `EXAMPLES.parent` or `ROOT.parent`. `ftq_vm/test_lifetime_interleaving.py` uses `'../GadgetServices/nested'`.
- `scripts/audit_cursor_ssa.py`: a table of `'CallProjection/parallel'`-style keys.
- `FormalRV/Examples/GE2021Const/proof_audit.py` (stays): `HERE.parent / 'SizedDecode/...'`, `'RoutingLadder/...'`, and a list of directory names.
- `FormalRV/Examples/HierarchicalScalability/audit.py`: family list `'NestedCompactRouting/...'`, `'CompactGuardedFrames/...'`.
- `CertificatePhases/audit.py`, `RoutingLadder/audit.py` and `SizedDecode/audit.py` use `HERE.parent / 'SharedMaintenance'` or `'GE2021Readout'`, which point at folders that stay.
- Added by the checker (missed by the designer's scan):
  - `ftq_vm/test_retirement.py`: `SYSTEM_AUDIT = EXAMPLES.parent / 'SystemAudit'`, where `EXAMPLES` is the SplitBinding folder imported from `test_split_binding`. After the move SplitBinding is under `Extraction/` and SystemAudit under `SystemChecks/`, so the sibling join breaks.
  - `ftq_vm/test_guarded_clock.py` (`ROOT / 'GuardedNamedPorts' / ...`, `ROOT / 'MachineParameters'`, with `ROOT` the Examples root) and `ftq_vm/test_canonical_clock.py` (same, through `clock_cases.ROOT`).
  - `scripts/audit_frame_traversal.py`: `f'FormalRV/Examples/{folder}/...' for folder in ['PublicCalls', 'FrameTraversal']` (now SystemCalls/ and SystemFrames/).
  - `FormalRV/Examples/GE2021Readout/audit_readout_file.py` (stays): `HERE.parent/directory for directory in ['CallCompletion', 'CallBoundary']`.
  - `FormalRV/Examples/GE2021PreparationShared/placement_audit.py` (stays): `HERE.parent / 'SharedPreparation' / (name + '.sysprog')` twice.
- 20 harnesses inside moved folders compute `ROOT = Path(__file__).resolve().parents[3]` or `HERE.parents[2]`, and need N + 1: AncillaPreparation (2), CertificatePhases, CompactGuardedFrames (5), DecodeResponse, DecoderPorts, GuardedScheduling, HierarchicalScalability, NestedCompactRouting, RoutingLadder, ScalableLifetimeSelection (2), SizedDecode, StreamingMaintenance (3).

### Things that are not broken

- `QParamSpec/Core/SourceLoad.lean` falls back to `"FormalRV/Examples/" ++ p`. Only callers that pass an Examples-relative `.prog` path rely on it. Every `.prog` lives in a folder that stays (Algorithms, Pauli*, Libraries, GidneyReadoutHistory), and no moved folder is reached through the fallback. No edit is needed now. The deferred Algorithms move does need one: the `use ../Primer/primer.prog` and `use ../Cuccaro/cuccaro.prog` lines resolve relative to each file, and the `FormalRV/Arithmetic/*` programs use `../Cuccaro/` inside Arithmetic, which is unaffected.
- `scripts/check_staged_corpus.py`, `check_sysprog_specs.py`, `census_staged_vs_r2.py`, `regenerate_canonical.py`, `compiler/test/qec_corpus.ml` and `ftq_vm/audit_boundary.py` discover programs recursively (`iter_programs`, `Sys.readdir` recursion). The grouping does not hide any case. Their row keys become `<Group>/<Case>/...`, so any saved baseline keyed by the old relative path goes cold. The only one is the `r2_cache.json` scratch cache of check_staged_corpus.
- The OCaml exporters other than `CompilerExport` take their output directory as an argument. The invocations are written in the per-case READMEs (doc rows above).

## Tooling gap

`scripts/codemap/move.py` maps **Lean files**. It runs `git mv` per file and rewrites import lines, exact module names, and `FormalRV/.../X.lean` paths, but only in `compiler/ scripts/ ftq_vm/ .github`. It does not handle the following:

- paths to `.sysprog`, `.qec`, `.json` or `.py` files, or folder paths `FormalRV/Examples/<Case>/`;
- `FormalRV/**/*.{json,py,md}`, `docs/`, or the moved folders' own JSON reports;
- backslash forms (`CompiledMaintenance\\rounds_1.sysprog` in JSON);
- Examples-relative keys.

Do not feed it non-Lean files: `module_of` would invent module names.

Apply as follows:

1. `git mv` each folder in `mapping.tsv`. All moved files are tracked. The one untracked file under Examples, `GE2021Masked/OUTLINE_AUDIT.json`, is in a folder that stays.
2. Run `move.py mapping_lean.tsv` for the 418 import lines.
3. Run a folder-prefix rewriter over all tracked text outside `archive/` that replaces:
   - `Examples/<Case>` (and `Examples\<Case>`, `Examples\\<Case>`) followed by `/`, `\`, a quote, whitespace or the end of the line, with `Examples/<Group>/<Case>`;
   - `FormalRV.Examples.<Case>.<M>` with `FormalRV.Examples.<Group>.<Case>.<M>`, but only when the whole token is an existing module name and is not preceded by `namespace`, `end` or `open`;
   - Examples-relative keys in `CORPUS_MANIFEST.tsv`, `docs/codemap/*.json` and audit JSON.
4. Make the 38 hand edits.
5. Update `docs/codemap/areas.json` (the Examples component globs) and rebuild the index.
6. Run one Lean build of `FormalRV.Targets.All` plus the off-root modules that the harnesses build (CI and `scripts/CheckSystemResources.ps1`, `ReviewQecExamples.ps1`, `CheckFTQVMSpecs.ps1`), `dune runtest`, `qec_corpus --check`, and the ftq_vm tests.

## Risks

- **Namespace and module diverge.** A rewriter that treats `FormalRV.Examples.<Case>` as a module prefix breaks 1,400 qualified uses inside the moved folders and the `namespace` text that OCaml tests emit. The rewriter must match whole module tokens only.
- **Audit JSON digests.** The 77 audit JSON files in moved folders (and the GE2021* ones that name moved paths) record watched-file paths and digests. After the path rewrite and the `parents[N]` edits, the recorded digests no longer match until each harness is rerun.
- **One build slot.** 513 Lean files change module names. None is in the root build, but 24 are imported directly by `FormalRV/Targets/Examples.lean` (CI target `FormalRV.Targets.All`), and the rest compile only through scripts. Plan one shared build, following the one-build-at-a-time rule.
- **Claims.** owners.json changes daily. Re-run `claim_blocks.py` before applying. If formalrv-45 still holds `docs/design/QEC_TO_SYS_PASSES.md`, either hold PaperExtraction, SharedPreparation and SplitBinding, or accept three stale doc links.
- **Mixed root.** 26 case folders stay flat beside the groups until formalrv-46, -45 and -0e release their files. The deferred list (`mapping_deferred.tsv`) gives 0 two-way pairs when applied.
- **Archive.** 3,532 references in 97 `archive/` files go stale. They are not rewritten.

## Files in this folder

- `make_mapping.py`: the design (group table, stays, reasons). It writes `mapping.tsv`, `mapping_deferred.tsv`, `stays.tsv`, `groups.json`, `mapping_files.tsv` and `mapping_lean.tsv`, checks them against the real listing, and measures two-way pairs.
- `scan_refs.py`: finds every reference to every case folder in the tracked tree (`refs.json`). `scan_outgoing.py` finds relative references leaving moved folders (`outgoing.tsv`).
- `claim_blocks.py`: lists claimed files that name each folder (`claim_blocks.json`).
- `analyze_refs.py` and `report_refs.py`: classify and group (`breaks.*`, `refs_report*.tsv`).

## Checker revision (2026-10-04)

An independent check (`checker/`) confirmed coverage (137 case folders + 4 root files, 7,494 files, 0 unmatched, 0 duplicates, 0 existing targets), no claimed file moved, and 0 two-way pairs among the new groups, both from the index edges and from a direct parse of the import lines. It changed two assignments, neither of which has an import edge to another Examples folder, so the layering is unchanged:

- `DeliveryPorts`: `QecLowering` to `SystemPreparation`. It is an R2 (`.qec → .sysprog`) case (75 `.sysprog`, imports `QParamSpecSys`; README "Batched encoded delivery ports ... Rules2 now retains ..."), and the SystemPreparation row already names "magic/ancilla delivery".
- `LocalGadgetScaling`: `SystemCalls` to `SystemScaling`. Its README ("Local gadget resource proofs") is about assembling a caller's certificate from saved local proofs at bounded fuel, the same subject as HierarchicalScalability, and its name points there.

The designer's copies of the previous outputs are in `checker/*.designer.*`.
