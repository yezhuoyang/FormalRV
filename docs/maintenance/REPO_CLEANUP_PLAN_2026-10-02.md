# Repository cleanup and restructuring plan (2026-10-02)

Status: **approved by the user on 2026-10-02; in execution (see section 5).** Coordinator: session formalrv-83.
Evidence: a read-only inventory of 12 areas, each re-checked by a second agent that tried to refute it (24 agents, no build run). A third pass reviewed this plan against the inventory and corrected it (3 agents). Every finding is queryable through the code map (`docs/codemap/README.md`); this document is the plan built on it.

## 1. What the inventory found

| Fact | Number |
|---|---|
| Lean modules under `FormalRV/` | 6,369 (1.30 M lines) |
| In the default `lake build` target | 3,701 plus the root file (983 k lines), 745 direct imports in `FormalRV.lean` |
| Measured elaboration time of the default target | 70,401 module-seconds (19.6 h of single-thread work) for the 3,170 modules that have a timing in the lake logs of 10-02; 532 older foundation modules are untimed |
| Outside the default build | 2,668 modules (315 k lines) |
| Tracked in git | 1,095 modules; the other 5,274 are the only copy |
| Flat directories | `Compile` 838 files, `QParamSpecSys` 502, `QParamSpecPPM` 455, `scripts` 266 at top level, `compiler/lib` 129 |
| `compiler/_scratch` | about 260 directories and 4,310 loose files, about 355 GB apparent size (hardlinked olean mirrors counted in full, so less will be freed) |
| Other large directories | 20 `compiler/_build*` dirs 17 GB (three are in use: `_build`, `_build_a4`, `_build_g25`); `tmp/` 7.5 GB; `.proof-ge2021/` 8 GB; `.claude/worktrees/` 10 GB |

Where the build time goes: Audit 36 %, Examples 25 %, Compile 15 %. Audit plus Examples are 46 % of the lines and 61 % of the time.

The slow build is a target problem more than a dead-code problem. The 2,668 modules outside the default build cost no build time; they cost search time and cause duplicated work. The build is slow because one target builds every paper audit, every example and every compiler fixture.

The skeptic pass changed the picture. It checked 216 findings (40 delete, 54 archive, 12 merge, 9 untrack, 101 review): **55 were confirmed, 77 were refuted** (something live names the file), 59 need the owner, 25 are uncertain. Only 21 of the 40 delete proposals were confirmed safe. The usual reason for a refutation is a reference that no Lean import shows: a module name in a PowerShell driver, an OCaml emitter that prints import lines, a Python audit that hashes a file by path, a CI step. No delete in this plan relies on "nothing imports it".

## 2. Constraints

- Five sessions are working in the tree. Their paths are in `docs/codemap/owners.json`; none of them is touched until its owner releases it.
- One lake build at a time on the shared cache; free memory was 5 GB during the inventory. Every step that needs a build is batched into one build, run when the shared build is free.
- No tree-wide rewriter over the repo root. Import rewrites run on an explicit file list produced by `codemap dependents`.
- Lean namespaces are preserved (AGENTS.md). A move changes module names and import lines, not namespaces.
- Untracked files are snapshotted before any move or delete.
- Program stage folders `NAME.<ext>/` and paper audit layout rules are not changed.

## 3. Phases

Ordered by value over risk. Each phase is independently useful.

### Phase 0. Shared code map (done, additive)

`scripts/codemap/` (index builder, CLI, MCP server), `docs/codemap/` (curated areas, findings, owners), `.mcp.json`. See `docs/codemap/README.md`.

### Phase 1. Make the tree recoverable (needs the user)

5,274 Lean modules, the whole staged compiler (`compiler/lib/sysc*.ml`) and the pass front end exist only in the working tree. Before anything is moved or deleted, each owner commits its lane (own hunks only), or a dated snapshot of the untracked tree is taken outside the repo. Recommended: commit by lane, since a snapshot does not help the next session.

Also finish the half-committed root cleanup: `.recycle_design/` (170), `.refactor/` (33), `.audit/`, `g.json` and nine root `*.md` are deleted on disk but tracked at HEAD, and the `docs/` copies of those nine files are untracked. One commit resolves both.

### Phase 2. Disk and noise with no Lean effect (needs approval, no build)

Confirmed safe by the skeptic pass, with the conditions it attached:

- `compiler/_scratch` loose top-level files dated before 09-29: 4,308 files, 2.5 GB. Condition: 189 of them are cited by path as evidence in Markdown (Compile checkpoints, `COMPLETION_PLAN.md`, `VERIFIED_WORKFLOW.md`, `D5_RELEASE.md`, `docs/design/MULTICODE_LAYOUT.md`, `compiler/examples` READMEs). Those are exempted, or the citations go dead by your decision. The 412 loose `.lean` files were not inspected for unported proofs and are snapshotted first.
- `compiler/_scratch` old directories: an explicit list of 173 directories last written before 09-29 (not a predicate). Excluded pending their owner: the 23 old `gidney-*` drafts (formalrv-0e), `clock`, `ge2021-ekera-a2-20260928`, `paperpoint-port`, `canon`, `cx_tree` (kept: CainXu provenance), `ge_perf_tree2`, `qec_protocol_capabilities`, and every directory a script reads. Condition: the GE2021 layout, runway and paper-point switch directories hold the undo tools of installs that are applied but not committed, and `d5-release` and `d4-workflow` are linked from `D5_RELEASE.md` and `COMPLETION_PLAN.md`. So this delete follows phase 1, and removes mirrors, oleans, logs and binaries before tools.
- `compiler/_build_{colored_check,parity,streaming_continuation,sysp,transfer_continuation,transfer_retained,unify}`: one skeptic confirmed them, a second called them uncertain because session scripts under `compiler/_scratch` were not searched and each holds a `.lock`. Condition: no dune process holds the lock (checked with CIM). `compiler/_build_m5_return` is cited only by build commands in `D5_RELEASE.md`, which become stale provenance.
- `compiler/ma_tmp.{qec,sysprog}`.
- `__pycache__` and `.pytest_cache` in the checked locations (`FormalRV/Examples`, four `FormalRV/Audit` dirs, `compiler/test`, `compiler/examples/multicode`, `ftq_vm`, `scripts`, `writeup`, `Example`), not while another session's Python audit or tests run.
- 20 orphan `.olean` files (with their `.ilean` and `.trace`) in five `.lake/build` directories (`QParamSpecPPM` 12, `QParamQEC` 5, `QParamSpecSys`, `QParamSys`, `QParamPPM` 1 each), only when no lake build is running.
- 28 Lean scripts that import modules that no longer exist: 17 emitters and 11 `ge_probe_*` / `Probe*` files that import the removed `QParamSpec.Corpus.Rail`. Also `_dbg*.lean`, `g25_wrap.py`, `ppm_restructure.py`. Consequence: the legacy backend's `.dp` and `.json` corpus loses its regenerating source.
- Untrack: `tmp/literature` and `tmp/pdfs` (230 tracked files), and the LaTeX intermediates of `latexNotes` (13) and `writeup` (2) only. `site/` is already ignored: it is a local delete.

Needs the owner's word (formalrv-0e), not confirmed: `FormalRV/_probe_g25prog.lean` (tracked, modified, imports the Gidney2025 program; the two skeptics disagreed) and the mis-created root directory `UsersyezhuDocumentsFormalRVcompiler_scratchgidney-loop3-coherent-20260928`. `scripts/emitters/EmitNumericCases.lean` and `scripts/emitters/print_ge2021.lean` also have missing imports but are named producers of evidence: owner needed.

Refuted, so **not** deleted until the reference is rehomed:

- `tmp/` (beyond the two tracked folders above): 1,007 distinct `tmp/` paths are cited from 69 files, and 226 of them still exist.
- `.proof-ge2021/`: read by `FormalRV/Examples/GE2021Masked/publish_preparation_audit.py`.
- `compiler/_build_{guard_schedule,call_scope,causal_schedule,resource_review,resource_audit_fast,resource_continuation,system_contracts,three_paper_pipeline,three_paper_preflight}`: hard-coded in scripts and ftq_vm tests. Fix: one shared build dir, then delete.
- `compiler/_scratch/{three_paper_pipeline,transfer_actual_codes*,resource-review,nat_poly,expr_sizes,ge_synthesis_deps,cliffordt,review-certificates,system-reader-review}`: read by tools; 38 Lean files write progress files into `resource-review` at elaboration time.
- Scratch directories owned by live sessions (see `owners.json`), and the roughly 48 directories modified since 09-29 (`stage-design` alone is 90 GB): owner decides.

### Phase 3. Split the build target (largest build-time win, no file moves, one build)

Today `FormalRV.lean` is a flat registry of 745 imports. Proposed targets:

| Target | Contents | Modules / measured seconds |
|---|---|---|
| `FormalRV` (default) | language stack, compiler proofs, Shor, Arithmetic, QEC: the closure of the 440 non-Examples, non-Audit root imports | 1,718 / 23,648 s |
| `FormalRV.Examples` | the existing aggregator plus the 271 example modules now listed in the root | 557 / 17,813 s |
| `FormalRV.Audit.<Paper>` | one aggregator per paper, and `FormalRV.Audit.Shared` | Gidney2025 16,213 s own; GE2021 3,976 s; CainXu2026 2,309 s; Vanilla 2,248 s |
| `FormalRV.All` | imports all of the above, for the shared build and a nightly CI job | today's 3,701 modules / 70,401 s, plus about 100 audit-top modules that are not built or timed today |

Effect on the default build: 47 % fewer lines and 66 % less measured time. The only source changes are `FormalRV.lean`, new aggregator files and the CI workflow.

Two things the split does not do by itself:

- The 1,718-module closure still contains 28 Examples and Audit modules (40 k lines), pulled in by the 30 layering edges below.
- 366 core-named modules (54 k lines: Compile 160, QParamSpec 94, QParamSpecSys 86, Shor 17, others 9) are reached today only through Examples or Audit imports. They drop out of the default build unless the core aggregator lists them. They are listed explicitly, or they move to `FormalRV.All`; that is a per-family choice made when the aggregators are written.

The split also fixes a present gap. `Semantic/Compilation/**` of all three papers (38 modules), six GE2021 runway-top modules, the three `PaperPointRequires` and `Gidney2025/Resource/System/Surface25` (52 modules) are **not** in the default build today, so `lake build` does not check the headline compilation theorems. The per-paper aggregators import them, which makes `FormalRV.All` larger than today's build by those modules.

Notes from the lane owners (formalrv-0e, 10-02):

- The `FormalRV.Audit.Gidney2025` aggregator takes its roots from `compiler/_scratch/g25-install-20261002/lake_roots.txt` (29 roots that are passed to lake by hand today).
- `FormalRV/Shor/Witness/RSA2048Residue/**` and `TrialLucas` (21,640 Lucas certificates, about 55 CPU-minutes, imported only by `Gidney2025/Semantic/Validation/PaperPointTables`) go under the Gidney2025 target, not the core default.
- `Descent/Passes/{GroundChannel,AdmitContractPlaced}` are general and stay in core.
- The aggregators are not added before formalrv-0e's current build exits and the Gidney2025 compilation verdict is in (formalrv-46).
- The one shared build of this phase is combined with formalrv-0e's pending `QParamQEC/Syntax.lean` `CodeBlock` field (762 importers), so the tree is rebuilt once, not twice.

Follow-ups inside this phase, each small:

- Cut the 30 import edges from core layers into `Examples` and `Audit.Vanilla`. They make 292 core modules depend on example code (`Examples.Grover.GadgetSpec` has 1,453 dependents). The targets are de facto core and move into a core location; this brings the default target to 1,680 modules / 21,742 s (69 % less). Cutting imports does not remove every coupling: `QParamSpec/{Programs,ProgramsQ,ParserCheck,PathResolveCheck,IndexedBandChecks}.lean` and `Core/SourceLoad.lean` read Examples and Audit `.prog` files by path.
- The two 6 MB `Examples/GlobalCapacity/*NativeData` files cost 267 s and should have as few dependents as possible.
- 170 test-like modules (Controls, Tests, Pins) cost 5,732 s in the default build. 112 of them have an importer besides the root, so only the other 58 can simply move to the Examples or a Tests target.
- `Descent/Passes/CliffordTChecks{1,2,3}` cost 1,948 s for 155 lines. They are the certificate checks behind `ct_cert_checked`, already have a single importer, and stay in whatever target proves that theorem (formalrv-46). They are a known cost, not a cleanup item.

### Phase 4. Retire dated lanes out of the Lean tree (needs owner or user decision)

| Lane | Size | Blocker found by the skeptic |
|---|---|---|
| `Audit/CompilationApproximation_2026_09_05` | 760 Lean (55 k lines), 234 json, 63 md; none in the build; reported as not compiling by the 10-02 handoff (no build was run here) | 49 of its modules were modified on 10-01 or 10-02, so someone touched it recently; only 1 of 760 files is tracked; `scripts/lean_checks/CheckReverseArtifact.lean` reads a text file in it; `scripts/rewriters/strip_name_prefixes.py` (deleted on 2026-10-11) and three current docs cite it. Owner unknown: needs your decision |
| The `QParamSpecPPM` modules only that lane consumes | 234 modules, 21.6 k lines, after keeping the 30 that `scripts/emitters/EmitQppmExamples.lean` (the live Lean `.qppm` emitter) needs | formalrv-46: the `Descent/Passes` layer still imports `FlushCertificate`, `PrimitiveRun*`, `ScopedRun*` and the capsule modules; do not retire on its account yet |
| `Audit/DesignReview_2026_09_04`, `Audit/ExamplePipelineReview_2026_09_04` | 223 files, 5.3 MB | about 110 Markdown links in 12 documents and two Lean docstrings, several inside owned paths |
| Six `Examples/GE2021*` component lanes and about 80 off-build system regressions | 740 modules | checked on demand by `ftq_vm/audit*.py` and per-folder `proofs.json`: keep, but group (phase 5) |
| `Compile` families with no consumer outside fixtures: `RecordCompiler*`, `RecordContext*`, `RecursiveRecord*`, `ScopedLoop*`, `ScopedEffectLoop*` | 58 files, 9.9 k lines, all in the default build | imported by root-build `Examples/CompilerExport` modules and listed in `FormalRV.lean` and `scripts/ReviewQecExamples.ps1`: they retire only together with those fixtures |
| `Compile` modules kept alive only by `Examples/CompilerExport` | 162 files (17 k lines) in the A..P half and 163 (21 k lines) in the Q..Z half, the latter including the 58 above | byte-compared against fresh OCaml exports by `ReviewQecExamples.ps1`; `NativeFamilyArtifact` among them is the endpoint of `scripts/drivers/CheckQecPlan.ps1` and stays |

Proposed home for retired lanes: an `archive/` directory outside `FormalRV/` (not a Lean source root, ignored by the code map's default searches), after the two or three live references of each lane are rehomed. The alternative, a git branch, needs phase 1 first.

### Phase 5. Subfolders for the flat directories (after phases 1, 3 and 4; one build per directory)

Order matters: archive first, then move what remains, so files are not moved twice.

- **`FormalRV/Compile`**: keep `Passes/` and `SysPasses/` as they are (current generation). Flat files go to subject folders: `Artifact/`, `Native/`, `Bounds/`, `Pauli/`, `Code/`, `Register/`, `Preparation/`, `Injection/`, `Execution/`, `Extraction/`, `Loop/`, `Call/`, `Placement/`, `Lowering/`, `Source/`, `Target/`, `Records/`, `Recursion/`, `Scoped/`, `System/` (R2 certificates), `Foundations/`. The regex rules exist and partition the files; the A..P and Q..Z halves must be merged first because `Placed*` and `Scoped*` import each other. The 37 checkpoint and history `.md` files move to `docs/history/compile/`.
  Cost: about 2,340 import lines in about 1,300 Lean files, 200 more in `FormalRV.lean`, plus module names in `compiler/lib/lowering_plan_export.ml` (about 75), `compiler/bin/export_lean.ml`, `export_recursion.ml`, 12 compiler tests, `scripts/Check*.ps1`, `scripts/ReviewQecExamples.ps1` (199) and the CI workflow. 71 files share a topic namespace with other files; namespaces stay. Of the 37 history documents, `CANONICAL_CONTRACT_CHECKPOINT.md` is still linked from a live design note and 13 checkpoints have links to update.
- **`QParamSpecSys`, `QParamSpecPPM`**: the proposed topic buckets import each other in both directions (40 and 17 bucket pairs), so they are folders for finding files, not layers. Start with the split that is unambiguous: `Tests/` (tests and negative controls) and, for `QParamSpecPPM`, the retired production framework (phase 4). Topic folders follow only if the first split proves cheap. `ftq_vm/audit.py` builds paths from name tuples, so it must be edited in the same change.
- **`FormalRV/Examples`**: one grouping level: `Algorithms/` (DJ, Grover, Lookup, MeasAdder, Primer, Shor: imported by core), `Generated/CompilerExport`, `Regression/Qec/`, `Regression/Sys/`, `PaperComponents/GE2021*`. 403 paths under `FormalRV/Examples` are hard-coded in scripts and ftq_vm, and lake does not track the Lean readers that bind example programs by path (`QParamSpec/Core/SourceLoad.lean` hardcodes `FormalRV/Examples/`). The move tool rewrites both.
- **`scripts/`**: `checks/`, `generators/`, `audits/`, `lean/`, `probes/` (or scratch). The ten `.ps1` drivers still use the retired `NN_` artifact names and are fixed first. Scripts claimed in `owners.json` stay where they are until released; CI runs ten `check_*.py` by path.
- **`compiler/lib`**: one dune library per stage (`prog_to_qppm`, `qppm_to_qec`, `qec_to_sys`, `common`), with the legacy implementation of each stage visibly separate from the pass chain. Only after formalrv-45, formalrv-46 and formalrv-0e install their pending work: 0e's cold-storage change (`compiler/_scratch/coldstore-20261002`, with per-file shas in `BASES.txt` for a 3-way merge) touches about 25 lib and bin files and 36 tests, and moving those files first would break the merge.

A move tool does each directory in one transaction: snapshot, move, rewrite imports on the explicit dependents list, rewrite the string references, rebuild the code map, one lake build of `FormalRV.All`.

### Phase 6. Duplicates, layering and stale entry points

- Suspected duplicates, none confirmed as mergeable:
  - `Audit/{GidneyEkera2021,CainXu2026}/Semantic/Compilation/Admission/Adders.lean` differ in five lines, but each proves its theorems over its own paper's contract table. formalrv-46 keeps both and will revisit after the CCZ pass.
  - 26 theorem statements are textually identical between `Shor/VerifiedShor` and `Arithmetic/ModMult/Internal`; whether they resolve to the same definitions is unchecked.
  - Two spec parsers and two spec ASTs are live in `QParamSpec` (a migration in progress, owner needed).
  - More than one Pauli algebra in `PPM/Syntax`, each with live importers.
- Language-general code under a Shor name: `Shor/Program/{GateLangLower,WiresFootprint,Layering,Elaborate,CostSym}` and `Shor/ProgramAdapters/Semantics/**` (30 files, 20 k lines together) are imported by QParam, Descent and the audits.
- Stale entry points: the root `README.md`, `docs/reference/ARCHITECTURE.md`, `API_INDEX.md` and `GLOSSARY.md` describe an older architecture and never mention `.qppm`, `.sysprog`, `Passes` or `Descent`; 26 of 59 sampled paths in them are missing. The eight language-layer folders have no README. The code map replaces the index role; the READMEs are rewritten from `areas.json`.
- CI: two steps run files that do not exist (`QParamSys/ExampleCorpus.lean`, `QParamSpecSys/Pins.lean`); the "one grammar" step points at `Exercise/programs`, which is gone; `scripts/checks/system_ledger.tsv` names 52 `FormalRV.System` modules of which 5 exist. The production VMs and their 171 tests run in no workflow.
- `.gitignore` still un-ignores the old numbered example names, so the renamed `compiler/examples/checked_*.sysprog` files that Lean reads by path are ignored.

## 4. Decisions needed from the user

1. Phase 1: commit by lane (recommended) or snapshot outside the repo?
2. Phase 2: approve deleting the confirmed-safe scratch list?
3. Phase 3: approve the target split (default build = core; `FormalRV.All` = today's build)?
4. Phase 4: `archive/` directory in the repo (recommended) or a git branch, and is `CompilationApproximation_2026_09_05` retired? No live session claims it, but 49 of its modules were modified on 10-01 or 10-02.

Phases 5 and 6 are scheduled after those answers and after the in-flight lanes install.

## 5. Status (2026-10-02)

The user approved decisions 1 to 4.

Done:

- Phase 1, unclaimed tree: seven local commits (`338ffac3` to `d9e441e3`) record every changed or untracked path that no live session claimed: 13,200 files. `OUTLINE_AUDIT.json` (183 MB, over GitHub's file limit) is left untracked. Nothing is pushed.
- Phase 1, claimed lanes: formalrv-46 committed its lane (`e6b93867`, `632abacf`). formalrv-0e commits after its build verdict. formalrv-45, formalrv-71 and formalrv-8e commit on their own user's instruction; their paths are still uncommitted. The modified files under `compiler/{lib,bin,test}` (about 130) are left to the compiler sessions.
- Phase 2: eight unused `compiler/_build_*` directories and `ma_tmp.*` deleted (7.3 GB); 132 old unreferenced scratch directories deleted; 34 old scratch directories that only Markdown or memory names stripped of build products (sources, tools, logs and notes kept); 3,694 old loose scratch files deleted (cited files and `.lean` files kept). 34 GB freed on disk by the scratch pass. 21 dead scripts removed (`4caa1845`); `tmp/` and 15 LaTeX intermediates untracked; Python caches and the generated `site/` removed.

Not done, and why:

- 11 scripts with missing imports stay: a test, a ledger or a Lean docstring still names each of them.
- Old scratch directories named by code or JSON reports (31 directories, 59 GB: `ge_cp_repro`, `ge_perf_tree2`, `canon`, `three_paper_pipeline`, ...), the old `gidney-*` drafts, and everything written since 09-29 (52 directories, 203 GB, `stage-design` alone 90 GB) need their owner.
- The 20 orphan `.olean` files wait until no lake build runs.
- Phase 3 (target split) is generated in scratch as an exact partition of today's root imports (same 3,701-module closure, checked from the import graph) and is installed after formalrv-0e's build exits.
- Phase 4 (`archive/` move of `Audit/CompilationApproximation_2026_09_05`) waits for the same build to exit.

## 6. Status (2026-10-03)

- Phase 3 done (`c7f059b9`): `lake build` is the core only (448 imports, 1,727 modules); `lake build FormalRV.Targets.All` is the full build (now 3,782 modules, including the Gidney2025 compilation and validation tops). CI builds `FormalRV.Targets.All`.
- Verification build: the Gidney2025, GidneyEkera2021 and CainXu2026 aggregators build green. 83 modules fail, all of them also failing in the full-tree builds of 10-02 and 10-03: they are long-standing breakage, not caused by the cleanup. They are listed in `docs/codemap/known_failures.tsv` with their first error, and the code map marks them BROKEN. Fixing or retiring them is the next item: a failing module in a build target is legacy by the owner's rule.
- Phase 4 done: `Audit/CompilationApproximation_2026_09_05` (`c8c3cdb5`) and `Audit/Gidney2025/Resource/System/Surface25` (`d7bd5202`) are in `archive/`. `scripts/check_audit_layout.py` passes.
- Phase 2: the 20 orphan `.olean` files (160 build files) are deleted; 23 old `gidney-*` scratch drafts deleted on the owner's word.
- Phase 5: the `FormalRV/Compile` layout is designed (`docs/codemap/moves/COMPILE.md`, 25 dependency-layer folders, no two folders import each other); applying it needs a build slot after formalrv-0e's full rebuild.

## 7. Status (2026-10-03, 22:30)

- Broken modules: 14 fixed by formalrv-46, 148 retired to `archive/broken_2026_10_03` (`f70e6f67`). Verification build `lake build FormalRV FormalRV.Targets.All`: every aggregator target is green (Examples, GidneyEkera2021, Gidney2025, CainXu2026, Vanilla, AuditShared). The one failing module, `CircBaseComCongr`, was fixed in the tree during the build; the next full build confirms it and the core target with it.
- Phase 5: `scripts/codemap/move.py` moves files and rewrites imports; its dry run for `FormalRV/Compile` moves 825 files and rewrites 2,337 import lines. Blockers: `Compile/ArtifactRead.lean` is claimed by formalrv-46, and the OCaml exporters (`lowering_plan_export.ml`, `export_lean.ml`) build module names by string concatenation, so they need a hand edit coordinated with the compiler sessions.

## 8. Status (2026-10-04, 20:30)

- Phase 5 applied for the three largest flat directories (`ef3b6dd0`): FormalRV/Compile (826 files, 25 folders), QParamSpecSys (502 files, 25 folders) and QParamSpecPPM (about 200 files, 20 folders) are dependency-layer subject folders with no flat Lean files left. Verified by `lake build FormalRV FormalRV.Targets.All`: 11,970 jobs, 0 failures. Examples: designed, not planned (about 3,000 reference edits). scripts: designed, deferred. compiler/lib: after the compiler sessions' pending work.
- Dead code: 249 QParamSpecPPM modules archived (closed dead set). 19 untracked core modules found and committed.
- Duplicates: 173 real duplicate theorem groups (303 copies) listed in DUPLICATES_2026-10-04.md; consolidation of the unclaimed groups is next.
- CI: the production VM suite runs in CI (`74cd5179`; 946 tests locally, 7 deselected until their fixes land).

## 9. Status (2026-10-05)

- compiler/lib is split into stage folders (dune `include_subdirs unqualified`, no module renames) and 184 scripts moved into 12 purpose folders (`49b3c2f7`); 17 scripts stay at the top level.
- Duplicates: 67 groups consolidated (`dc49327a`, `59e583a3`); 18 groups not consolidated, each with its reason in DUPLICATES_2026-10-04.md; the groups with a claimed copy are left to their owners. `QParamSpec/Basis/PopcountCostBasis.lean` deleted (empty, no importers).
- VM tests: `ftq_vm/known_failing_tests.txt` is empty; the four tests of the R2 corpus without `spec program` are archived in `archive/vm_tests_2026_10_05`.
- Final verification: the next `lake build FormalRV FormalRV.Targets.All` (run by formalrv-46 with its CCZ core change) covers the consolidations; `scripts/codemap/record_build.py` records its result.
