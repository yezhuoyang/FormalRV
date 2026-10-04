# Planned move: subject folders for the top level of `scripts/`

Status: **designed, deferred.** About 100 scripts locate siblings relative to their own path and several are run by path from CI and by live sessions; apply when the sessions that run scripts by path are idle.

Status: **designed, not applied.** Measured on the working tree and the code map index of 2026-10-04.

- `design.py` (this folder) computes everything below from the live file list, and re-running it reproduces every number.
- `mapping.tsv` lists the exact old path and new path for each of the 186 moved files.
- `stays.tsv` lists the 15 files that stay, each with its reason.
- `refs.tsv` and `refs_by_file.tsv` list every reference the move would break.
- `self_edits.tsv` lists the edits needed inside the moved files themselves.

The top level of `scripts/` has 201 files today: 80 Lean, 109 Python, 9 PowerShell, 1 shell and 1 TSV. One of them (`check_paper_generation.py`) is untracked. Under this design, 186 files move into 12 subject folders and 15 stay. The existing subfolders `cliffordt/`, `codemap/`, `machine_admission/`, `noise/`, `tests/` and `validation/legacy/` are not touched. The move adds 10 numerical validators to the top of the existing `validation/` folder, beside `legacy/`, so that there are not two folders with near-synonym names.

Mapping checks (from `design.py`): 0 unmatched files, 0 duplicate targets, 0 targets that already exist, and 0 `.gitignore` hits on the new folder names.

## Folders

All folders are one level below `scripts/`, so nothing is nested.

| Folder | Files | Purpose | New code that belongs here |
|---|---|---|---|
| `checks` | 24 | Python guards that read Lean or `.prog` source text and pass or fail: layering, closure, one-grammar, one-semantics, claims, duplicate theorems, spec and gadget hygiene. CI runs 9 of them plus `ProbeG25OnePrimeAdmissible.py --top`. `system_ledger.tsv` sits next to `check_system_ledger.py`. | A guard that reads source text and fails on a rule violation, with no compiler or VM run. |
| `artifact_checks` | 7 | Python checks that run the OCaml compiler, the VMs or the Lean kernel on compiled artifacts: sysprog spec coverage, canonical spelling, code catalogs, machine-input CLI, corpus recompilation, prover certificates. | A check whose input is an emitted `.qppm`, `.qec` or `.sysprog`, or a compiler run. |
| `vm_audits` | 36 | Independent audits that hash example artifacts and run them on the ftq_vm text VM, plus `paper_factory_reference.py`, which two audits import. ftq_vm tests import these as `scripts.vm_audits.<name>`. | An independent VM audit of a compiled example, and any helper module that only these audits use. |
| `generators` | 9 | Producers of checked-in files: Clifford+T words, RSA-2048 witness, GE2021 tables and rotations, arithmetic ledger, docs site, expression corpus, yoked code catalogs, the GE2021 program document. | A script whose output is a tracked file that other code reads. |
| `rewriters` | 4 | One-shot or repeatable in-place rewrites of tracked files: canonical spelling, comment stripping, prefix stripping, paper extraction-helper repair. | A script that edits existing tracked files in place. It must snapshot its targets first. |
| `surveys` | 8 | Read-only census and survey reports, in Python and Lean: resource columns, basis rows, contract chain graph, artifact bindings, expression sizes, the paper arbiters, and the two `Survey*.lean` runners. | A report that counts or lists and never fails a build. |
| `validation` | 10 (+ `legacy/`) | Numerical (numpy/Qiskit) cross-checks and circuit drawing. These are retained because Lean comments and docs cite them. | An independent numerical check of a Lean claim. Old-revision validators go in `validation/legacy/`. |
| `build` | 2 | Lean build helpers: `affected_build.py` (reverse-dependency closure) and `build_hoare.py` (fresh source bindings before the Hoare build; run by CI). | A script that decides what to build or prepares a build. |
| `drivers` | 9 | PowerShell review drivers that chain dune, the compiler exports and `lake env lean`. They call each other through `$PSScriptRoot`. | A multi-step driver script (PowerShell or shell) that runs other tools. |
| `lean_checks` | 21 | Lean runners (`lake env lean --run`) that re-read artifacts or `.prog` files and pass or fail: `Check*.lean`, `CompileAllProgs`, `DiffCompiledArtifact`, `ParseOneProg`, `ProbeSpecPreflight` (a reusable preflight with `--only`/`--controls`). CI runs `CheckExampleSysSpecs.lean`. | A Lean script that checks files on disk and exits nonzero on failure. |
| `emitters` | 18 | Lean programs that print text or data for another tool or for a tracked file: `Emit*.lean`, `Dump*.lean`, `print_*.lean`, `export_frame_traversal.lean`, and `CanonExprLines.lean` (a canonicaliser service). | A Lean script whose stdout or output file is consumed elsewhere. |
| `probes` | 38 | One-off Lean diagnostics from the audit sessions, kept because Lean docstrings and reports cite them by path as evidence: `Probe*`, `_Probe*`, `ge_probe_*`, `Adv*`, `Bisect*`, `GE2021*`, `Measure*`, `Census*`, `QROMFuelBoundary`, `QCLASymbolicCostRSA`, `LedgerEvalAtPaper`. | A diagnostic cited as evidence. An uncited probe belongs in the session scratchpad, not here (areas.json rule). |

Test, control and pin separation: the unittest files already live in `tests/`. The only control is `sysc_idle_fault_control.sh`, which stays (see below). The two `test_system_resource_*` tests stay with the proof-build cache family they test. The pin check `CheckNatPolyAgreement.lean` is in `lean_checks`, separate from the emitters.

## Files that stay at `scripts/<name>` (15)

| File | Reason |
|---|---|
| `program_sources.py` | Pinned: it is the shared program-stage reader. AGENTS.md names it, and Lean `FormalRV.ProgramSource` runs `python scripts/program_sources.py split`, as do 156 ftq_vm files and the compiler. |
| `check_staged_corpus.py`, `sweep_staged_witness.py`, `census_staged_vs_r2.py`, `regenerate_paper_listings.py` | Claimed by formalrv-45 in owners.json. |
| `check_paper_generation.py` | Claimed per the brief: untracked and in flight. `audit_ge2021_data_capacity` imports it as `scripts.check_paper_generation`, and that import keeps working. |
| `check_audit_layout.py` | AGENTS.md says "Run `python scripts/check_audit_layout.py` after changing the audit layout". AGENTS.md is the user's instruction file, so the path changes only with the user's approval. With that approval, it moves to `checks/`. |
| `sysc_idle_fault_control.sh` | A negative control of the in-flight staged compiler. It is cited by path in `docs/design/QEC_TO_SYS_PASSES.md`, which formalrv-45 has claimed. Move it with the lane once the claim ends. |
| `system_resource_{audit,build,cache,workspace}.py`, `test_system_resource_{audit,cache}.py`, `lean_worker_frontend.lean` | The hash-linked proof-build cache. Live `FormalRV/Examples/**/*.json` audit records key sha256 values on `scripts\<name>` (60+ entries). About 20 `FormalRV/Examples/**/audit*.py` files watch `ROOT/'scripts/<name>'` or import `scripts.system_resource_*`, and `system_resource_audit.py` uses package-relative imports (`.program_sources`). Moving these files, and the self-edits a move would require, makes every one of those records stale until the Lean resource proofs are rebuilt. Move the whole family together with that regeneration. |

## Assignment rules

Exact names are matched first (see `EXACT` in `design.py`, 70 entries). Then these regexes are tried in order over the basename, and the first match wins:

| # | Regex | Folder |
|---|---|---|
| 1 | `^check_.*\.py$` | `checks` |
| 2 | `^audit_.*\.py$` | `vm_audits` |
| 3 | `^Check.*\.lean$` | `lean_checks` |
| 4 | `^Emit.*\.lean$` | `emitters` |
| 5 | `^(_?Probe.*\|ge_probe_.*\|Adv.*\|Bisect.*\|GE2021.*\|Measure.*)\.lean$` | `probes` |
| 6 | `^.*\.ps1$` | `drivers` |

Exceptions that the exact table pins:

- The `check_*` files that run the compiler go to `artifact_checks`, and the numerical ones (`check_g25_qft_basis`, `check_qec_resource_model`) go to `validation`.
- `audit_liveness.py` is a Lean-source reachability guard, so it goes to `checks`.
- `ProbeG25OnePrimeAdmissible.py` runs in CI, so it goes to `checks`.
- `ProbeSpecPreflight.lean` is a reusable checker, so it goes to `lean_checks`.

## Dependency measure

- **Lean folders: 0 two-way pairs.** Lean scripts are not modules. The index holds 0 modules and 0 edges under `scripts/`, and no Lean script imports anything outside FormalRV/Mathlib/Lean/Std. Each one imports only library modules, so no import edge can exist between the new Lean folders.
- **Python imports: 0 two-way pairs.** I scanned the 107 dependencies between top-level scripts (ast imports, path strings, `with_name`, `$PSScriptRoot` siblings). The import pairs all point one way: `checks`, `artifact_checks`, `generators`, `rewriters`, `surveys` and `vm_audits` each import the top level (`program_sources`, `check_paper_generation`), and `rewriters` imports `vm_audits`.
- **Counting docstring path mentions as well, there are 2 two-way pairs.** Both come from comments only, not imports:
  - `(top)` and `vm_audits`: a comment in `check_paper_generation.py` names `audit_ge2021_data_capacity.py`.
  - `checks` and `surveys`: `check_record_slot_disjoint.py` and `survey_basis_rows.py` cite each other.

## References a move would break

I searched the tracked tree plus untracked, non-ignored files: 16,330 tracked and 648 untracked. Every moved path was matched as `scripts/<name>`, `scripts\<name>` or `scripts\\<name>`. Every moved Python module was matched as `scripts.<stem>` and as a bare `from <stem> import`. Bare file names were matched in code lines, and glob or brace patterns over `scripts/` were matched in the code-map JSON.

The result is **1,181 references in 493 files**:

| Kind | Count | Rewrite |
|---|---|---|
| exact-string | 405 | Mechanical, by exact replacement of `scripts/<name>` with `scripts/<folder>/<name>` and `scripts.<stem>` with `scripts.<folder>.<stem>`. This covers the Windows-style `scripts\\<name>` keys in JSON records. |
| doc | 723 | Markdown citations, Lean comments and docstrings, and historical records. Mechanical by exact replacement. Of these, 166 are in historical files (`archive/`, `docs/history/`, `FormalRV/Audit/DesignReview_2026_09_04/`), which should stay frozen. |
| constructed | 53 | Need a hand edit or a check. See below. |
| lean-path-reader | 0 | No FormalRV Lean module reads a moved path at run time. The only reader of a scripts path, `FormalRV/QParamSpec/Core/ProgramSource.lean:75`, names `program_sources.py`, which stays. `SourceLoad.lean` and `Programs*.lean` name nothing that moves. Paths printed by the Lean scripts themselves (usage lines and generated-file banners) are counted as exact-string. |

### Code and configuration references (non-doc), grouped by file

| Referring file or group | Files | exact-string | constructed | Rewritten by today's move.py | Note |
|---|---|---|---|---|---|
| `.github/CODEOWNERS` | 1 | 1 | 0 | 0 | |
| `.github/workflows/docs.yml` | 1 | 2 | 0 | 2 | |
| `.github/workflows/lean_action_ci.yml` | 1 | 12 | 0 | 12 | 12 run steps |
| `.gitignore` | 1 | 1 | 0 | 0 | comment |
| `Example/neutral_atom/gen_adder2_d3_qasm.py` | 1 | 1 | 0 | 0 | comment |
| `FormalRV/Audit/DesignReview_2026_09_04/run_checks.py` | 1 | 0 | 7 | 0 | `ROOT/'scripts'/f'{name}.py'` over 7 check names; historical, so leave it frozen or hand-edit it |
| `FormalRV/Audit/GidneyEkera2021/Resource/Reports/EXPONENT_BOUNDARIES_AUDIT.json` | 1 | 1 | 0 | 0 | sha256 keyed on `scripts\\ge2021_tables.py` |
| `FormalRV/Audit/GidneyEkera2021/Resource/Reports/GE2021_HANDOFF_MANIFEST.json` | 1 | 2 | 0 | 0 | |
| `FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_execution_inputs.py` | 1 | 1 | 0 | 0 | `from scripts.audit_resource_paper_scale` |
| `FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_exponent_boundaries.py` | 1 | 2 | 0 | 0 | import + watched path |
| `FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_ge2021_physical_candidate.py` | 1 | 2 | 0 | 0 | `scripts.ge2021_synthesis`, `scripts.ge2021_tables` |
| `FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_workspace_reuse.py` | 1 | 1 | 0 | 0 | |
| `FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity/AUDIT.json` | 1 | 1 | 0 | 0 | sha256 record |
| `FormalRV/Audit/Resource/PaperInputs/GE2021/QEC_INPUT_AUDIT.json` | 1 | 1 | 0 | 0 | sha256 record |
| `FormalRV/Audit/Resource/Reports/RESOURCE_CONTINUATION.json` | 1 | 1 | 0 | 0 | sha256 record |
| `compiler/lib/canon_service.ml` | 1 | 1 | 0 | 0 | comment |
| `compiler/lib/clifford_t_words.ml` | 1 | 1 | 0 | 1 | generated banner (regenerate, or rewrite it together with `gen_clifford_t_words.py`) |
| `compiler/lib/ppmc.ml` | 1 | 1 | 0 | 1 | comment; **claimed by formalrv-46** |
| `compiler/lib/prog.ml` | 1 | 1 | 0 | 0 | comment |
| `compiler/lib/progc.ml` | 1 | 1 | 0 | 1 | comment; **claimed by formalrv-46** |
| `compiler/test/canon_service_test.ml` | 1 | 1 | 0 | 0 | |
| `compiler/test/code_phases.ml` | 1 | 1 | 0 | 1 | |
| `compiler/test/phased_maintenance.ml` | 1 | 1 | 0 | 1 | |
| `docs/codemap/areas.json` | 1 | 60 | 19 | 0 | 19 glob patterns (`scripts/check_*.py`, `scripts/Probe*.lean`, `scripts/*.ps1`, ...) need a hand rewrite to folder globs |
| `docs/codemap/findings.json` | 1 | 154 | 18 | 0 | 10 brace groups and 8 globs |
| `ftq_vm/test_*.py` (18) and `ftq_vm/paper_inputs.py` | 19 | 30 | 0 | 0 | `from scripts.audit_* import`, `from scripts.paper_factory_reference import` |
| `ftq_vm/backend/tests/test_{device_program,error_corpus,qec_compiled,resource_counts}.py` | 4 | 5 | 0 | 0 | docstrings naming `Emit*.lean`/`CheckErrorCorpus.lean` |
| `scripts/*` (the moved files themselves) | 60 | 112 | 9 | 80 | self-citations, usage lines, `scripts/<sibling>` paths |
| `scripts/tests/test_ge2021_{explicit_rotations,exponent_boundaries,folded_tables,recycled_exponents}.py` | 4 | 6 | 0 | 1 | `from scripts.ge2021_tables`, `scripts.ge2021_synthesis`, one subprocess path |
| `scripts/tests/test_sysprog_specs.py` | 1 | 1 | 0 | 1 | `spec_from_file_location(..., ROOT/"scripts/check_sysprog_specs.py")`; CI runs it |

### Documentation citations, by directory

There are 723 citations. The per-file list is in `refs_by_file.tsv`, kind `doc`.

| Directory | Files | Citations | In claimed files |
|---|---|---|---|
| `FormalRV/**` (Lean comments, READMEs, reports) | 239 | 434 | 41 |
| `scripts/**` (comments in the moved Lean scripts, the READMEs of `validation/legacy`, `cliffordt`, `noise`) | 59 | 110 | 0 |
| `docs/**` | 24 | 75 | 3 |
| `archive/**` (historical: leave) | 50 | 53 | 0 |
| `notes/`, `Exercise/`, `latexNotes/`, `Example/`, `compiler/README.md`, `ftq_vm/*.md`, `writeup/`, `README.md` | 12 | 51 | 0 |

The generated docs `docs/GE2021_PROGRAM.md`, `docs/GE2021_PROGRAM.pp.txt` and `docs/QEC_PROGRAM.pp.txt` carry the banner path of their Lean emitter. Rewrite the banner in the emitter and in the generated file in the same commit, or regenerate the file.

### Constructed references (53): hand edits or checks

1. **Survive with no edit (8).** The callers move with their targets:
   - `CheckSystemResources.ps1:209-212` and `TestQecPlanWorkflow.ps1:13` use `Join-Path $PSScriptRoot '<sibling>.ps1'`, and all the drivers move together into `drivers/`.
   - The bare same-folder imports `audit_public_calls -> audit_public_frames`, `build_hoare -> affected_build` and `check_zz_system_compilation -> check_system_corpus_compilation` keep working when the script is run directly.
2. **Hand edit (8).**
   - `check_system_ledger.py:55` builds `LEDGER = ROOT / "scripts" / "system_ledger.tsv"`. The new path is `ROOT / "scripts" / "checks" / "system_ledger.tsv"`.
   - `FormalRV/Audit/DesignReview_2026_09_04/run_checks.py:16` builds `ROOT/'scripts'/f'{name}.py'` for 7 names, all of which move to `checks/`. It is a historical runner, so either leave it frozen or change it to `'scripts'/'checks'`.
3. **Hand rewrite of patterns (37).** These are the glob and brace patterns in `docs/codemap/areas.json` (19) and `findings.json` (18). The component `paths` become folder globs, for example `scripts/vm_audits/**` and `scripts/probes/**`.

Not breaking (checked): `ftq_vm/audit_{parameters,mixed_calls,composition,boundary}.py` watch `(ROOT/'scripts').rglob('*.py')` for in-run change detection only, and `rglob` follows subfolders. `scripts/codemap/{codemap,retire,move}.py` walk `scripts/` recursively. `check_code_catalog.py` already finds the repository root by walking up to `scripts/program_sources.py`.

### Self-edits inside the moved files (105 lines in 87 files)

Every moved Python or PowerShell script that locates the repository from its own path computes the wrong root one level deeper. The per-line list is in `self_edits.tsv`.

| Pattern | Lines | Edit |
|---|---|---|
| `Path(__file__).resolve().parents[1]` | 43 | `parents[2]` |
| `Path(__file__).resolve().parent.parent` | 19 | add one `.parent` |
| `os.path.dirname(os.path.dirname(os.path.abspath(__file__)))` | 13 | three `dirname` calls |
| `from program_sources import ...` (works today only because `scripts/` is the script's directory) | 18 | `sys.path.insert(0, str(ROOT))` and `from scripts.program_sources import ...` |
| `Join-Path $PSScriptRoot '..'` | 8 | `'..\..'` |
| `Split-Path -Parent $PSScriptRoot` | 1 | apply it twice |
| `HERE = dirname(abspath(__file__))` (`check_semantics_rails.py`) | 1 | re-derive the paths built from `HERE` |
| `sys.path` additions of `ROOT/'scripts'` (`check_sysprog_specs.py`) and one parents walk | 2 | check |

Each edit is a fixed regex, so one script can apply all of them. They are not exact-string replacements, though, so `move.py` does not do them.

## What `scripts/codemap/move.py` covers today

The 2026-10-03 `FormalRV/Compile` move used `move.py`. Run unchanged on this mapping, it would rewrite only **101 of 1,181** references. It needs a non-Lean mode first:

- `module_of()` assumes `.lean` (`path[:-5]`). For `scripts/check_layering.py` it builds the garbage module `scripts.check_layeri`. Python module names (`scripts.audit_x` to `scripts.vm_audits.audit_x`, 47 references in ftq_vm, FormalRV tools and scripts/tests) are never rewritten.
- It scans only tracked files under `compiler/`, `scripts/`, `ftq_vm/` and `.github/` with the suffixes `.ml .mli .ps1 .py .yml .yaml .sh .tsv dune`. It misses `FormalRV/**/*.py|*.json|*.md`, `docs/**`, Lean comments, Lean string literals, `CODEOWNERS`, untracked files (23 references) and `.lean` files under `scripts/` (where it only rewrites `import` lines).
- Its name boundary does not accept a backtick, a colon or a period, so citations such as `` `scripts/x.py` `` or `scripts/x.py:12` are skipped.
- It refuses claimed *sources* but still rewrites claimed *referrers*. On this mapping it would edit `compiler/lib/ppmc.ml` and `compiler/lib/progc.ml`, which formalrv-46 has claimed.

## Risks

1. **46 references sit in 25 claimed files.** They break the AGENTS.md rule against rewriting files another session has claimed:
   - formalrv-8e (CainXu2026), 22 references in 8 files: probe citations in Lean comments.
   - formalrv-0e (Gidney2025), 13 references in 10 files: `ProbeG25OnePrimeAdmissible.py`, `ProbeGidneyResource.lean`, `ProbeSpecPreflight.lean`, `build_hoare.py`, `survey_basis_rows.py`, `SurveyPaperContracts.lean`.
   - formalrv-46, 9 references in 5 files: `ppmc.ml`, `progc.ml`, `ToCirc.lean`, `CallInv.lean`, `PROG_TO_QPPM_PASSES.md`.
   - formalrv-45, 2 references in 2 files: `check_prover_certificates.py`, cited in `QEC_TO_SYS_PASSES.md` and the handoff.

   All 46 are comments or citations, not run-time paths. Either apply the move after these claims are released, or apply it now, leave those citations stale and rewrite them when each claim ends. The list is `refs.tsv` filtered on the `claimed` column.
2. **Hash-linked evidence records.** The self-edits change the bytes of `audit_ge2021_data_capacity.py`, `audit_ge2021_qec_input.py` and `ge2021_synthesis.py`, and the move changes the path key of `ge2021_tables.py`. As a result, `FormalRV/Audit/Resource/PaperInputs/GE2021/{FullDataCapacity/AUDIT,QEC_INPUT_AUDIT}.json`, `Resource/Reports/RESOURCE_CONTINUATION.json` and `GidneyEkera2021/Resource/Reports/EXPONENT_BOUNDARIES_AUDIT.json` go stale. Re-run those audits in the same change. The DesignReview_2026_09_04 records are historical and should stay frozen. The proof-build cache family stays for this reason.
3. **Generated banners.** `gen_clifford_t_words.py`, `print_ge2021.lean`, `print_qec_program.lean`, `EmitShorProgram.lean` and `EmitGidneyPrograms.lean` write their own path into generated files (`compiler/lib/clifford_t_words.ml`, `docs/GE2021_PROGRAM.md`, and others). Rewrite the banner in both places in the same commit, or regeneration will show a diff.
4. **Python package form.** `scripts/` has no `__init__.py`, so `scripts.vm_audits.audit_x` resolves as a namespace package; this is the same mechanism that `scripts.audit_x` relies on today. Do not add an `__init__.py` to only some folders.
5. **Untracked callers.** 23 references are in untracked files (for example `check_paper_generation.py`, some FormalRV audit files). `git mv` and HEAD-based staging do not see them, so rewrite them in the working tree only.
6. **CI.** 13 workflow steps change path (12 in `lean_action_ci.yml`, 1 in `docs.yml`), plus `CODEOWNERS`. Run the CI guards locally from their new paths before committing.

## Procedure (when applied)

1. Wait for the claims above to be released, or accept stale citations in the claimed files.
2. Extend `move.py` with a non-Lean mode: Python module names, a wider file scope (FormalRV/docs, JSON/MD, Lean comments and strings, CODEOWNERS), a backtick/colon/period boundary, and skipping claimed referrers.
3. Apply `mapping.tsv`, then the 105 self-edits (regex script), the 8 hand edits and the code-map pattern rewrite.
4. Re-run `audit_ge2021_data_capacity`, `audit_ge2021_qec_input` and `check_exponent_boundaries` so their records are fresh. Then run the CI guards from their new paths, `python -m unittest discover -s scripts/tests -p test_sysprog_specs.py`, the ftq_vm tests that import `scripts.vm_audits.*`, and `python scripts/check_audit_layout.py` (which stays at its path).
5. Rebuild the code map and update `docs/codemap/areas.json` (the components become one per folder).
