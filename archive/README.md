# Archive

Retired lanes, kept for provenance only. Nothing here is built, imported or maintained, and the code map does not index it.

Rules:

- Do not import from, extend or copy code out of `archive/`. If something here is needed again, port it into the live tree as a reviewed change and delete it here.
- A lane moves here only with the owner's (or the user's) approval, after its live references are rehomed. Record the move in the table below.
- Delete a lane outright when nothing cites it any more.

| Lane | Retired | Why | Still cited by |
|---|---|---|---|
| `CompilationApproximation_2026_09_05` | 2026-10-03 | The Sept 5-22 `.prog -> .qppm` "reusable compilation with approximation" review: 760 Lean modules outside every build target (several no longer compile), 234 JSON and 63 Markdown records. Superseded by the verified pass chain in `FormalRV/Descent/Passes`. User decision of 2026-10-02 (`docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md`, phase 4). | `scripts/CheckReverseArtifact.lean` (one text fixture); history documents under `docs/` and `FormalRV/Audit/DesignReview_2026_09_04` cite the old path |
| `Gidney2025_Surface25` | 2026-10-03 | The old Surface25 system-resource proofs of the Gidney 2025 lane (`FormalRV/Audit/Gidney2025/Resource/System/Surface25`, 57 files): untracked since 09-19, in no build target, three modules broken (`LocalSource` uses the removed `QEC.Parametric.IdxExpr.eval`; `PhysicalChecks` and `BorrowedData` crash). Retired on the word of the lane owner (formalrv-0e). The 37 off-build `QParamSpecSys` modules it consumed stay. | `FormalRV/Audit/Resource/Reports/LAYOUT*` and the Examples `GuardedNamedPorts`/`ScalableResourceBounds` READMEs (history) |
| `broken_2026_10_03` | 2026-10-03 | 77 modules that failed in a build target and that no session claimed in the claims round, plus the 71 modules that import them (they could not build either). List and first errors: `docs/maintenance/BROKEN_MODULES_2026-10-03.md`. Also `scripts/ReviewQecExamples.ps1` (release driver of the retired export fixtures) and `scripts/DumpGE2021Coherent.lean`. | the claims sheet and `docs/codemap/findings.json` |
| `probes_2026_10_03` | 2026-10-03 | 47 one-off probe and census scripts from `scripts/` (Probe*, Census*, ge_probe_*, Adv*, ...) that nothing references: no script, test, CI step, document or Lean file names them (re-checked against the whole tracked tree on 2026-10-03). 22 other probes stay in `scripts/` because Lean docstrings cite them as the measurement behind a claim. | nothing |
| `stale_dirs_2026_10_03` | 2026-10-03 | `FormalRV/Codegen` (a README and three Python scripts for QASM emitters whose Lean modules were deleted earlier) and `FormalRV/NumberTheory` (only a README describing files that no longer exist). No Lean code; nothing runs the scripts. | stale prose in `FormalRV/Arithmetic/{Cuccaro,ObliviousRunwayAdder,Windowed}/README.md` |
| `dead_qparamspecppm_2026_10_04` | 2026-10-04 | 244 `FormalRV/QParamSpecPPM` modules (about 22,500 lines; five more of the dead set stay because formalrv-46 has uncommitted work in three of them and they import the other two) that formed a closed dead set: nothing outside the set imports any of them, none is in any build target, no session claims one, and no script, test, CI step or document outside the folder names one. Mostly the production-compiler certificate framework (Certified*, Cited*, Scoped*, Backward*, Closed*) whose only consumer was the retired CompilationApproximation lane. | nothing |

The `QParamSpecPPM` modules this lane consumed stay in place: the live pass layer and `scripts/EmitQppmExamples.lean` still import some of them.
