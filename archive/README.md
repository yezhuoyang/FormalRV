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

The `QParamSpecPPM` modules this lane consumed stay in place: the live pass layer and `scripts/EmitQppmExamples.lean` still import some of them.
