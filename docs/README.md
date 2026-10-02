# Repository documentation

The root keeps the project entry points and [machine specification](../MachineSpectable.md).
Paper programs and their categorized proofs are in the [Audit index](../FormalRV/Audit/README.md).

| Subject | Documents |
|---|---|
| Architecture and vocabulary | [Architecture](reference/ARCHITECTURE.md), [glossary](reference/GLOSSARY.md), [API index](reference/API_INDEX.md) |
| System model | [System design](design/SYSTEM_LAYER_DESIGN.md), [assumptions and evidence](design/SYSTEM_MODEL_ASSUMPTIONS.md) |
| QEC language | [QEC surface design](design/QEC_SURFACE_DESIGN.md) |
| Record-parity guard | [Design and adoption status](design/RECORD_PARITY_GUARD.md) (Lean, compiler and VM installed 2026-09-29) |
| Symbolic arithmetic | [Symbolic arithmetic plan](design/SYMBOLIC_ARITHMETIC_PLAN.md) (2026-09-21, plan only) |
| Maintenance | [Technical debt](maintenance/TECHNICAL_DEBT.md), [cleanup record](maintenance/CLEANUP_2026-09-19.md), [consolidation record 2026-09-29](maintenance/CONSOLIDATION_2026-09-29.md), [Gidney2025 closure record 2026-09-30](maintenance/GIDNEY2025_CLOSURE_2026-09-30.md), [Gidney2025 compile handoff 2026-10-01](maintenance/GIDNEY2025_COMPILE_HANDOFF_2026-10-01.md) |
| Historical design decisions | [Refactoring notes](history/refactoring) |

The documents retain their original dates and scope; older plans are historical,
not statements that every proposed change or paper theorem is complete.

Referenced numerical checks previously kept in `.recycle_design` now live in
[`scripts/validation/legacy`](../scripts/validation/legacy/README.md). Their old
paths may still appear in historical Lean docstrings, whose source bytes were preserved.
The Gidney2025 paper's cost-model repository is under
`Library/2505.15917/software/gidney2025-code`.
