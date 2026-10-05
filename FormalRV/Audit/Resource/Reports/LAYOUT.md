# Audit organization: 2026-09-19

The three active paper roots now contain only program-format files and the
`Resource` and `Semantic` directories. Proofs are categorized by subject and
each branch has a Markdown index. The same two-branch convention is used for
the Vanilla reference and the other paper-note folders.

990 existing files were moved, including 893 Lean modules. No proof declaration
names or theorem bodies were changed. Imports and source paths were updated;
declaration namespaces intentionally retain their previous names. The exact
[relocation map](LAYOUT_MIGRATION.json) supports lookup by the previous path.

Shared physical inputs, machine profiles and component VM reports are under
`Audit/Resource/PaperInputs`. Surface-25 proof modules now belong to
`Gidney2025/Resource/System/Surface25`. Shared Hoare rules are under
`Audit/Semantic/Shared`. The named compiler/design review collections retain
their existing internal organization and are linked from the main index.

## Checks

- Layout check: all eight paper/reference directories pass; all Audit imports
  and parsed-source paths resolve.
- [Relocation integrity](LAYOUT_VALIDATION.json): 6,019 Lean files match their
  prior bytes after reversing only path/import edits; 5,838 import lists retain
  the same dependency edges after module relocation.
- 1,127 program artifacts retain their prior contents. The only path edit is
  the relative `use` directive in the moved GE2021 readout-contract input.
- 108 current navigation indexes have no broken local links.
- Comment-policy check: no `#` comments in authored program artifacts.
- The 12 paper-architecture, scale and code-construction tests pass.
- `scripts/build/build_hoare.py --list` resolves 139 source-binding refresh targets
  through the relocated Hoare entry point.

A targeted Lake build expanded into rebuilding shared framework dependencies
and was stopped. A direct GE2021 binding check could not run because the Grover
GadgetSpec dependency's compiled object was missing. Neither attempt is reported
as a successful Lean check; no full Lean rebuild was completed.

## Separate generation discrepancies

The [read-only generation check](GENERATION_STATUS.json) fails on all three
stored QPPM snapshots and on the stored GE2021 QEC preparation. Differences
include resource/specification fields and the GE2021 `cPrepMasked` data extent.
Those artifacts were preserved during organization, so existing hash-bound
results still refer to the same program bytes. They must not be described as
reproduced outputs of the current OCaml compiler.

The GE2021 input-audit script now reads layout obligations from compiler
diagnostics, respecting the comment-free artifact policy. Its rerun stops at
the QEC byte-comparison discrepancy before VM execution. Previously saved
reports are not replaced by a passing result.

Reproduce the layout check with `python scripts/check_audit_layout.py` and the
generation check with `python scripts/check_paper_generation.py`. Generation
comparison never overwrites existing proof inputs. Reconciliation of the
compiler outputs and their downstream certificates remains separate work.
