# Shared semantic audits

[Audit index](../README.md)

Cross-paper proof composition is grouped under `Shared`:

- [Composition](Shared/Composition): Hoare entry point, specification binding and validation rules.
- [Arithmetic](Shared/Arithmetic): swap and phase-product contracts.
- [Readout](Shared/Readout): measurement outcomes, success events and probability claims.
- [Preparation](Shared/Preparation): shared preparation boundaries.
- [Reports](Reports): earlier chain status, handoffs and the previous audit overview.

Paper-specific proofs live under each paper's `Semantic` directory. Module paths
changed during organization; declaration namespaces are intentionally preserved.
Historical reports are not current proof-completion certificates.

<!-- gidney-frames-install-20260928 -->
September 28: `HoareSwapFullRow` proves the Gidney2025 full-register `accYSwapG` row from
the three parsed `cxCascade` rows and gives its caller cell reading (`swap_frame`);
`HoareSwapContracts.gidney_block`/`gidney_parsed` (the narrow row) were removed and
`HoareSwapCells.gidney_cells` keeps its statement, read from the new row.
<!-- /gidney-frames-install-20260928 -->

- [HoareSwapFullRow](Shared/Arithmetic/Swap/HoareSwapFullRow.lean)
- [HoareSwapSpectatorChain](Shared/Arithmetic/Swap/HoareSwapSpectatorChain.lean)
