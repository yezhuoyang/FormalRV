# Logical placement and surface-code layouts

This subsystem maps logical operations to patches, merges and layouts, with schedule and physical-extraction connections.

## A small example

Two logical measurements may commute yet share a patch. Their algebra permits swapping order; their concrete placement can still prevent simultaneous execution.

Layout validity, logical semantics and finite-machine admission are different checks. A rendered diagram is explanatory evidence, not a resource certificate.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [PhysicalCompile.lean](PhysicalCompile.lean)
- [MagicMerge.lean](MagicMerge.lean)
- [GlobalIndex.lean](GlobalIndex.lean)
- [Labeling.lean](Labeling.lean)
