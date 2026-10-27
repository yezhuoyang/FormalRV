import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent

/-!
# Constant-adder rows under their consumers' names

This module re-exports from `HoareConstAddCoherent` the names its consumers cite: `constRow`, `maskedRow`,
`row`, `source_fields`, `binders_shape`, `outcomes_shape`, `PlacedRow`, `placed`, `placed_row`,
`parsed_const_at` and `parsed_masked_at`. The rows of `addConstNoCarry` and `conditionalAddPNC` are
coherent, spectator-scoped rows at their placement (`∀ base < dim . ∀α .` over `Σ z < 2^dim …`), proved
there from the lowered bodies. Because the placement binder makes a one-command `Block` false at every other
placement, the row is stated one placement at a time.
-/

namespace FormalRV.Audit.Gidney2025.HoareConstAddSource

export HoareConstAddCoherent (constRow maskedRow row source_fields binders_shape outcomes_shape
  PlacedRow placed placed_row parsed_const_at parsed_masked_at)

end FormalRV.Audit.Gidney2025.HoareConstAddSource
