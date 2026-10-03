import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent

/-! ★ RETIRED WRAPPER (2026-09-16).  The two constant-adder rows `addConstNoCarry` and
`conditionalAddPNC` are coherent, spectator-scoped rows AT THEIR PLACEMENT now
(`∀ base < dim . ∀α .` over `Σ z < 2^dim …`), bound and proved in `HoareConstAddCoherent` from
the lowered bodies (`prep ; gidneyAddNoCarry ; prep` at the offset).  The former `block` here —
a `Block` of the command at offset `0` through the child-contract chain — no longer exists: the
placement binder makes a one-command `Block` false at every other placement, so the row is
stated one placement at a time (`HoareConstAddCoherent.placed`, `placed_row`).  This module
keeps the names its consumers cite. -/

namespace FormalRV.Audit.Gidney2025.HoareConstAddSource

export HoareConstAddCoherent (constRow maskedRow row source_fields binders_shape outcomes_shape
  PlacedRow placed placed_row parsed_const_at parsed_masked_at)

end FormalRV.Audit.Gidney2025.HoareConstAddSource
