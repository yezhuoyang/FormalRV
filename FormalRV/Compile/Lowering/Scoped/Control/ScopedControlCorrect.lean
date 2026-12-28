import FormalRV.Compile.Lowering.Scoped.Placed.PlacedControlReplay

/-!
# Source replay and moved decoding of scoped control

This module defines `Lowered.replay`: the same accepted recursive receipt constructs source replay
and exact moved target decoding. Nested guards use generated histories on both taken and skipped
branches.
-/

namespace FormalRV.Compile.ScopedControlLowering

open FormalRV.QParamQEC.Syntax (Prog Gadget)
open GuardedPreparationCursor (Cursor)
open DynamicPreparationMatch (spine)

noncomputable def Lowered.replay (d : Lowered cfg depth before source output)
    (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    SourceComposition.Derivation cfg.code decls gadgets fuel ctx source cursors
      (spine (d.tree offset above env)) (d.execute offset above env cursors) := by
  exact PlacedControlReplay.replay d cursors valid resources
    (PlacedAllocation.of_scoped allocated imports fresh) fresh data positive rounds conditions

#verify_clean Lowered.replay

end FormalRV.Compile.ScopedControlLowering
