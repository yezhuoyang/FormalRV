import FormalRV.Compile.Lowering.Scoped.Choice.ScopedChoiceContext

/-!
# Runtime guards under sparse scoped replay

This module handles runtime guards with sparse incoming and outgoing reservations. `taken` keeps the
sparse invariant through a taken branch, and `skipped` shows that a skipped branch advances to the
decoded preparation ceiling while retaining the original active ports and records.
-/

namespace FormalRV.Compile.ScopedSparseGuard

open ScopedSparseReplay (Invariant boundary staticCursor)

theorem taken (valid : Invariant cfg offset above env ctx after cursor)
    (portShape : after.position.bindings.ports = newerPorts ++ before.position.bindings.ports)
    (recordShape : after.records.exports = newerRecords ++ before.records.exports) :
    Invariant cfg offset above env ctx (ScopedGuardReturn.close before after) cursor :=
  ⟨valid.bound, ScopedGuardReturn.taken valid.exact portShape recordShape⟩

theorem skipped (valid : Invariant cfg offset above env ctx before cursor) (amount : Nat)
    (ordered : boundary env offset before ≤ boundary env offset after)
    (bounded : cursor.reserved + amount ≤ boundary env offset after) :
    Invariant cfg offset above env ctx (ScopedGuardReturn.close before after)
      (DynamicPreparationMatch.reserve cursor amount) := by
  let count := boundary env offset after - boundary env offset before
  have growth : env.eval after.position.bindings.next =
      env.eval before.position.bindings.next + count := by
    dsimp [boundary] at ordered ⊢
    dsimp [count, boundary]
    omega
  have dense := ScopedGuardReturn.skipped valid.exact count growth
  apply ScopedSparseReplay.of_dense dense
  refine ⟨?_, rfl⟩
  change cursor.reserved + amount ≤ boundary env offset before + count
  dsimp only [count]
  omega

#verify_clean taken
#verify_clean skipped

end FormalRV.Compile.ScopedSparseGuard
