import FormalRV.Compile.Lowering.Scoped.ScopedResourceContext

/-!
# Scoped context of embedded data placement

This module composes source offsets for embedded data placement while retaining the scoped ancilla, record and
resource context (`enter`, `resources_enter`); return restores only the caller's data placement (`leave`,
`resources_leave`).
-/

namespace FormalRV.Compile.ScopedEmbeddingContext

theorem enter (valid : ScopedCursorContext.Invariant cfg offset above env ctx state cursor)
    (indexed : SourceIndex.lower sourceOffset = some index) :
    ScopedCursorContext.Invariant (cfg.embedded index) offset above env
      (ctx.embedded sourceOffset) state cursor := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, ?_, valid.scope.ports⟩,
    valid.records, valid.reserved, valid.family, valid.data⟩
  simpa only [LocalLowering.Config.embedded, TranslationValidation.Environment.eval,
    nexpr_eval, valid.scope.index _ _ _ _ _ _ _ indexed] using!
    AffinePlacement.embedded ctx (env.eval cfg.base) sourceOffset valid.scope.placement

theorem leave
    (valid : ScopedCursorContext.Invariant (cfg.embedded index) offset above env
      (ctx.embedded sourceOffset) state cursor)
    (placed : AffinePlacement.AtBase ctx (env.eval cfg.base)) :
    ScopedCursorContext.Invariant cfg offset above env ctx state cursor :=
  ⟨⟨valid.scope.scalars, valid.scope.arrays, placed, valid.scope.ports⟩,
    valid.records, valid.reserved, valid.family, valid.data⟩

theorem resources_enter (valid : ScopedResourceContext.Invariant cfg env offset state cursor)
    (index) : ScopedResourceContext.Invariant (cfg.embedded index) env offset state cursor :=
  ⟨valid.recordCeiling, valid.physicalFloor, valid.recordFloor, valid.syndromeFloor, valid.names⟩

theorem resources_leave
    (valid : ScopedResourceContext.Invariant (cfg.embedded index) env offset state cursor) :
    ScopedResourceContext.Invariant cfg env offset state cursor :=
  ⟨valid.recordCeiling, valid.physicalFloor, valid.recordFloor, valid.syndromeFloor, valid.names⟩

#verify_clean enter
#verify_clean leave
#verify_clean resources_enter
#verify_clean resources_leave

end FormalRV.Compile.ScopedEmbeddingContext
