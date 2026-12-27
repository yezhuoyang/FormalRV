import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay
import FormalRV.Compile.Lowering.Walk.EnvironmentTransport

/-!
# Extensional environment transport for scoped lowering

This module proves that extensional environment transport preserves scoped origins, retained record families,
allocation ledgers and the local conditions used by the common compiler: `Equivalent.family_context`,
`Equivalent.families`, `Equivalent.scoped`, `Equivalent.scoped_sparse`, `Equivalent.scoped_resources`,
`Equivalent.allocated`, `Equivalent.imports`, `Equivalent.ground_target`, `Equivalent.scoped_leaf`,
`Equivalent.scoped_sequence` and `Equivalent.scoped_conditions`.
-/

namespace FormalRV.Compile.EnvironmentTransport

theorem Equivalent.family_context (h : Equivalent a b) (family : RecordFamilies.Family) :
    family.context a = family.context b := by
  simp only [RecordFamilies.Family.context, h.eval, h.scalars, h.arrays]

theorem Equivalent.family_represents (h : Equivalent a b) (entry : RecordFamilies.Export) :
    RecordFamilies.Represents a entry writes ↔ RecordFamilies.Represents b entry writes := by
  cases entry <;> simp only [RecordFamilies.Represents, RecordFamilies.Known,
    RecordFamilies.writes, SymbolicRecordLookup.writes, h.eval, h.band, h.family_context]

theorem Equivalent.families (h : Equivalent a b) :
    RecordFamilies.Tracks a entries active ↔ RecordFamilies.Tracks b entries active := by
  simp only [RecordFamilies.Tracks, h.family_represents]

theorem Equivalent.scoped (h : Equivalent a b)
    (valid : ScopedCursorContext.Invariant cfg offset above a ctx state cursor) :
    ScopedCursorContext.Invariant cfg offset above b ctx state cursor := by
  refine ⟨⟨valid.scope.scalars.trans h.scalars, valid.scope.arrays.trans h.arrays, ?_,
    h.ports.mp valid.scope.ports⟩, h.families.mp valid.records, ?_, valid.family, valid.data⟩
  · simpa only [h.eval] using! valid.scope.placement
  · simpa only [h.eval] using! valid.reserved

theorem Equivalent.scoped_sparse (h : Equivalent a b)
    (valid : ScopedSparseReplay.Invariant cfg offset above a ctx state cursor) :
    ScopedSparseReplay.Invariant cfg offset above b ctx state cursor := by
  refine ⟨by simpa only [ScopedSparseReplay.boundary, h.eval] using! valid.bound, ?_⟩
  simpa only [ScopedSparseReplay.staticCursor, ScopedSparseReplay.boundary, h.eval]
    using! h.scoped valid.exact

theorem Equivalent.scoped_resources (h : Equivalent a b)
    (valid : ScopedResourceContext.Invariant cfg a offset state cursor) :
    ScopedResourceContext.Invariant cfg b offset state cursor := by
  refine ⟨?_, ?_, ?_, ?_, valid.names⟩
  · simpa only [ScopedResourceWindows.bases, h.eval] using! valid.recordCeiling
  · simpa only [ScopedResourceWindows.bases, h.eval, h.physical] using! valid.physicalFloor
  · simpa only [ScopedResourceWindows.bases, h.eval, h.record] using! valid.recordFloor
  · simpa only [ScopedResourceWindows.bases, h.eval, h.syndrome] using! valid.syndromeFloor

theorem Equivalent.allocated (h : Equivalent a b)
    (valid : ScopedAllocationContext.Allocated a above depth state) :
    ScopedAllocationContext.Allocated b above depth state := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [OriginAllocationLedger.Covers, h.eval] using! valid.covered
  · simpa only [OriginAllocationLedger.Separated, h.band] using! valid.separated
  · simpa only [h.eval] using! valid.room

theorem Equivalent.imports (h : Equivalent a b)
    (valid : OriginAllocationLedger.Imports a above base ledger) :
    OriginAllocationLedger.Imports b above base ledger := by
  simpa only [OriginAllocationLedger.Imports, h.eval] using! valid

theorem Equivalent.ground_target (h : Equivalent a b) (target) :
    TranslationValidation.groundTarget a target = TranslationValidation.groundTarget b target := by
  apply congrArg (fun f ↦ target.map f)
  funext factor
  simp only [TranslationValidation.groundFactor, h.eval]

theorem Equivalent.scoped_leaf (h : Equivalent a b) (op : LocalLowering.Op) :
    ScopedLeafReplay.Conditions cfg a offset above decls op ↔
      ScopedLeafReplay.Conditions cfg b offset above decls op := by
  cases op with
  | measure target reg index =>
      constructor <;> intro valid
      · exact ⟨valid.nonempty, valid.declared, h.ground_target _ ▸ valid.commuting⟩
      · exact ⟨valid.nonempty, valid.declared, (h.ground_target _).symm ▸ valid.commuting⟩
  | rotation spec =>
      dsimp only [ScopedLeafReplay.Conditions, ScopedRotationReplay.Conditions]
      exact h.conditions _
  | prepare | frame | conditional => rfl

theorem Equivalent.scoped_sequence (h : Equivalent a b)
    (d : ScopedSequenceRecords.Lowered cfg depth before source output) :
    d.Conditions a offset above decls ↔ d.Conditions b offset above decls := by
  induction d with
  | nop | conditional => rfl
  | familyConditional scope result =>
      simp only [ScopedSequenceRecords.Lowered.Conditions, SymbolicSelectorRange.Holds, h.eval]
  | leaf result plain => exact h.scoped_leaf result.op
  | seq x y ix iy => exact and_congr ix iy

theorem Equivalent.scoped_conditions (h : Equivalent a b)
    (d : ScopedControlLowering.Lowered cfg depth before source output) :
    d.Conditions a offset above decls ↔ d.Conditions b offset above decls := by
  induction d with
  | sequence body => exact h.scoped_sequence body
  | embed indexed body ih | guard indexed selected body ih => exact ih
  | seq x y ix iy => exact and_congr ix iy

#verify_clean Equivalent.family_context
#verify_clean Equivalent.family_represents
#verify_clean Equivalent.families
#verify_clean Equivalent.scoped
#verify_clean Equivalent.scoped_sparse
#verify_clean Equivalent.scoped_resources
#verify_clean Equivalent.allocated
#verify_clean Equivalent.imports
#verify_clean Equivalent.ground_target
#verify_clean Equivalent.scoped_leaf
#verify_clean Equivalent.scoped_sequence
#verify_clean Equivalent.scoped_conditions

end FormalRV.Compile.EnvironmentTransport
