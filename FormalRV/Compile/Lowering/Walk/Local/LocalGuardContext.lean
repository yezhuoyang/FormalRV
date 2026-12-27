import FormalRV.Compile.Lowering.Walk.GuardExports
import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringGrowth

/-!
# Compiler context at a retained guard's exit

This module constructs the compiler context at a retained guard's exit (`closeGuard`). Only the new export
prefix is uncertain (`close_ports`, `close_records`); allocation cursors advance equally on both outcomes
(`Invariant.close_taken`, `Invariant.close_skipped`).
-/

namespace FormalRV.Compile.LocalLowering

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

def closeGuard (before after : State) : State :=
  { after with bindings := { after.bindings with
    ports := (after.bindings.ports.take
      (after.bindings.ports.length - before.bindings.ports.length)).map GuardExports.port ++
        before.bindings.ports
    records := (after.bindings.records.take
      (after.bindings.records.length - before.bindings.records.length)).map GuardExports.record ++
        before.bindings.records } }

theorem close_ports (shape : after.bindings.ports = newer ++ before.bindings.ports) :
    (closeGuard before after).bindings.ports =
      newer.map GuardExports.port ++ before.bindings.ports := by simp [closeGuard, shape]

theorem close_records (shape : after.bindings.records = newer ++ before.bindings.records) :
    (closeGuard before after).bindings.records =
      newer.map GuardExports.record ++ before.bindings.records := by simp [closeGuard, shape]

theorem Invariant.close_taken (valid : Invariant cfg env ctx result.after cursor)
    (extension : Growth env before result) :
    Invariant cfg env ctx (closeGuard before result.after) cursor := by
  obtain ⟨newPorts, portShape⟩ := extension.ports
  obtain ⟨newRecords, recordShape⟩ := extension.records
  refine { valid with bindings := ⟨⟨valid.bindings.scope.scalars, valid.bindings.scope.arrays,
    valid.bindings.scope.placement, ?_⟩, ?_, valid.bindings.reserved⟩ }
  · rw [close_ports portShape]
    exact GuardExports.ports_taken (by simpa only [portShape] using! valid.bindings.scope.ports)
  · rw [close_records recordShape]
    exact GuardExports.records_taken (by simpa only [recordShape] using! valid.bindings.records)

theorem Invariant.close_skipped (valid : Invariant cfg env ctx before cursor)
    (extension : Growth env before result)
    (ordered : ReservationTraversal.Ordered (bases env before) (bases env result.after)) :
    Invariant cfg env ctx (closeGuard before result.after)
      (DynamicPreparationMatch.reserve cursor result.reservations) := by
  obtain ⟨newPorts, portShape⟩ := extension.ports
  obtain ⟨newRecords, recordShape⟩ := extension.records
  refine ⟨⟨⟨valid.bindings.scope.scalars, valid.bindings.scope.arrays,
    valid.bindings.scope.placement, ?_⟩, ?_, ?_⟩,
    valid.family, valid.dataFamily, ?_, ?_, ?_, ?_, valid.names⟩
  · rw [close_ports portShape]
    exact GuardExports.ports_skipped newPorts valid.bindings.scope.ports
  · rw [close_records recordShape]
    exact GuardExports.records_skipped newRecords valid.bindings.records
  · change env.eval result.after.bindings.next = cursor.reserved + result.reservations
    rw [extension.reserved, valid.bindings.reserved]
  · intro pair member
    exact (valid.recordCeiling pair member).trans ordered.2.1
  · intro pair member
    exact (valid.physicalFloor pair member).trans ordered.1
  · intro pair member
    exact (valid.syndromeFloor pair member).trans ordered.2.2.1
  · intro pair member
    exact (valid.recordFloor pair member).trans ordered.2.1

#verify_clean close_ports
#verify_clean close_records
#verify_clean Invariant.close_taken
#verify_clean Invariant.close_skipped

end FormalRV.Compile.LocalLowering
