import FormalRV.Compile.FileCertificate.CursorReachability
import FormalRV.Examples.CompilerExport.CursorResourceSelectionControls
import FormalRV.Compile.Preparation.MagicStatePermutation
import FormalRV.Compile.Register.Signed.SignedResourceOrder

/-! Sparse preparation, repeated destination overwrite, and a skipped allocation band all
use cursor receipts generated from the same actual declared inventory. -/
namespace FormalRV.CompilerArtifactTests.CursorRebindingControls

open FormalRV.Compile InventoryResourceChartControls CursorResourceSelectionControls

theorem t_band : PreparationDeliveryLayout.check code 9 place inventory
    .tState ports.family (ports.band .tState) = true := by decide +kernel

def first := CursorRebinding.certificate t_band cursor (by decide +kernel) 7 fresh

theorem y_band : PreparationDeliveryLayout.check code 9 place inventory .yState
    (ports.bind .tState 7).family ((ports.bind .tState 7).band .yState) = true := by
  decide +kernel

def second := CursorRebinding.certificate y_band first (by decide +kernel) 7
  (CursorFreshness.bind fresh .tState 7)

theorem sparse_first : first.mapping 9 = some ⟨4, by decide +kernel⟩ := by decide +kernel

theorem overwrite_latest : second.mapping 9 = some ⟨0, by decide +kernel⟩ := by decide +kernel

theorem data_unchanged : second.mapping 0 = cursor.mapping 0 := by decide +kernel

theorem holes_unchanged : second.mapping 5 = none := by decide +kernel

theorem generated_after_overwrite :
    (CursorLogicalLayout.generate code 2 10 inventory
      ((ports.bind .tState 7).bind .yState 7)).isOk = true :=
  CursorObservationFamily.generate_complete second

def before : GuardedPreparationCursor.Cursor :=
  { addressing := ports.addressing, family := ports.family, reserved := ports.next }

theorem ready : CursorReachability.Available code 2 10 inventory before := ⟨fresh, ⟨cursor⟩⟩

theorem skipped_ready : CursorReachability.Available code 2 10 inventory
    (DynamicPreparationMatch.reserve before 20) := CursorReachability.reserved ready 20

theorem skipped_mapping :
    (DynamicPreparationMatch.reserve before 20).ports.addressing = before.ports.addressing := rfl

theorem joint_ccz_order (i : Fin 8) :
    PreparationExecution.ket .cczState
        (SystemTensorPermutation.basisPerm (Equiv.swap (0 : Fin 3) 2) i) =
      PreparationExecution.ket .cczState i := MagicStatePermutation.ket_invariant _ _ _

theorem joint_ccz_block_order (hidden : SignedResourceChart.Hidden 2 .cczState) (i : Fin 8) :
    PreparationExecution.ket .cczState
        (SignedResourceOrder.read (by decide +kernel) .cczState
          (SignedResourceChart.logical (by decide +kernel) .cczState (hidden, i))) =
      PreparationExecution.ket .cczState i := SignedResourceOrder.named_ket _ _ _ _

#verify_clean joint_ccz_block_order
#verify_clean t_band
#verify_clean first
#verify_clean y_band
#verify_clean second
#verify_clean sparse_first
#verify_clean overwrite_latest
#verify_clean data_unchanged
#verify_clean holes_unchanged
#verify_clean generated_after_overwrite
#verify_clean ready
#verify_clean skipped_ready
#verify_clean skipped_mapping
#verify_clean joint_ccz_order

end FormalRV.CompilerArtifactTests.CursorRebindingControls
