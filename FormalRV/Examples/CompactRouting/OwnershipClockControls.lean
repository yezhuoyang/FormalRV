import FormalRV.QParamSpecSys.SourceAssembly.SourceOwnershipClock

/-! Exact boundary controls for the canonical whole-call exclusion relation. -/
namespace FormalRV.Examples.CompactRouting.OwnershipClockControls
open QParamSpecSys SourceOwnership SourceOwnershipClock

def owner : Region := ⟨100, 200, [⟨.data, 0⟩], true⟩
def releaseAt (time : Nat) : Region := ⟨time, time, [⟨.data, 0⟩], false⟩

theorem release_after_enter_rejected (delta : Nat) :
    compatible (region delta owner) (region delta (releaseAt 100)) = false := by
  rw [compatible_clock]
  decide +kernel

theorem release_before_enter_allowed (delta : Nat) :
    compatible (region delta (releaseAt 100)) (region delta owner) = true := by
  rw [compatible_clock]
  decide +kernel

theorem release_at_return_allowed (delta : Nat) :
    compatible (region delta owner) (region delta (releaseAt 200)) = true := by
  rw [compatible_clock]
  decide +kernel

theorem release_before_return_rejected (delta : Nat) :
    compatible (region delta owner) (region delta (releaseAt 199)) = false := by
  rw [compatible_clock]
  decide +kernel

#verify_clean release_after_enter_rejected
#verify_clean release_before_enter_allowed
#verify_clean release_at_return_allowed
#verify_clean release_before_return_rejected

end FormalRV.Examples.CompactRouting.OwnershipClockControls
