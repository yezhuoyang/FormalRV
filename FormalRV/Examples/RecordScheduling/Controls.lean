import FormalRV.Examples.RecordScheduling.Channels

/-! Record-dependence controls for the actual fixture. Distinct register namespaces remain
distinct even at the same numeric index. A producer changes the entry guard, so its crossing
cannot use the disjoint-record theorem. These controls do not change the resource trace. -/

namespace FormalRV.Examples.RecordScheduling.Controls

open FormalRV.QParamSpecSys FormalRV.System.SysProg
open RecordChannelSchedule RecordChannelPrimitives Channels

private instance : NeZero Fast.raw.length := ⟨by decide +kernel⟩

theorem producer_and_frame_share_record :
    ¬ List.Disjoint (ScheduledResources.recordKeys Fast.program.env (Fast.raw.get 2))
      (ScheduledResources.recordKeys Fast.program.env (Fast.raw.get 5)) := by
  change ¬ List.Disjoint [(CReg.c, 0)] [(CReg.c, 0)]
  simp

theorem unrelated_measurement_is_separate :
    List.Disjoint (ScheduledResources.recordKeys Fast.program.env (Fast.raw.get 3))
      (ScheduledResources.recordKeys Fast.program.env (Fast.raw.get 5)) := by
  change List.Disjoint [(CReg.syndrome, 0)] [(CReg.c, 0)]
  simp

theorem undeclared_selector_refused :
    (CReg.syndrome, 0) ∉ Protocol.recordKeys Fast.program.env (Fast.raw.get 5).reads := by
  decide +kernel

/-- A shared producer invalidates guard stability, independently of quantum commutation. -/
theorem producer_changes_guard :
    RecordChannelSchedule.read ((branch (true, false) 2).update (fun _ _ ↦ false)) (.c, 0) ≠
      RecordChannelSchedule.read (fun _ _ ↦ false) (.c, 0) := by
  change true ≠ false
  decide

#verify_clean producer_and_frame_share_record
#verify_clean unrelated_measurement_is_separate
#verify_clean undeclared_selector_refused
#verify_clean producer_changes_guard

end FormalRV.Examples.RecordScheduling.Controls
