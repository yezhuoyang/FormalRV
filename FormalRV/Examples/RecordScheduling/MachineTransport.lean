import FormalRV.Examples.RecordScheduling.Feedback

/-! Reuse quantum/record contracts across the second actual machine-dependent artifact.
Both files have independent machine/resource admission; exact opcode, operands, metadata and
record footprints are checked here before transporting the same primitive interpretation. -/

namespace FormalRV.Examples.RecordScheduling.MachineTransport

open FormalRV.QParamSpecSys FormalRV.System.SysProg
open RecordChannelSchedule RecordChannelComposition Channels

theorem same_body : Fast.raw.map (fun op ↦ { op with startAt := ⟨.lit 0, .ns⟩ }) =
    Slow.raw.map (fun op ↦ { op with startAt := ⟨.lit 0, .ns⟩ }) := by decide +kernel

theorem same_records (i : Fin Slow.raw.length) :
    ScheduledResources.recordKeys Fast.program.env (Fast.raw.get i) =
      ScheduledResources.recordKeys Slow.program.env (Slow.raw.get i) := by
  revert i
  decide +kernel

theorem same_position (i : Fin Slow.raw.length) :
    (Fast.schedule.position i).val = (Slow.schedule.position i).val := by
  revert i
  decide +kernel

noncomputable def branch (outcomes : Bool × Bool) (i : Fin Slow.raw.length) :
    Local Slow.program.env (Slow.raw.get i) 2 :=
  reframe (Channels.branch outcomes i) (same_records i)

theorem complete_instrument (state : State 2) :
    (fun outcomes ↦ Slow.schedule.order.foldl (fun s i ↦ (branch outcomes i).run s) state) =
      (fun outcomes ↦ (List.finRange Slow.raw.length).foldl
        (fun s i ↦ (branch outcomes i).run s) state) := by
  funext outcomes
  apply scheduled_inversions Slow.schedule (by decide +kernel) (branch outcomes)
  intro i j before reversed
  simp only [branch, reframe_operators]
  apply local_commutation outcomes i j before
  simpa only [same_position] using reversed

#verify_clean same_body
#verify_clean same_records
#verify_clean same_position
#verify_clean branch
#verify_clean complete_instrument

end FormalRV.Examples.RecordScheduling.MachineTransport
