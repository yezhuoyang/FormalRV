import FormalRV.Examples.GE2021Readout.MaintenanceIterations

/-! An inhabited maintenance-entry control: one other resident data patch, 55 live surgery
ancillas, and 19,656 pending active-patch syndromes plus 54 classical measurements. Nine
maintenance batches discharge their own records but cannot discharge the active patch's records.
This is a component entry state, not a claim that the full readout prefix has been certified. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceControl
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource ClosedExecutionEpoch
open MaintenanceIterations
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def history : Protocol.State where
  records := (List.range 54).map (fun i ↦ ⟨(.c, i), 267840, none⟩) ++
    (List.range 19656).map (fun i ↦ ⟨(.syndrome, i), 9820440, none⟩)
  routes := []
  lastStart := 9820440

def foreign := ExtractionFrame.otherData 729 0 9820440 ++ ExtractionFrame.surgery 0 9820440
def memory := Lifetimes.initial (inputs 729)
def beforeMemory := LifetimeFraming.remembering 2142 (LifetimeFraming.framed foreign memory)

theorem before_ready : ReadyBoundary (inputs 729) 9820440 1358 memory history := by
  have room : (inputs 729).length ≤ 1358 := by simp [inputs]
  have initial := initial_boundary (inputs 729) 1358 room
  exact ⟨initial.keys, fun lease member ↦ (initial.ready lease member).trans (Nat.zero_le _),
    initial.memoryClock.trans (Nat.zero_le _), initial.sane, initial.peak, Nat.le_refl _⟩

theorem history_older : ∀ record ∈ history.records,
    record.key.1 ≠ .syndrome ∨ record.key.2 < 39420 := by
  intro record member
  rcases List.mem_append.mp member with classical | syndrome
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp classical
    exact Or.inl (by change CReg.c ≠ CReg.syndrome; decide)
  · obtain ⟨i, index, rfl⟩ := List.mem_map.mp syndrome
    have bound := List.mem_range.mp index
    exact Or.inr (by change i < 39420; omega)

theorem foreign_ready : ∀ lease ∈ foreign, lease.busyUntil ≤ 19481040 := by
  intro lease member
  rcases List.mem_append.mp member with data | surgery
  · rcases List.mem_append.mp data with left | right
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp left
      change 9820440 ≤ 19481040
      decide
    · simp at right
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp surgery
    change 9820440 ≤ 19481040
    decide

theorem execution :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (operations 9 729 55 39420 9820440) beforeMemory history 2142,
      ReadyBoundary (foreign.map Lifetimes.Lease.key ++ inputs 729) 19481040 2142
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 39366 ∧
      Protocol.complete result.protocolAfter = false := by
  obtain ⟨result, ready, records, complete⟩ := framed 9 729 55 39420 9820440 memory history
    before_ready history_older foreign 2142 (ExtractionFrame.caller_separate 729 0 0 9820440)
    foreign_ready
  refine ⟨result, ready, ?_, ?_⟩
  · rw [records, List.length_append, count]
    simp [history]
  · rw [complete]
    change (true && false) = false
    rfl

#verify_clean before_ready
#verify_clean history_older
#verify_clean foreign_ready
#verify_clean execution
end FormalRV.Examples.GE2021Readout.MaintenanceControl
