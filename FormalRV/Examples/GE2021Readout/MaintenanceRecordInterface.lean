import FormalRV.Examples.GE2021Readout.PrefixRecordInterface
import FormalRV.Examples.GE2021Readout.ActiveMaintenanceChain

/-! Closed maintenance records are distinguished from the caller's pending records.
The result is extracted from the existing canonical execution, without replaying its loops. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceRecordInterface
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource ProtocolRecordBoundary
open ActivePrefixHistory (Below)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

theorem maintenance (n data ancilla syndrome epoch : Nat) (positive : 0 < n)
    {before after : Protocol.State}
    (ran : Protocol.run Input.timing program.env
      (MaintenanceIterations.operations n data ancilla syndrome epoch) before = some after)
    (older : ∀ record ∈ before.records, Below syndrome record.key)
    (ready : ∀ record ∈ before.records, record.readyAt ≤ epoch)
    (clock : before.lastStart ≤ epoch) :
    Extension before after ∧
      (∀ record ∈ after.records, Below (syndrome+2184*n) record.key) ∧
      (∀ record ∈ after.records, record.readyAt ≤ 1073400*n+epoch) ∧
      after.lastStart ≤ 1073400*n+epoch := by
  have localRun : Protocol.run Input.timing program.env
      (MaintenanceIterations.operations n data ancilla syndrome epoch) ⟨[], [], epoch⟩ =
      some (ClockTranslation.protocol epoch
        (MaintenanceCall.saved n data ancilla syndrome).protocolAfter) := by
    rw [← MaintenanceCall.shifted]
    have shifted := ClockTranslation.protocol_run Input.timing program.env epoch
      (MaintenanceIterations.operations n data ancilla syndrome 0) (Protocol.initial [])
    have savedRun : Protocol.run Input.timing program.env
        (MaintenanceIterations.operations n data ancilla syndrome 0) (Protocol.initial []) =
        some (MaintenanceCall.saved n data ancilla syndrome).protocolAfter :=
      (MaintenanceCall.saved n data ancilla syndrome).protocol
    rw [savedRun] at shifted
    simpa only [Protocol.initial, ClockTranslation.protocol, List.map_nil, Nat.zero_add,
      Option.map_some] using shifted
  have closed : Protocol.complete (ClockTranslation.protocol epoch
      (MaintenanceCall.saved n data ancilla syndrome).protocolAfter) = true := by
    rw [ClockTranslation.protocol_complete, MaintenanceCall.complete]
  have nonempty : MaintenanceIterations.operations n data ancilla syndrome epoch ≠ [] := by
    rw [← MaintenanceCall.shifted]
    intro empty
    exact MaintenanceCall.nonempty n data ancilla syndrome positive (List.map_eq_nil_iff.mp empty)
  refine ⟨closed_call localRun closed
    (MaintenanceCall.fresh n data ancilla syndrome epoch before older) nonempty clock ran, ?_, ?_⟩
  · apply ExecutionFootprints.record_invariant (predicate := Below (syndrome+2184*n)) ran
    · intro record member
      rcases older record member with other | bound
      · exact Or.inl other
      · exact Or.inr (by omega)
    · intro op member key written
      exact Or.inr (MaintenanceCall.traffic n data ancilla syndrome epoch op member key
        (List.mem_append_right _ written)).2.2
  · exact deadline ran (fun r h ↦ (ready r h).trans (by omega)) (clock.trans (by omega))
      (MaintenanceTiming.iterations n data ancilla syndrome epoch)

theorem retained {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some after) :
    ∃ prior, Protocol.run Input.timing program.env ActivePrefixCertificate.operations
        (Protocol.initial []) = some prior ∧ Extension prior after := by
  have splitRun := ran
  rw [ActiveMaintenanceChain.operations, Protocol.run_append] at splitRun
  obtain ⟨middle, firstTwo, third⟩ := Option.bind_eq_some_iff.mp splitRun
  rw [Protocol.run_append] at firstTwo
  obtain ⟨prior, first, second⟩ := Option.bind_eq_some_iff.mp firstTwo
  have prefixReady := PrefixRecordInterface.ready first
  have older : ∀ record ∈ prior.records, Below 157626 record.key := by
    intro record member
    rcases PrefixRecordInterface.bounds first record member with ⟨tag, _⟩ | ⟨_, upper⟩
    · exact Or.inl (by rw [tag]; decide)
    · exact Or.inr (by omega)
  have physicalSecond := second
  rw [← NormalizedExecution.protocol_run, ActiveMaintenanceChain.normalized] at physicalSecond
  obtain ⟨extension1, bounds1, ready1, clock1⟩ := maintenance 9 729 39367 157626 9820440
    (by decide) physicalSecond older prefixReady.1 prefixReady.2
  have physicalThird := third
  rw [← NormalizedExecution.protocol_run, ActiveMaintenanceChain.normalized] at physicalThird
  obtain ⟨extension2, _, _, _⟩ := maintenance 9 1458 59023 177282 19481040
    (by decide) physicalThird bounds1 ready1 clock1
  exact ⟨prior, first, extension1.trans extension2⟩

theorem available {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some after) :
    PrefixRecordInterface.keys ⊆ after.records.map Protocol.Record.key := by
  obtain ⟨prior, first, added, records, _⟩ := retained ran
  rw [records, List.map_append]
  intro key member
  exact List.mem_append_left _ ((PrefixRecordInterface.exact_keys first).mem_iff.mpr member)

theorem covered {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some after) :
    ∀ record ∈ after.records, Closed record ∨ record.key ∈ PrefixRecordInterface.syndrome := by
  obtain ⟨prior, first, extension⟩ := retained ran
  exact extension.cover (PrefixRecordInterface.covered first)

theorem ready {after : Protocol.State}
    (ran : Protocol.run Input.timing program.env ActiveMaintenanceChain.operations
      (Protocol.initial []) = some after) :
    (∀ record ∈ after.records, record.readyAt ≤ 29141640) ∧ after.lastStart ≤ 29141640 :=
  deadline ran (by simp [Protocol.initial]) (by decide) ActiveMaintenanceChain.completion

#verify_clean maintenance
#verify_clean retained
#verify_clean available
#verify_clean covered
#verify_clean ready
end FormalRV.Examples.GE2021Readout.MaintenanceRecordInterface
