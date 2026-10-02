import FormalRV.Examples.GE2021PreparationShared.WholeSource
import FormalRV.Examples.GE2021PreparationShared.EncoderExecution

/-! Compose the actual allocation, encoder, maintenance and cleanup protocol runs.
The old routes and records are threaded through the canonical interpreter. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeProtocol
open FormalRV.System.SysProg QParamSpecSys EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "allocation step"
theorem allocation_step (i clock : Nat) (earlier : clock ≤ i*400) :
    Protocol.run Input.timing env [AllocationLoop.op i] ⟨[], [], clock⟩ = some ⟨[], [], i*400⟩ := by
  have valid : Protocol.validStep env ⟨[], [], clock⟩ (AllocationLoop.op i) = true := by
    change (true && (true && true && true && true && (true && true)) && decide (clock ≤ i*400)) = true
    simp [earlier]
  rw [Protocol.run, Protocol.step, valid]
  rfl

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "allocation loop"
theorem allocation_run (n : Nat) : Protocol.run Input.timing env
    ((List.range n).flatMap (fun i ↦ [AllocationLoop.op i])) (Protocol.initial []) =
      some ⟨[], [], (n-1)*400⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Protocol.run_append, ih, Option.bind_some]
    simpa only [Nat.add_sub_cancel] using allocation_step n ((n-1)*400) (by omega)

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "encoder"
theorem encoder_run : ∃ after, Protocol.run Input.timing env
    (AllocationLoop.operations ++ operations) (Protocol.initial []) = some after ∧
      after.records = [] ∧ after.lastStart ≤ 1735720 := by
  have nonempty : operations ≠ [] := by intro empty; have count := EncoderInput.count; rw [empty] at count; contradiction
  have ran := ProtocolHistory.run_empty_entry (foreign := ⟨[], [], 36400⟩)
    EncoderExecution.protocol.run (by intro op member record absent; simp at absent) nonempty (by decide)
  refine ⟨_, ?_, ?_, EncoderExecution.protocol_boundary.2⟩
  · exact PublicProtocolContract.sequence (allocation_run 92) ran
  · exact EncoderExecution.protocol_boundary.1

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "maintenance"
theorem maintenance_nonempty : PreparationProtocolSource.operations [] ≠ [] := by
  intro empty
  have work := PreparationBounds.routing_work []
  rw [empty] at work
  contradiction

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "cleanup"
theorem cleanup (before : Protocol.State) (clock : before.lastStart ≤ 11396320) :
    ∃ after, Protocol.run Input.timing env [FinalRelease.op] before = some after ∧
      after.records = before.records := by
  have valid : Protocol.validStep env before FinalRelease.op = true := by
    change (true && (true && true && true && true && (true && true)) && decide (before.lastStart ≤ 11396320)) = true
    simp [clock]
  refine ⟨Protocol.advance Input.timing env before FinalRelease.op, ?_, ?_⟩
  · simp only [Protocol.run, Protocol.step, valid, ↓reduceIte, Option.bind_some]
  · change before.records ++ [] = before.records
    exact List.append_nil _

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition"
theorem execution : ∃ after, Protocol.run Input.timing env WholeSource.operations
    (Protocol.initial []) = some after ∧ Protocol.complete after = true := by
  obtain ⟨encoded, first, noRecords, clock⟩ := encoder_run
  run_tac Lean.Core.liftIOCore <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition: encoder"
  obtain ⟨maintained, maintenance, ready, complete⟩ := PreparationProtocolSource.protocol []
  run_tac Lean.Core.liftIOCore <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition: maintenance"
  have separate : ∀ op ∈ PreparationProtocolSource.operations [],
      ProtocolHistory.RecordsSeparate env encoded op := by
    intro op member record present
    rw [noRecords] at present
    exact False.elim (List.not_mem_nil present)
  run_tac Lean.Core.liftIOCore <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition: separation"
  have next := ProtocolHistory.run_empty_entry (timing := Input.timing) (env := env)
    (ops := PreparationProtocolSource.operations []) (after := maintained)
    (foreign := encoded) (epoch := 1735720) maintenance separate maintenance_nonempty clock
  run_tac Lean.Core.liftIOCore <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition: framed"
  obtain ⟨after, released, records⟩ := cleanup
    (ProtocolFraming.framed (ProtocolHistory.retained env (PreparationProtocolSource.operations []) encoded) maintained) ready.clock
  run_tac Lean.Core.liftIOCore <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition: cleanup"
  have middleRun := PublicProtocolContract.sequence first next
  have fullRun := PublicProtocolContract.sequence middleRun released
  run_tac Lean.Core.liftIOCore <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "composition: runs"
  refine ⟨after, ?_, ?_⟩
  · exact fullRun
  · unfold Protocol.complete
    rw [records]
    change (encoded.records ++ maintained.records).all _ = true
    rw [noRecords, List.nil_append]
    exact complete

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-protocol-progress.txt" "SSA"
theorem ssa : (ProtocolSSA.writes env WholeSource.operations).Nodup := by
  obtain ⟨after, ran, _⟩ := execution
  exact ProtocolSSA.all_writes_unique ran (by simp [Protocol.initial])

#verify_clean allocation_step
#verify_clean allocation_run
#verify_clean encoder_run
#verify_clean maintenance_nonempty
#verify_clean cleanup
#verify_clean execution
#verify_clean ssa
end FormalRV.Examples.GE2021PreparationShared.WholeProtocol
