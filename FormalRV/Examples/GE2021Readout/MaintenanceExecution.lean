import FormalRV.Examples.GE2021Readout.MaintenanceNormalization
import FormalRV.QParamSpecSys.Normalization.NormalizedExecution

/-! Exact source-linked memory/protocol execution for the compiled maintenance loop. This
preserves the caller's live allocations, historical peak, and pending decoder records. Machine
admission, source ownership and global SSA remain separate whole-readout obligations. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceExecution
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
open ClosedExecutionEpoch MaintenanceNormalization
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 100000
set_option Elab.async false

/-- A caller supplies only a ready boundary and disjoint frames, never extraction internals. -/
theorem framed (globals locals : Bindings) (offset : Nat) (active : List String)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals))
    (fresh : active.contains "surfaceRound" = false)
    (memory : Lifetimes.Ledger) (history : Protocol.State)
    (before : ReadyBoundary (MaintenanceIterations.inputs (data (envOf (locals ++ globals))))
      (offset + 9820440) 1358 memory history)
    (older : ∀ record ∈ history.records,
      record.key.1 ≠ .syndrome ∨ record.key.2 < syndrome (envOf (locals ++ globals)))
    (foreign : List Lifetimes.Lease) (priorPeak : Nat)
    (away : ∀ lease ∈ foreign, ExtractionFrame.outside (data (envOf (locals ++ globals)))
      (ancilla (envOf (locals ++ globals))) lease)
    (foreignReady : ∀ lease ∈ foreign, lease.busyUntil ≤ offset + 19481040) :
    Expands Input.program.gadgets globals locals active offset MaintenanceSource.loop
      (MaintenanceExpansion.operations globals locals offset) ∧
    ∃ result : ExecutionComposition.Certificate timing program.env
        (MaintenanceExpansion.operations globals locals offset)
        (LifetimeFraming.remembering priorPeak (LifetimeFraming.framed foreign memory)) history
        (max priorPeak (foreign.length + 1358)),
      ReadyBoundary (foreign.map Lifetimes.Lease.key ++
        MaintenanceIterations.inputs (data (envOf (locals ++ globals)))) (offset + 19481040)
        (max priorPeak (foreign.length + 1358)) result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = history.records ++ (List.range 9).flatMap (fun j ↦
        (ClockTranslation.protocol (1073400*j + (offset + 9820440))
          (MaintenanceIterations.saved (data (envOf (locals ++ globals)))
            (ancilla (envOf (locals ++ globals)))
            (syndrome (envOf (locals ++ globals))) j).protocolAfter).records) ∧
      Protocol.complete result.protocolAfter = Protocol.complete history := by
  refine ⟨MaintenanceExpansion.source globals locals offset active fresh supplied, ?_⟩
  have time : 1073400*9 + (offset + 9820440) = offset + 19481040 := by omega
  have foreignEnd : ∀ lease ∈ foreign, lease.busyUntil ≤ 1073400*9 + (offset + 9820440) := by
    simpa only [time] using foreignReady
  obtain ⟨saved, ready, records, complete⟩ := MaintenanceIterations.framed 9
    (data (envOf (locals ++ globals))) (ancilla (envOf (locals ++ globals)))
    (syndrome (envOf (locals ++ globals))) (offset + 9820440)
    memory history before older foreign priorPeak away foreignEnd
  let result := NormalizedExecution.of_equal
    (source := MaintenanceExpansion.operations globals locals offset)
    (target := MaintenanceIterations.operations 9 (data (envOf (locals ++ globals)))
      (ancilla (envOf (locals ++ globals))) (syndrome (envOf (locals ++ globals)))
      (offset + 9820440))
    (env := Resource.program.env) (normalized globals locals offset supplied) saved
  refine ⟨result, ?_⟩
  dsimp only [result]
  rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
  exact ⟨by simpa only [time] using ready, records, complete⟩

theorem instruction_count (globals locals : Bindings) (offset : Nat) :
    (MaintenanceExpansion.operations globals locals offset).length = 164277 := by
  have roundCount : ∀ j k, (MaintenanceExpansion.roundOps globals locals offset j k).length =
      6084 := fun _ _ ↦ LeafTemplate.operation_count globals _ _ _ _
  simp only [MaintenanceExpansion.operations, MaintenanceExpansion.batchOps,
    List.length_flatMap, List.length_append, List.length_singleton, roundCount,
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

#verify_clean framed
#verify_clean instruction_count
end FormalRV.Examples.GE2021Readout.MaintenanceExecution
