import FormalRV.Examples.GE2021Readout.SurgeryExpansion
import FormalRV.Examples.GE2021Readout.SurgeryIterations
import FormalRV.QParamSpecSys.Normalization.FrameArithmetic

/-! Bind the preserved 27-trip source loop to its composed physical execution. This
first coordinate frame accepts an actual ready caller ledger and pending record history.
The preparation that establishes its entry boundary remains a separate obligation. -/
namespace FormalRV.Examples.GE2021Readout.SurgeryExecution
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open SurgerySource SurgeryLeaf Lifetimes ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 400000
set_option Elab.async false

theorem supplied : ParameterScope.Supplies scope ([] ++ bindings 0) := by
  intro name known
  simpa [bindings, ParameterScope.names, bound, List.find?_map, Function.comp_def] using known

theorem normalized (epoch : Nat) :
    NormalizedExecution.operations env (SurgeryExpansion.operations (bindings 0) [] epoch) =
      (SurgeryIterations.operations 27).map (ClockTranslation.operation env (epoch + 3240)) := by
  simp only [SurgeryExpansion.operations, NormalizedExecution.operations,
    List.map_flatMap, SurgeryIterations.operations]
  apply List.flatMap_congr
  intro i _
  change NormalizedExecution.operations env
    (SurgeryExpansion.roundOps (bindings 0) [] epoch i) = _
  rw [SurgeryExpansion.round_normalized, List.map_map]
  apply List.map_congr_left
  intro operation _
  simp only [Function.comp_def]
  rw [FrameArithmetic.clock_add]
  exact congrArg (fun time ↦ ClockTranslation.operation env time operation)
    (show epoch + i * 9800 + 3240 = 9800 * i + (epoch + 3240) by omega)

noncomputable def saved := (SurgeryIterations.all_counts 27 (by omega)).choose

theorem returns : ReadyBoundary inputs 264600 82 saved.memoryAfter saved.protocolAfter :=
  (SurgeryIterations.all_counts 27 (by omega)).choose_spec.1

theorem record_count : saved.protocolAfter.records.length = 54 :=
  (SurgeryIterations.all_counts 27 (by omega)).choose_spec.2

theorem nonempty : SurgeryIterations.operations 27 ≠ [] := by
  intro empty
  have count : (SurgeryIterations.operations 27).length = 999 := by
    simp [SurgeryIterations.operations, List.length_flatMap, SurgeryLeaf.operations]
  rw [empty] at count
  contradiction

theorem from_ready (epoch : Nat) (memory : Ledger) (protocol : Protocol.State)
    (before : ReadyBoundary inputs (epoch + 3240) 82 memory protocol)
    (fresh : ∀ record ∈ protocol.records, record.key.1 ≠ .c) :
    Expands Input.program.gadgets (bindings 0) [] [] epoch loop
      (SurgeryExpansion.operations (bindings 0) [] epoch) ∧
    ∃ result : ExecutionComposition.Certificate Input.timing env
        (SurgeryExpansion.operations (bindings 0) [] epoch) memory protocol 82,
      ReadyBoundary inputs (epoch + 267840) 82 result.memoryAfter result.protocolAfter ∧
        result.protocolAfter.records.length = protocol.records.length + 54 := by
  refine ⟨SurgeryExpansion.source (bindings 0) [] epoch [] supplied, ?_⟩
  have apart : ∀ operation ∈ SurgeryIterations.operations 27,
      ProtocolHistory.RecordsSeparate env protocol operation := by
    intro operation opMember record recordMember conflict
    obtain ⟨i, _, bodyMember⟩ := List.mem_flatMap.mp opMember
    obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp bodyMember
    exact fresh record recordMember (SurgeryIterations.traffic i original leafMember
      record.key conflict).1
  obtain ⟨ran, ready, output⟩ := enter_ready saved returns nonempty (epoch + 3240) before apart
  let result := NormalizedExecution.of_equal (normalized epoch) ran
  refine ⟨result, ?_, ?_⟩
  · dsimp only [result]
    rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
    have same : 264600 + (epoch + 3240) = epoch + 267840 := by omega
    simpa only [same] using ready
  · dsimp only [result]
    rw [NormalizedExecution.protocol_after, output]
    change (protocol.records ++
      (ClockTranslation.protocol (epoch + 3240) saved.protocolAfter).records).length = _
    simp only [List.length_append, ClockTranslation.protocol, List.length_map, record_count]

#verify_clean supplied
#verify_clean normalized
#verify_clean returns
#verify_clean record_count
#verify_clean nonempty
#verify_clean from_ready
end FormalRV.Examples.GE2021Readout.SurgeryExecution
