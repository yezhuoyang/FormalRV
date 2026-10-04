import FormalRV.Examples.GE2021Readout.SurgeryTransport
import FormalRV.QParamSpecSys.Closed.BoundedOpenIterations

/-! Compose the 27 surgery rounds from one saved local proof. Ancillas remain borrowed
throughout; each pair of output records is fresh and remains available to the final decoder. -/
namespace FormalRV.Examples.GE2021Readout.SurgeryIterations
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys
open SurgerySource SurgeryLeaf Lifetimes ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
set_option Elab.async false

def operations (n : Nat) := (List.range n).flatMap (fun i ↦
  (SurgeryLeaf.operations i).map (ClockTranslation.operation env (9800 * i)))

theorem output_records (round : Nat) (legal : round < 27) :
    (SurgeryTransport.certificate round legal).protocolAfter.records =
      [⟨(.c, round * 2), 7480, none⟩, ⟨(.c, round * 2 + 1), 9800, none⟩] := by
  unfold SurgeryTransport.certificate
  rw [ReadyPermutedExecution.protocol_after]
  change (saved.protocolAfter.records.map (IdentityTransport.record
    (SurgeryTransport.mapping round))) = _
  rw [SurgeryLeaf.records]
  simp [IdentityTransport.record, Nat.add_comm]

theorem traffic (round : Nat) : ∀ instruction ∈ SurgeryLeaf.operations round,
    ∀ key ∈ ProtocolFraming.traffic env instruction,
      key.1 = .c ∧ (key.2 = round * 2 ∨ key.2 = round * 2 + 1) := by
  have checked : (SurgeryLeaf.operations round).all (fun instruction ↦
      (ProtocolFraming.traffic env instruction).all (fun key ↦
        decide (key.1 = .c ∧ (key.2 = round * 2 ∨ key.2 = round * 2 + 1)))) = true := by
    simp [SurgeryLeaf.operations, op, SurgeryLeaf.measure, ProtocolFraming.traffic,
      Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf, nexpr_eval]
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem all_counts (n : Nat) (legal : n ≤ 27) :
    ∃ result : ExecutionComposition.Certificate Input.timing env (operations n)
        (initial inputs) (Protocol.initial []) 82,
      ReadyBoundary inputs (9800 * n) 82 result.memoryAfter result.protocolAfter ∧
        result.protocolAfter.records.length = 2 * n := by
  have composed := BoundedOpenIterations.iterations 27 (fun i ↦ 9800 * i)
    (fun i j h ↦ Nat.mul_le_mul_left 9800 h) SurgeryLeaf.operations
    SurgeryTransport.certificate
    (fun i hi ↦ by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left] using
        SurgeryTransport.returns i hi)
    (fun _ _ ↦ by simp [SurgeryLeaf.operations])
    (initial inputs) (Protocol.initial [])
    (initial_boundary inputs 82 (by decide +kernel)).readyOnly
    (by intros; contradiction) ?fresh n legal
  obtain ⟨result, returned, records⟩ := composed
  refine ⟨result, returned, ?_⟩
  rw [records]
  simp [Protocol.initial, List.length_flatMap, output_records, ClockTranslation.protocol,
    List.map_const', List.length_finRange, Nat.mul_comm]
  case fresh =>
    intro i hi j hj earlier instruction member record present conflict
    rw [output_records j hj] at present
    have bound := traffic i instruction member record.key conflict
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> simp only at bound <;> omega

theorem twenty_seven :
    ∃ result : ExecutionComposition.Certificate Input.timing env (operations 27)
        (initial inputs) (Protocol.initial []) 82,
      ReadyBoundary inputs 264600 82 result.memoryAfter result.protocolAfter ∧
        result.protocolAfter.records.length = 54 := all_counts 27 (by omega)

#verify_clean output_records
#verify_clean traffic
#verify_clean all_counts
#verify_clean twenty_seven
end FormalRV.Examples.GE2021Readout.SurgeryIterations
