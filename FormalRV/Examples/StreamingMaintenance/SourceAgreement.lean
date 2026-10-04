import FormalRV.Examples.StreamingMaintenance.SourceExpansion
import FormalRV.Examples.StreamingMaintenance.FamilyResources
import FormalRV.QParamSpecSys.Normalization.EvaluatedTrace

/-! Connect source-expanded instructions with the previously certified local batch family.
The equality includes every SysOp field after evaluation, not only instruction counts. -/
namespace FormalRV.Examples.StreamingMaintenance.SourceAgreement
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open SourceTiming LocalBatches FamilyResources SourceExpansion Materialize
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem base_source (v : Variant) (s : Nat) (good : valid v s) :
    base v s = batchOps v s 0 := by
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded <;> interval_cases s <;> decide +kernel

theorem batch (v : Variant) (n j s : Nat) (good : valid v s)
    (count : DecodeBatching.size n (capacity v) j = s) :
    (batchOps v n j).map (EvaluatedTrace.operation env) =
      (((base v s).map (relocate (offset v j))).map
        (ClockTranslation.operation env (j * pitch v))).map (EvaluatedTrace.operation env) := by
  rw [base_source v s good]
  have sizeEq : capacity v - (capacity v - (n - j * capacity v)) = s := by
    rw [← count, DecodeBatching.size]
    omega
  simp only [batchOps, count]
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded sizeEq <;> interval_cases s <;>
    delta roundOps <;>
    dsimp only [decoder, leaves, SourceTiming.inner, outer, output] <;>
    delta one.program two.program three.program <;>
    simp [List.range_succ, List.map_flatMap, List.map_map, Function.comp_def,
      FormalRV.Compile.SystemWrapperScope.leaves, loops, parameter, capacity, latency,
      pitch, offset, relocate, quantum, classical, env, DecodeBatching.size,
      instantiateOp, literalBindings, substOp, substIdx, envOf, nexpr_eval, Time.toNs,
      EvaluatedTrace.operation, PayloadNormalization.operation, PayloadNormalization.kind,
      OperandNormalization.operation, RegisterOffset.operation, RegisterOffset.site,
      RegisterOffset.band, ClockTranslation.operation, sizeEq, Nat.add_mul, Nat.mul_add,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;> omega

theorem every_count (v : Variant) (n : Nat) :
    (trace v n).map (EvaluatedTrace.operation env) =
      (scheduled v n).map (EvaluatedTrace.operation env) := by
  simp only [trace, scheduled, List.map_flatMap]
  apply List.flatMap_congr
  intro j selected
  exact batch v n j (batchSize v n j) (size_valid v n j)
    (size_actual v n j (List.mem_range.mp selected)).symm

#verify_clean base_source
#verify_clean batch
#verify_clean every_count
end FormalRV.Examples.StreamingMaintenance.SourceAgreement
