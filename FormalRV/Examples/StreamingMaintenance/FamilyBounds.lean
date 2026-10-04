import FormalRV.Examples.StreamingMaintenance.FamilyResources
import FormalRV.QParamSpecSys.Machine.StreamingBatchTotals
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! A schedule-independent work lower bound and the constructed upper bound for arbitrary
streamed maintenance counts. The proof reuses local work and execution certificates; it never
runs the expanded trace. The lower bound permits any independently admitted reordering/retiming
of the same physical instructions and is not an optimality claim for the upper schedule.
-/
namespace FormalRV.Examples.StreamingMaintenance.FamilyBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SourceTiming (Variant capacity latency)
open LocalBatches (env timing supply base)
open FamilyResources
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem machine_bound (v : Variant) :
    AuthoredResourceSpec.machineBinds (LocalBatches.machine v) (SourceTiming.output v)
      (timing v) (supply v) = true := by cases v <;> decide +kernel

theorem base_work (v : Variant) (size : Nat) (good : LocalBatches.valid v size) :
    ProgramResourceBounds.work (timing v) env [] .gates (base v size) = 1700 * size := by
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded <;> interval_cases size <;> decide +kernel

theorem local_work (v : Variant) (n i : Nat) :
    ProgramResourceBounds.work (timing v) env [] .gates
      ((localOps v n i).map (ClockTranslation.operation env (i * pitch v))) =
        1700 * batchSize v n i := by
  rw [ServiceWorkTransport.shift]
  unfold localOps relocate
  rw [ServiceWorkTransport.image
    (RegisterOffset.images env (quantum (offset v i)) (classical (offset v i))
      (base v (batchSize v n i))) .gates]
  exact base_work v (batchSize v n i) (size_valid v n i)

theorem prefix_work (v : Variant) (n count : Nat) :
    ProgramResourceBounds.work (timing v) env [] .gates
      ((List.range count).flatMap (fun i ↦
        (localOps v n i).map (ClockTranslation.operation env (i * pitch v)))) =
      ((List.range count).map (fun i ↦ 1700 * batchSize v n i)).sum := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ServiceWorkTransport.append, ih, local_work]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]

theorem work (v : Variant) (n : Nat) :
    ProgramResourceBounds.work (timing v) env [] .gates (scheduled v n) = 1700 * n := by
  rw [scheduled, prefix_work]
  have same : (List.range (DecodeBatching.jobs n (capacity v))).map
      (fun i ↦ 1700 * batchSize v n i) =
      ((List.range (DecodeBatching.jobs n (capacity v))).map
        (DecodeBatching.size n (capacity v))).map (fun size ↦ 1700 * size) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i present
    rw [size_actual v n i (List.mem_range.mp present)]
    rfl
  rw [same, List.sum_map_mul_left, List.map_map]
  exact congrArg (fun value : Nat ↦ 1700 * value)
    (StreamingBatchTotals.total n (capacity v) (by cases v <;> decide))

theorem lower (v : Variant) (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing v) env (supply v) [] 4 body)
    (same : ProgramResourceBounds.SameInstructions (scheduled v n) candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1700 * n ≤ TextResourceAudit.completionNs (timing v) env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor (scheduled v n) candidate same
    .gates (TextResourceAudit.completionNs (timing v) env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work] at floor
  have gateCapacity : MachineContract.capacity (supply v) .gates = 1 := by
    cases v <;> decide +kernel
  rw [gateCapacity, Nat.one_mul] at floor
  exact ⟨ProgramResourceBounds.data_qubit_floor candidate, floor⟩

sys_resource_expressions oneExpressions
  from "FormalRV/Examples/StreamingMaintenance/rv_maint_round.sysprog"
sys_resource_expressions twoExpressions
  from "FormalRV/Examples/StreamingMaintenance/rv_maint_decode.sysprog"
sys_resource_expressions threeExpressions
  from "FormalRV/Examples/StreamingMaintenance/ordinary.sysprog"

def expressions (v : Variant) := match v with
  | .one => oneExpressions | .two => twoExpressions | .three => threeExpressions
def fields (v : Variant) (n : Nat) := ParametricResourceSpec.evaluate
  (Materialize.envOf [(SourceTiming.parameter v, n)]) (expressions v)

theorem written (v : Variant) (n : Nat) :
    AuthoredResourceSpec.readBudget (fields v n) =
        some ⟨5, StreamingDecode.completion n (capacity v) 7700 (latency v)⟩ ∧
      DeclaredLowerBounds.readLower (fields v n) = some ⟨4, 1700 * n⟩ := by
  cases v <;> dsimp only [fields, expressions] <;>
    delta oneExpressions twoExpressions threeExpressions <;>
    simp [ParametricResourceSpec.evaluate, Materialize.envOf, SourceTiming.parameter,
      nexpr_eval, AuthoredResourceSpec.readBudget,
      AuthoredResourceSpec.required, DeclaredLowerBounds.readLower, StreamingDecode.completion,
      DecodeBatching.jobs, capacity, latency] <;> split <;> omega

theorem upper_from_text (v : Variant) (n : Nat) :
    ∃ result : VerifiedResources.Certificate (timing v) env (supply v) [] 4
        (Materialize.asProgram (scheduled v n)),
      result.ops = scheduled v n ∧ ∃ budget,
        AuthoredResourceSpec.readBudget (fields v n) = some budget ∧
          AuthoredResourceSpec.Budget.check budget result = true := by
  obtain ⟨result, exactOps, upper⟩ := every_count v n
  exact ⟨result, exactOps, _, (written v n).1, upper⟩

theorem lower_from_text (v : Variant) (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing v) env (supply v) [] 4 body)
    (same : ProgramResourceBounds.SameInstructions (scheduled v n) candidate.ops) :
    ∃ budget, DeclaredLowerBounds.readLower (fields v n) = some budget ∧
      budget.qubits ≤ candidate.ledger.peak ∧
      budget.runtimeNs ≤ TextResourceAudit.completionNs (timing v) env candidate.ops :=
  ⟨_, (written v n).2, lower v n candidate same⟩

/-- Concrete large instantiation applies the symbolic theorem without constructing its trace. -/
theorem billion_rounds (v : Variant) :
    ∃ result : VerifiedResources.Certificate (timing v) env (supply v) [] 4
        (Materialize.asProgram (scheduled v 1000000000)),
      result.ops = scheduled v 1000000000 ∧
        AuthoredResourceSpec.Budget.check
          ⟨5, StreamingDecode.completion 1000000000 (capacity v) 7700 (latency v)⟩ result = true :=
  every_count v 1000000000

#verify_clean machine_bound
#verify_clean base_work
#verify_clean local_work
#verify_clean prefix_work
#verify_clean work
#verify_clean lower
#verify_clean written
#verify_clean upper_from_text
#verify_clean lower_from_text
#verify_clean billion_rounds
end FormalRV.Examples.StreamingMaintenance.FamilyBounds
