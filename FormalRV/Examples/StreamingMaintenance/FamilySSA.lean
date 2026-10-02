import FormalRV.Examples.StreamingMaintenance.FamilyResources

/-! Historical SSA for all transported maintenance batches. Retiring an ancilla does not
remove its identity from this proof. The global checker is discharged from finite local
checks and disjoint intervals, without sorting or enumerating the expanded history.
-/
namespace FormalRV.Examples.StreamingMaintenance.FamilySSA
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SourceTiming (Variant capacity)
open LocalBatches (env base)
open FamilyResources
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem base_histories (v : Variant) (size : Nat) (good : LocalBatches.valid v size) :
    WholeTraceSSA.allocations env (base v size) =
        (List.range (2 * size)).map (fun i ↦ (Reg.anc, i)) ∧
      ProtocolSSA.writes env (base v size) =
        (List.range (2 * size)).map (fun i ↦ (CReg.syndrome, i)) ∧
      WholeTraceSSA.check env (base v size) = true := by
  have histories : WholeTraceSSA.allocations env (base v size) =
      (List.range (2 * size)).map (fun i ↦ (Reg.anc, i)) ∧
      ProtocolSSA.writes env (base v size) =
        (List.range (2 * size)).map (fun i ↦ (CReg.syndrome, i)) := by
    cases v <;> rcases good with ⟨positive, bounded⟩ <;>
      simp only [capacity] at bounded <;> interval_cases size <;> decide +kernel
  refine ⟨histories.1, histories.2, WholeTraceSSA.of_histories ?_ ?_⟩
  · rw [histories.1]
    exact List.nodup_range.map (fun _ _ equal ↦ Prod.mk.inj equal |>.2)
  · rw [histories.2]
    exact List.nodup_range.map (fun _ _ equal ↦ Prod.mk.inj equal |>.2)

theorem local_histories (v : Variant) (n i : Nat) :
    WholeTraceSSA.allocations env (localOps v n i) =
        (List.range (2 * batchSize v n i)).map (fun j ↦ (Reg.anc, j + offset v i)) ∧
      ProtocolSSA.writes env (localOps v n i) =
        (List.range (2 * batchSize v n i)).map (fun j ↦ (CReg.syndrome, j + offset v i)) := by
  have original := base_histories v (batchSize v n i) (size_valid v n i)
  have moved := WholeTraceSSA.transported_histories
    (RegisterOffset.images env (quantum (offset v i)) (classical (offset v i))
      (base v (batchSize v n i)))
  rw [original.1, original.2.1] at moved
  simpa only [List.map_map, Function.comp_def, RegisterOffset.frameRenaming,
    IdentityTransport.Renaming.ofIndices, quantum, classical] using moved

theorem local_checked (v : Variant) (n i : Nat) :
    WholeTraceSSA.check env
      ((localOps v n i).map (ClockTranslation.operation env (i * pitch v))) = true :=
  WholeTraceSSA.retimed_checked (env := env) (ops := localOps v n i)
    (fun op ↦ ⟨.lit (op.startAt.toNs env + i * pitch v), .ns⟩)
    (RegisterOffset.ssa (quantum (offset v i)) (classical (offset v i))
      (base_histories v (batchSize v n i) (size_valid v n i)).2.2)

theorem bounded (v : Variant) (n i : Nat) :
    WholeTraceSSA.Bounded env
      ((localOps v n i).map (ClockTranslation.operation env (i * pitch v)))
      (fun _ ↦ 0 + i * (2 * capacity v)) (fun _ ↦ 2 * capacity v) := by
  intro key member
  unfold ClockTranslation.operation at member
  rw [WholeTraceSSA.retimed_identities] at member
  have histories := local_histories v n i
  simp only [WholeTraceSSA.identities, histories.1, histories.2, List.mem_append,
    List.mem_map] at member
  have sizeBound := (size_valid v n i).2
  rcases member with ⟨q, ⟨slot, inside, rfl⟩, rfl⟩ | ⟨c, ⟨slot, inside, rfl⟩, rfl⟩
  all_goals
    have bound := List.mem_range.mp inside
    dsimp only [WholeTraceSSA.Inside, WholeTraceSSA.quantum, WholeTraceSSA.classical]
    unfold offset
    constructor <;> nlinarith

theorem every_count (v : Variant) (n : Nat) : WholeTraceSSA.check env (scheduled v n) = true :=
  WholeTraceSSA.loop_checked env (DecodeBatching.jobs n (capacity v))
    (fun i ↦ (localOps v n i).map (ClockTranslation.operation env (i * pitch v)))
    (fun _ ↦ 0) (fun _ ↦ 2 * capacity v) (fun i _ ↦ local_checked v n i)
    (fun i _ ↦ bounded v n i)

#verify_clean base_histories
#verify_clean local_histories
#verify_clean local_checked
#verify_clean bounded
#verify_clean every_count
end FormalRV.Examples.StreamingMaintenance.FamilySSA
