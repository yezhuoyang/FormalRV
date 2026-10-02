import FormalRV.Examples.GE2021PreparationShared.CallerExecution

/-! Historical SSA for the complete caller. Retired ancilla identities remain in
the history; disjoint address intervals, rather than physical release, permit the
second allocation family. Record uniqueness comes from the admitted protocol. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerSSA
open FormalRV.System.SysProg QParamSpecSys WholeTraceSSA
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

def names (base : Nat) : List Lifetimes.Key :=
  (List.range 20385).map (fun i ↦ (.anc, base+i))

theorem call_history (abase sbase epoch : Nat) :
    allocations env (RelocatedOperations.atEpoch abase sbase epoch) = names abase := by
  have normal := (transported_histories
    (OperandNormalization.images env (RelocatedOperations.atEpoch abase sbase epoch))).1
  rw [OperandNormalization.qubit_fn, List.map_id, RelocatedOperations.normalized_epoch] at normal
  rw [normal, RetainedRelocation.operations,
    (transported_histories (RegisterOffset.images env (RetainedRelocation.quantum abase)
      (RetainedRelocation.classical sbase) _)).1]
  have clock : allocations env (RetainedPreparation.ops.map
      (ClockTranslation.operation env epoch)) = allocations env RetainedPreparation.ops := by
    simp only [allocations, List.flatMap_map]
    apply List.flatMap_congr
    intro op _
    rfl
  rw [clock, RetainedStorage.allocation_history]
  simp only [RetainedStorage.privateKeys, names, List.map_map, Function.comp_def,
    RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
    RetainedRelocation.quantum, Nat.add_comm]

theorem history : allocations env CallerTrace.operations = names 17 ++ names 30000 := by
  simp only [CallerTrace.operations, allocations_append, call_history]
  change names 17 ++ ([] ++ ([] ++ (names 30000 ++ ([] ++ [])))) = _
  simp only [List.nil_append, List.append_nil]

theorem unique : (allocations env CallerTrace.operations).Nodup := by
  rw [history]
  have each (base : Nat) : (names base).Nodup :=
    List.nodup_range.map (by intro i j same; have h := congrArg Prod.snd same; dsimp at h; omega)
  apply List.nodup_append.mpr
  refine ⟨each 17, each 30000, ?_⟩
  intro a ha b hb equal
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  have hi := List.mem_range.mp hi
  have hj := List.mem_range.mp hj
  have indices := congrArg Prod.snd equal
  dsimp at indices
  omega

theorem checked : WholeTraceSSA.check env CallerTrace.operations = true :=
  of_histories unique (ProtocolSSA.all_writes_unique CallerProtocol.execution.choose_spec.1
    (by simp only [Protocol.initial, List.map_nil, List.nodup_nil]))

theorem actual : WholeTraceSSA.check RelocationInput.program.env CallerTrace.operations = true :=
  transported_checked (ClosedOperationEnvironment.images env RelocationInput.program.env
    CallerTrace.operations CallerTrace.closed) checked

#verify_clean call_history
#verify_clean history
#verify_clean unique
#verify_clean checked
#verify_clean actual
end FormalRV.Examples.GE2021PreparationShared.CallerSSA
