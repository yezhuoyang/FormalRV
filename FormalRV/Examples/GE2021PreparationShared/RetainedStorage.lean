import FormalRV.Examples.GE2021PreparationShared.RetainedInput
import FormalRV.QParamSpecSys.CallExecution.ReadyPortStorage
import FormalRV.QParamSpecSys.LowerBounds.CallReservationFloor

/-! Seal the returning preparation's canonical storage and opaque-memory contract.
No local execution is recomputed: the named public budget, private identities and
ready output ports are linked to the saved three-phase proof. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedStorage
open FormalRV.System.SysProg QParamSpecSys EncoderInput RetainedPreparation
open PreparationLoopMemory (resident resident_count)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "storage"
noncomputable def storage : CallLifetimeContract.Certificate Input.timing env RetainedInput.fields
    "prepareYReturn" 0 11396320 ops :=
  ReadyPortStorage.ofReadyRun ⟨1358, 11396320⟩ RetainedInput.declared_budget
    (by simpa only [resident_count] using RetainedInput.declared_returns)
    ordered lifetime physical_peak (by decide) (by decide)
    (by intro op member; exact ⟨Nat.zero_le _,
          (TextResourceAudit.completion_le_iff _ _ _ _).mp upper _
            (List.mem_map.mpr ⟨op, member, rfl⟩)⟩)
    ports ready

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "local_inputs"
theorem local_inputs : SourceServices.localInputs env ops = [] := by
  rw [SourceServices.localInputs, ordered, borrowed]

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "first_call"
theorem first_call : CallMemory.Action.call (PreparationMemory.summaries 0 0) ∈
    (block [] (by rfl)).actions := by
  change _ ∈ (WholeSource.allocationBlock []).actions ++
    (_ ++ (PreparationMemory.block [] [] (by rfl)).actions)
  apply List.mem_append_right
  apply List.mem_append_right
  rw [PreparationMemory.exact_actions]
  apply List.mem_flatMap.mpr
  refine ⟨0, by decide, ?_⟩
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨0, by decide, List.mem_singleton_self _⟩

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "reserved_exact"
theorem reserved_exact : memory.final.peak = 1358 := by
  have floor := CallReservationFloor.action memory first_call
  change (PlacementMemory.borrowed 0 729).length + 629 ≤ memory.final.peak at floor
  rw [PlacementMemory.borrowed_count] at floor
  exact Nat.le_antisymm reserved_peak floor

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "localMemory"
noncomputable def localMemory : CallMemory.Certificate Input.timing env
    (block [] (by rfl)).actions (SourceServices.localInputs env ops) :=
  ReadyPortStorage.memoryInputs memory _ local_inputs

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "proof"
noncomputable def proof : CallContractAssembly.LocalProof Input.timing env RetainedInput.fields
    "prepareYReturn" 0 11396320 ops (block [] (by rfl)).actions where
  storage := storage
  memory := localMemory
  memoryBound := reserved_peak
  physicalBound := by change ledger.peak ≤ memory.final.peak; rw [reserved_exact]; exact physical_peak
  returns := opaque_execution.choose_spec.2.1.ports.trans ports.symm

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "privateKeys"
def privateKeys := (List.range 20385).map (fun i ↦ ((Reg.anc, i) : Lifetimes.Key))

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "allocation_history"
theorem allocation_history : WholeTraceSSA.allocations env ops = privateKeys := by
  have saved := WholeAllocations.history
  rw [partition, WholeTraceSSA.allocations_append] at saved
  change WholeTraceSSA.allocations env ops ++ [] = privateKeys at saved
  simpa only [List.append_nil] using saved

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "private_exact"
theorem private_exact : (ops.flatMap (LifetimeFrame.opened env)).eraseDups = privateKeys := by
  change (WholeTraceSSA.allocations env ops).eraseDups = privateKeys
  rw [allocation_history]
  apply ReadyPortStorage.erase_unique
  exact List.nodup_range.map (fun _ _ same ↦ congrArg Prod.snd same)

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "retained"
theorem retained : CallLifetimeContract.retained (SourceServices.localInputs env ops)
    storage.ledger = ledger.live := by
  rw [local_inputs]
  simp only [CallLifetimeContract.retained, List.contains_nil, Bool.not_false, List.filter_true]
  rfl

noncomputable def summary : CallMemory.Summary := ⟨0, 11396320, [], privateKeys, 1358, ledger.live⟩

theorem summary_exact : SourceServices.memorySummary storage proof.memory = summary :=
  CallSummaryAssembly.summary_eq storage proof.memory [] privateKeys 1358 ledger.live
    local_inputs private_exact reserved_exact retained

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "public_memory"
theorem public_memory : GadgetInterfaceSpec.Matches RetainedInput.declaration env
    (SourceServices.memorySummary storage proof.memory) := by
  rw [summary_exact]
  constructor
  · exact List.Perm.refl []
  · change (Lifetimes.keysOf env 1 RetainedInput.declaration.privateSites).Perm
      privateKeys
    have literal : Lifetimes.keysOf env 1 RetainedInput.declaration.privateSites = privateKeys := by
      change (List.range 20385).map (fun i ↦ ((Reg.anc, 0+i) : Lifetimes.Key)) ++ [] = _
      simp only [List.append_nil, Nat.zero_add]
      rfl
    rw [literal]
  · change (Lifetimes.keysOf env 1 RetainedInput.declaration.returns).Perm
      (ledger.live.map Lifetimes.Lease.key)
    change ((List.range 729).map (fun i ↦ ((Reg.anc, 0+i) : Lifetimes.Key)) ++ []).Perm _
    simp only [List.append_nil, Nat.zero_add]
    exact ports.symm
  · rfl

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "publicStorage"
noncomputable def publicStorage : GadgetInterfaceSpec.MemoryEvidence RetainedInput.declaration
    Input.timing env RetainedInput.fields "prepareYReturn" 0 11396320 ops
    (block [] (by rfl)).actions := ⟨proof, public_memory⟩

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "routing_work"
theorem routing_work : ProgramResourceBounds.work Input.timing env [] .routing ops = 116922000 := by
  have tail_zero : ProgramResourceBounds.work Input.timing env [] .routing [FinalRelease.op] = 0 := rfl
  have joined := ServiceWorkTransport.append Input.timing env [] .routing ops [FinalRelease.op]
  have erased := joined.trans ((congrArg
    (fun value ↦ ProgramResourceBounds.work Input.timing env [] .routing ops + value)
    tail_zero).trans (Nat.add_zero _))
  exact erased.symm.trans WholeSource.routing_work

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/retained-storage-progress.txt" "every_schedule"
/-- The lower theorem admits arbitrary retimings and reorderings, provided they
obey the machine and the same public output-ownership postcondition. -/
theorem every_schedule {candidate : List SysOp} {after : Lifetimes.Ledger}
    (same : ProgramResourceBounds.SameInstructions ops candidate)
    (ran : Lifetimes.run Input.timing env candidate (Lifetimes.initial []) = some after)
    (returned : (after.live.map Lifetimes.Lease.key).Perm resident)
    (admitted : MachineContract.check Input.timing env Input.supply after.peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    729 ≤ after.peak ∧ 9743500 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  have qubits := ReadyPortStorage.returned_floor (Lifetimes.initial_live_le_peak []) ran returned
  rw [resident_count] at qubits
  have time := ServiceWorkReuse.every_machine_schedule same admitted .routing
  rw [routing_work] at time
  change 116922000 ≤ 12 * _ at time
  exact ⟨qubits, by omega⟩

#verify_clean storage
#verify_clean local_inputs
#verify_clean first_call
#verify_clean reserved_exact
#verify_clean localMemory
#verify_clean proof
#verify_clean allocation_history
#verify_clean private_exact
#verify_clean retained
#verify_clean summary_exact
#verify_clean public_memory
#verify_clean publicStorage
#verify_clean routing_work
#verify_clean every_schedule
end FormalRV.Examples.GE2021PreparationShared.RetainedStorage
