import FormalRV.Examples.GE2021PreparationShared.WholeCertificate
import FormalRV.QParamSpecSys.CallMemory.BorrowedExecution

/-! The preparation boundary before the standalone example's final release.
The three saved phases return 729 ready qubits; their proofs are reused without
executing the encoder or unrolling maintenance. The final release remains the
caller's responsibility. This is an exact prefix of the parsed compiler output. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedPreparation
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput
open CallMemoryRuleAssembly CallMemoryPortTransport PrimitiveCallMemoryPorts
open PreparationLoopMemory (resident resident_count)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def body := SysProg.seq allocation (PrimitiveSourcePrefix.attach operations PreparationLoop.loop)
def ops := AllocationLoop.operations ++ operations ++ PreparationProtocolSource.operations []

theorem partition : WholeSource.operations = ops ++ [FinalRelease.op] := rfl

theorem source (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets [] [] active 0 body ops := by
  have encoder := PrimitiveSourcePrefix.source operations
    (fun op member ↦ (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp EncoderInput.normalized op member)).1)
    (PreparationProtocolSource.source [] active fresh)
  simp only [List.nil_append, WholeSource.normalized] at encoder
  simpa only [body, ops, List.append_assoc] using
    Expands.seq (AllocationLoop.source active) encoder

noncomputable def block (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceServices.Block Input.timing Input.program.gadgets []
      (PlacementContract.fields []) (VerifiedResources.factoryDemand []) [] active 0 body :=
  SourceFamilyAssembly.sequence (WholeSource.allocationBlock active)
    (PrimitivePrefixAssembly.block operations
      (fun op member ↦ (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp EncoderInput.normalized op member)).1)
      (PreparationMemory.block [] active fresh))

theorem exact_ops (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block active fresh).groups.flatMap GadgetServices.CertifiedGroup.ops = ops :=
  (block active fresh).layout.expands.unique (source active fresh)

theorem physical_actions : CallMemoryIterations.actions WholePhysical.phase 3 =
    ops.map CallMemory.Action.primitive := by
  rw [ops, List.map_append, List.map_append, ← WholeMemory.allocation_actions]
  change _ ++ (_ ++ (_ ++ [])) = _
  simp only [List.append_nil, List.append_assoc]
  rfl

theorem opaque_actions : CallMemoryIterations.actions WholeMemory.phase 3 =
    (block [] (by rfl)).actions := by
  change _ ++ (_ ++ (_ ++ [])) = _ ++
    ((operations.map (instantiateOp [] 0)).map CallMemory.Action.primitive ++ _)
  rw [WholeSource.normalized]
  change _ ++ (_ ++ (_ ++ [])) =
    AllocationLoop.operations.map CallMemory.Action.primitive ++ (_ ++ _)
  rw [← WholeMemory.allocation_actions]
  simp only [List.append_nil]
  rfl

theorem physical_rule : Rule Input.timing env
    (CallMemory.events env (ops.map CallMemory.Action.primitive))
    [] resident 0 11396320 1358 := by
  have saved := CallMemoryRuleAssembly.iterations WholePhysical.phase WholeMemory.ports
    WholeMemory.time 1358 3
    (by intro i j order; unfold WholeMemory.time; split_ifs <;> omega)
    (by intro i _; unfold WholeMemory.ports; split_ifs <;> simp [resident_count])
    (fun i inside ↦ WholePhysical.local_rule i (by omega))
  exact Eq.mp (congrArg (fun actions ↦ Rule Input.timing env
    (CallMemory.events env actions) [] resident 0 11396320 1358) physical_actions) saved

theorem opaque_rule : Rule Input.timing env
    (CallMemory.events env (block [] (by rfl)).actions) [] resident 0 11396320 1358 := by
  have saved := CallMemoryRuleAssembly.iterations WholeMemory.phase WholeMemory.ports
    WholeMemory.time 1358 3
    (by intro i j order; unfold WholeMemory.time; split_ifs <;> omega)
    (by intro i _; unfold WholeMemory.ports; split_ifs <;> simp [resident_count])
    (fun i inside ↦ WholeMemory.local_rule i (by omega))
  exact Eq.mp (congrArg (fun actions ↦ Rule Input.timing env
    (CallMemory.events env actions) [] resident 0 11396320 1358) opaque_actions) saved

theorem physical_execution : ∃ after,
    CallMemory.run Input.timing env (CallMemory.events env (ops.map CallMemory.Action.primitive))
      (CallMemory.initial []) = some after ∧ Boundary resident 11396320 1358 after ∧ Coherent after :=
  physical_rule _ (Boundary.of_closed (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])

theorem opaque_execution : ∃ after,
    CallMemory.run Input.timing env (CallMemory.events env (block [] (by rfl)).actions)
      (CallMemory.initial []) = some after ∧ Boundary resident 11396320 1358 after ∧ Coherent after :=
  opaque_rule _ (Boundary.of_closed (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])

noncomputable def memory : CallMemory.Certificate Input.timing env (block [] (by rfl)).actions [] where
  final := opaque_execution.choose
  executed := opaque_execution.choose_spec.1
  uniqueInputs := by decide
  closed := opaque_execution.choose_spec.2.1.closed.frames

noncomputable def primitive : CallMemory.Certificate Input.timing env
    (ops.map CallMemory.Action.primitive) [] where
  final := physical_execution.choose
  executed := physical_execution.choose_spec.1
  uniqueInputs := by decide
  closed := physical_execution.choose_spec.2.1.closed.frames

theorem protocol : ∃ after, Protocol.run Input.timing env ops (Protocol.initial []) = some after ∧
    Protocol.complete after = true := by
  obtain ⟨after, ran, complete⟩ := WholeProtocol.execution
  rw [partition, Protocol.run_append] at ran
  obtain ⟨middle, first, last⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨released, step, done⟩ := Option.bind_eq_some_iff.mp last
  have result : released = after := Option.some.inj done
  have records : after.records = middle.records := by
    rw [← result, Protocol.step_eq_advance step]
    change middle.records ++ [] = middle.records
    exact List.append_nil _
  exact ⟨middle, first, by simpa only [Protocol.complete, records] using complete⟩

noncomputable def ledger := primitive.final.outside

theorem lifetime : Lifetimes.run Input.timing env ops (Lifetimes.initial []) = some ledger := by
  have saved := PrimitiveCallMemory.to_lifetime primitive
  rw [PublicProtocolCoordinates.ordered protocol.choose_spec.1] at saved
  exact saved

theorem ordered : CallLifetimeContract.ordered env ops = ops :=
  PublicProtocolCoordinates.ordered protocol.choose_spec.1

theorem borrowed : CallLifetimeContract.borrowed env ops = [] := by
  have inferred := BorrowedExecution.ports_of_run lifetime (by simp)
    (by intro key absent; cases absent)
  exact List.perm_nil.mp inferred

theorem ports : (ledger.live.map Lifetimes.Lease.key).Perm resident :=
  physical_execution.choose_spec.2.1.ports

theorem ready : ∀ lease ∈ ledger.live, lease.busyUntil ≤ 11396320 :=
  physical_execution.choose_spec.2.1.closed.ready

theorem physical_peak : ledger.peak ≤ 1358 := physical_execution.choose_spec.2.1.closed.localPeak
theorem reserved_peak : memory.final.peak ≤ 1358 := opaque_execution.choose_spec.2.1.closed.peak
theorem returned_count : ledger.live.length = 729 := by
  simpa only [List.length_map, resident_count] using ports.length_eq

theorem upper : TextResourceAudit.completionNs Input.timing env ops ≤ 11396320 := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mp WholeServices.upper window
  rw [partition, MachineContract.traceWindows, List.map_append]
  exact List.mem_append_left _ member

#verify_clean partition
#verify_clean source
#verify_clean block
#verify_clean exact_ops
#verify_clean physical_actions
#verify_clean opaque_actions
#verify_clean physical_rule
#verify_clean opaque_rule
#verify_clean physical_execution
#verify_clean opaque_execution
#verify_clean memory
#verify_clean primitive
#verify_clean protocol
#verify_clean lifetime
#verify_clean ordered
#verify_clean borrowed
#verify_clean ports
#verify_clean ready
#verify_clean physical_peak
#verify_clean reserved_peak
#verify_clean returned_count
#verify_clean upper
end FormalRV.Examples.GE2021PreparationShared.RetainedPreparation
