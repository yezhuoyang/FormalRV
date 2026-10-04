import FormalRV.Examples.GE2021PreparationShared.RetainedPreparation
import FormalRV.QParamSpecSys.Public.PublicRoutingComposition

/-! The returning preparation establishes every route in its own scope.
Opaque maintenance calls forget routes and export none; only their declarations
and the caller's direct decoder instructions are examined here. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedRouting
open FormalRV.System.SysProg QParamSpecSys EncoderInput RetainedPreparation
open PublicRoutingContract CallMemoryIterations
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem maintenance_safe (op : SysOp)
    (member : CallMemory.Action.primitive op ∈ (PreparationMemory.block [] [] (by rfl)).actions)
    (routes : List Protocol.Route) : Protocol.routeOK env ⟨[], routes, 0⟩ op = true := by
  rw [PreparationMemory.exact_actions] at member
  obtain ⟨batch, _, inside⟩ := List.mem_flatMap.mp member
  rcases List.mem_append.mp inside with call | decoder
  · obtain ⟨round, _, impossible⟩ := List.mem_flatMap.mp call
    simp [CallMemoryClosedFamily.body] at impossible
  · have same : op = PreparationProtocol.decoder [] batch := by simpa using decoder
    subst op
    rfl

theorem events : CallMemory.events env (block [] (by rfl)).actions =
    (List.range 3).flatMap (SortedCallMemoryIterations.piece env WholeMemory.phase) := by
  rw [← opaque_actions]
  exact CallMemoryRuleAssembly.canonical_events WholeMemory.phase WholeMemory.ports
    WholeMemory.time 1358 3
    (by intro i j order; unfold WholeMemory.time; split_ifs <;> omega)
    (by intro i _; unfold WholeMemory.ports; split_ifs <;> simp [PreparationLoopMemory.resident_count])
    (fun i legal ↦ WholeMemory.local_rule i (by omega))

theorem allocation : Execution Input.timing env []
    (CallMemory.events env (WholeMemory.phase 0)) [] := by
  change Execution _ _ _ (CallMemory.events env (actions AllocationLoop.actions 92)) _
  rw [WholeMemory.allocation_actions]
  exact PublicRoutingComposition.primitive (WholeProtocol.allocation_run 92)
    (PublicProtocolCoordinates.ordered (WholeProtocol.allocation_run 92))

theorem encoder : Execution Input.timing env []
    (CallMemory.events env (WholeMemory.phase 1)) EncoderProtocol.protocol.final.routes :=
  PublicRoutingComposition.primitive EncoderProtocol.protocol.run
    (PublicProtocolCoordinates.ordered EncoderProtocol.protocol.run)

theorem admitted : Admitted Input.timing env (block [] (by rfl)).actions := by
  obtain ⟨final, last⟩ := PublicRoutingComposition.passive Input.timing env
    (PreparationMemory.block [] [] (by rfl)).actions maintenance_safe
    EncoderProtocol.protocol.final.routes
  have first := PublicRoutingComposition.rename allocation (offset WholeMemory.phase 0 + ·)
  have second := PublicRoutingComposition.rename encoder (offset WholeMemory.phase 1 + ·)
  have third := PublicRoutingComposition.rename last (offset WholeMemory.phase 2 + ·)
  refine ⟨final, ?_⟩
  rw [events]
  change Execution _ _ _
    (SortedCallMemoryIterations.piece env WholeMemory.phase 0 ++
      (SortedCallMemoryIterations.piece env WholeMemory.phase 1 ++
        (SortedCallMemoryIterations.piece env WholeMemory.phase 2 ++ []))) _
  simp only [SortedCallMemoryIterations.piece, chunk, CallMemoryIds.sorted_indexed,
    List.append_nil]
  exact first.append (second.append third)

#verify_clean maintenance_safe
#verify_clean events
#verify_clean allocation
#verify_clean encoder
#verify_clean admitted
end FormalRV.Examples.GE2021PreparationShared.RetainedRouting
