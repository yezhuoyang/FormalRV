import FormalRV.Examples.GE2021PreparationShared.PlacementMemory
import FormalRV.QParamSpecSys.Relocation.ResourceAllocationHistory

/-! The historical allocation interface is proved on the extraction once and
transported to every caller. Released identities remain in this SSA history. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementAllocations
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round WholeTraceSSA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem seed : allocations Resource.program.env LeafInput.leafOps =
    (List.range 728).map (fun i ↦ ((Reg.anc, i) : Lifetimes.Key)) := by rfl

theorem placed (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data+729 ≤ ancilla) :
    allocations (envOf globals) (PlacementTemplate.ops globals data ancilla syndrome epoch) =
      (List.range 728).map (fun i ↦ ((Reg.anc, ancilla+i) : Lifetimes.Key)) := by
  rw [(transported_histories (ClosedOperationEnvironment.images Resource.program.env (envOf globals)
    (PlacementTemplate.ops globals data ancilla syndrome epoch)
    (PlacementContract.closed globals data ancilla syndrome epoch))).1,
    OperandNormalization.qubit_fn, List.map_id]
  rw [(transported_histories (OperandNormalization.images Resource.program.env
    (PlacementTemplate.ops globals data ancilla syndrome epoch))).1,
    OperandNormalization.qubit_fn, List.map_id,
    PlacementTemplate.normalized, PlacementTemplate.reference, ResourceAllocationHistory.clock]
  unfold PlacementTemplate.relocated
  rw [ResourceAllocationHistory.image (PlacementBounds.images data ancilla syndrome separate), seed,
    List.map_map]
  rfl

#verify_clean seed
#verify_clean placed
end FormalRV.Examples.GE2021PreparationShared.PlacementAllocations
