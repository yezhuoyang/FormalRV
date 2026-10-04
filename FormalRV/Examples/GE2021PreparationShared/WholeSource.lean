import FormalRV.Examples.GE2021PreparationShared.AllocationLoop
import FormalRV.Examples.GE2021PreparationShared.FinalRelease
import FormalRV.Examples.GE2021PreparationShared.PreparationBounds
import FormalRV.QParamSpecSys.SourceAssembly.PrimitivePrefixAssembly

/-! Assemble the complete parsed preparation source. The encoder is literal;
allocation and maintenance remain structured loops, and calls retain their contracts. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeSource
open FormalRV.System.SysProg QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem normalized : EncoderInput.operations.map (instantiateOp [] 0) = EncoderInput.operations := by
  calc
    _ = EncoderInput.operations.map id := List.map_congr_left (fun op member ↦
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp EncoderInput.normalized op member)).2 |> of_decide_eq_true)
    _ = _ := List.map_id _

def allocationBlock (active : List String) : SourceServices.Block Input.timing Input.program.gadgets []
    (PlacementContract.fields []) (VerifiedResources.factoryDemand []) [] active 0 EncoderInput.allocation :=
  PrimitiveSourceAssembly.block (AllocationLoop.source active) (by rfl)

noncomputable def tailBlock (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceServices.Block Input.timing Input.program.gadgets []
      (PlacementContract.fields []) (VerifiedResources.factoryDemand []) [] active 0 EncoderInput.tail := by
  let assembled := SourceFamilyAssembly.sequence (PreparationMemory.block [] active fresh) (FinalRelease.block active)
  exact ⟨assembled.groups, assembled.actions, by rw [FinalRelease.tail_structure]; exact assembled.layout, assembled.registry⟩

noncomputable def block (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceServices.Block Input.timing Input.program.gadgets []
      (PlacementContract.fields []) (VerifiedResources.factoryDemand []) [] active 0 Input.program.body := by
  let encoder := PrimitivePrefixAssembly.block EncoderInput.operations
    (fun op member ↦ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp EncoderInput.normalized op member)).1)
    (tailBlock active fresh)
  let assembled := SourceFamilyAssembly.sequence (allocationBlock active) encoder
  exact ⟨assembled.groups, assembled.actions, by rw [EncoderInput.exact_source]; exact assembled.layout, assembled.registry⟩

def operations := AllocationLoop.operations ++ EncoderInput.operations ++
  PreparationProtocolSource.operations [] ++ [FinalRelease.op]

theorem source (active : List String) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets [] [] active 0 Input.program.body operations := by
  have tail : Expands Input.program.gadgets [] [] active 0 EncoderInput.tail
      (PreparationProtocolSource.operations [] ++ [FinalRelease.op]) := by
    rw [FinalRelease.tail_structure]
    exact .seq (PreparationProtocolSource.source [] active fresh) (FinalRelease.source active)
  have encoder := PrimitiveSourcePrefix.source EncoderInput.operations
    (fun op member ↦ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp EncoderInput.normalized op member)).1) tail
  simp only [List.nil_append, normalized] at encoder
  rw [EncoderInput.exact_source]
  simpa only [operations, List.append_assoc] using Expands.seq (AllocationLoop.source active) encoder

theorem exact_ops (active : List String) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block active fresh).groups.flatMap GadgetServices.CertifiedGroup.ops = operations :=
  (block active fresh).layout.expands.unique (source active fresh)

theorem exact_actions (active : List String) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block active fresh).actions =
      AllocationLoop.operations.map CallMemory.Action.primitive ++
      EncoderInput.operations.map CallMemory.Action.primitive ++
      (PreparationMemory.block [] active fresh).actions ++ [.primitive FinalRelease.op] := by
  change _ ++ ((EncoderInput.operations.map (instantiateOp [] 0)).map CallMemory.Action.primitive ++
    (_ ++ _)) = _
  rw [normalized]
  simp only [List.append_assoc]
  rfl

theorem encoder_routing_work : ProgramResourceBounds.work Input.timing EncoderInput.env [] .routing
    EncoderInput.operations = 3198000 := by decide +kernel

theorem routing_work : ProgramResourceBounds.work Input.timing EncoderInput.env [] .routing operations = 116922000 := by
  have allocation : ProgramResourceBounds.work Input.timing EncoderInput.env [] .routing AllocationLoop.operations = 0 := by
    apply (ServiceWorkTransport.iterations (fun i ↦ [AllocationLoop.op i]) 0 92 ?_).trans (by rfl)
    intro i _
    rfl
  rw [operations, ServiceWorkTransport.append, ServiceWorkTransport.append, ServiceWorkTransport.append,
    allocation, encoder_routing_work, EncoderInput.env, PreparationBounds.routing_work]
  rfl

theorem lower (supply : MachineContract.Supply) (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions operations candidate)
    (admitted : MachineContract.check Input.timing EncoderInput.env supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    116922000 ≤ MachineContract.capacity supply .routing *
      TextResourceAudit.completionNs Input.timing EncoderInput.env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same admitted .routing
  rw [routing_work] at bound
  exact bound

theorem fixed_lower (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions operations candidate)
    (admitted : MachineContract.check Input.timing EncoderInput.env Input.supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    9743500 ≤ TextResourceAudit.completionNs Input.timing EncoderInput.env candidate := by
  have bound := lower Input.supply candidate peak same admitted
  change 116922000 ≤ 12 * _ at bound
  omega

#verify_clean normalized
#verify_clean allocationBlock
#verify_clean tailBlock
#verify_clean block
#verify_clean source
#verify_clean exact_ops
#verify_clean exact_actions
#verify_clean encoder_routing_work
#verify_clean routing_work
#verify_clean lower
#verify_clean fixed_lower
end FormalRV.Examples.GE2021PreparationShared.WholeSource
