import FormalRV.QParamSpecSys.CallExecution.SourceProtocolInterfaces
import FormalRV.QParamSpecSys.Composition.ExecutionComposition

/-! Close the canonical resource certificate using source admission and automatically assembled
local plans. The rule derives both global executions; no whole-program interpreter result is an
input. File/header units, source completion, and source ownership remain mandatory companions
of a whole-file claim, as in `ComposedSourceResources`.
-/
namespace FormalRV.QParamSpecSys.AutomaticSourceExecution
open FormalRV.System.SysProg FormalRV.QParamSys.Parser CallPlanAssembly
set_option autoImplicit false

theorem verified {timing : SysParams} {fields : List (String × Nat)}
    {supply : MachineContract.Supply} {file : SysFile}
    {factories : List VerifiedResources.FactoryFootprint}
    (source : SourceServices.Certificate timing (VerifiedResources.factoryDemand factories)
      fields supply file)
    (physical : SourceBuilt source)
    (protocol : ProtocolInterfaces.Region timing file.env
      ((sourceEvents source).flatMap Event.ops) (Protocol.initial []))
    (supported : ((sourceEvents source).flatMap Event.ops).all
      (VerifiedResources.supported file.env) = true)
    (factoryContracts : ((sourceEvents source).flatMap Event.ops).all
      (VerifiedResources.factoryFits timing file.env factories) = true)
    (durations : ((sourceEvents source).flatMap Event.ops).all
      (MachineContract.timed timing file.env) = true)
    (returned : VerifiedResources.closed physical.val.after.outside = true)
    (complete : Protocol.complete protocol.after = true) :
    ∃ result : VerifiedResources.Certificate timing file.env supply factories
      (source.totals.data.eval file.env)
      (Materialize.asProgram ((sourceEvents source).flatMap Event.ops)),
      result.ledger.peak ≤ source.budget.qubits := by
  obtain ⟨memory, memoryRun, capacity, budget, keys⟩ := (source_execution physical).2
  obtain ⟨output, protocolRun, records, _, _⟩ := protocol.execute
  let composed : ExecutionComposition.Certificate timing file.env
      ((sourceEvents source).flatMap Event.ops) (Lifetimes.initial (sourceInputs source))
      (Protocol.initial []) (min supply.qubits source.budget.qubits) :=
    ⟨memory, output, memoryRun, protocolRun, le_min capacity budget⟩
  let result := ExecutionComposition.verified composed supported factoryContracts
    (closed_of_keys keys returned)
    ((MixedProtocolExecution.complete_of_records_perm records).trans complete)
    (source.machine_check (source_execution physical).1 _ (Nat.min_le_left _ _) durations)
  exact ⟨result, budget⟩

#verify_clean verified
end FormalRV.QParamSpecSys.AutomaticSourceExecution
