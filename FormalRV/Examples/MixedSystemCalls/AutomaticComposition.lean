import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly
import FormalRV.QParamSpecSys.Execution.MixedProtocolExecution
import FormalRV.QParamSpecSys.Composition.ExecutionComposition
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.Examples.MixedSystemCalls.AutomaticCompositionTwoOrder
import FormalRV.Examples.MixedSystemCalls.AutomaticCompositionThreeOrder

/-! Automatically compose local memory and protocol proofs for real nested-call/loop programs.
The local protocols here have no incoming classical records. Cross-call record transfers require
an explicit interface and `MixedProtocolExecution.Transfer`; they must not be silently initialized.
-/
namespace FormalRV.Examples.MixedSystemCalls.AutomaticComposition
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

namespace Two

def caller := items.flatMap fun item ↦ match item with
  | .primitive op => [op] | .call _ => []
def callees := items.filterMap fun item ↦ match item with
  | .call contract => some contract.ops | .primitive _ => none
def locals := ((caller :: callees).mapM fun body ↦
  MixedProtocolExecution.certifyLocal timing program.env
    (CallLifetimeContract.ordered program.env body) (Protocol.initial [])).get (by decide +kernel)
def physicalPlan := (CallPlanAssembly.assembleSource source_services).get (by decide +kernel)
def protocolPlan := (MixedProtocolExecution.weave timing program.env scheduled locals 0).get
  (by decide +kernel)

theorem all_local_work_finished :
    MixedProtocolExecution.pending protocolPlan.final = [] := by decide +kernel

theorem constructed_protocol : ∃ output,
    Protocol.run timing program.env scheduled (Protocol.initial []) = some output ∧
      Protocol.complete output = true := by
  obtain ⟨output, ran, records, _, _⟩ := protocolPlan.plan.execute
    (global := Protocol.initial []) (by decide +kernel) (by decide +kernel) rfl
  have completed : Protocol.complete (MixedProtocolExecution.aggregate protocolPlan.final) = true :=
    by decide +kernel
  exact ⟨output, ran, (MixedProtocolExecution.complete_of_records_perm records).trans completed⟩

/-- Both canonical executions follow from local proofs and checked ordering/separation.
The previously generated whole-program interpreter certificates are not premises. -/
theorem constructed_execution : ∃ composed : ExecutionComposition.Certificate timing program.env
    scheduled (Lifetimes.initial (CallPlanAssembly.sourceInputs source_services))
      (Protocol.initial []) 6, Protocol.complete composed.protocolAfter = true ∧
      VerifiedResources.closed composed.memoryAfter = true := by
  obtain ⟨memory, ran, bound, _, ownership⟩ := (CallPlanAssembly.source_execution physicalPlan).2
  obtain ⟨protocol, accepted, completed⟩ := constructed_protocol
  exact ⟨⟨memory, protocol, ran, accepted, bound⟩, completed,
    CallPlanAssembly.closed_of_keys ownership (by decide +kernel)⟩

theorem automatic_resource_certificate :
    ∃ result : VerifiedResources.Certificate timing program.env supply factories 2
      (Materialize.asProgram scheduled), result.ledger.peak ≤ 6 := by
  obtain ⟨composed, complete, closed⟩ := constructed_execution
  have capacity := source_services.machine_check (CallPlanAssembly.source_execution physicalPlan).1
    6 (by decide +kernel) (by decide +kernel)
  let result := ExecutionComposition.verified (dataWidth := 2) composed
    (by decide +kernel) (by decide +kernel) closed complete capacity
  exact ⟨result, composed.peakBound⟩

theorem concrete_completion : TextResourceAudit.completionNs timing program.env scheduled =
    23800 := by decide +kernel

#verify_clean all_local_work_finished
#verify_clean constructed_protocol
#verify_clean constructed_execution
#verify_clean automatic_resource_certificate
#verify_clean concrete_completion
#verify_clean exact_source_order
end Two

namespace Three
def caller := items.flatMap fun item ↦ match item with
  | .primitive op => [op] | .call _ => []
def callees := items.filterMap fun item ↦ match item with
  | .call contract => some contract.ops | .primitive _ => none
def locals := ((caller :: callees).mapM fun body ↦
  MixedProtocolExecution.certifyLocal timing program.env
    (CallLifetimeContract.ordered program.env body) (Protocol.initial [])).get (by decide +kernel)
def physicalPlan := (CallPlanAssembly.assembleSource source_services).get (by decide +kernel)
def protocolPlan := (MixedProtocolExecution.weave timing program.env scheduled locals 0).get
  (by decide +kernel)

theorem all_local_work_finished :
    MixedProtocolExecution.pending protocolPlan.final = [] := by decide +kernel
theorem constructed_protocol : ∃ output,
    Protocol.run timing program.env scheduled (Protocol.initial []) = some output ∧
      Protocol.complete output = true := by
  obtain ⟨output, ran, records, _, _⟩ := protocolPlan.plan.execute
    (global := Protocol.initial []) (by decide +kernel) (by decide +kernel) rfl
  have completed : Protocol.complete (MixedProtocolExecution.aggregate protocolPlan.final) = true :=
    by decide +kernel
  exact ⟨output, ran, (MixedProtocolExecution.complete_of_records_perm records).trans completed⟩
theorem constructed_execution : ∃ composed : ExecutionComposition.Certificate timing program.env
    scheduled (Lifetimes.initial (CallPlanAssembly.sourceInputs source_services))
      (Protocol.initial []) 6, Protocol.complete composed.protocolAfter = true ∧
      VerifiedResources.closed composed.memoryAfter = true := by
  obtain ⟨memory, ran, bound, _, ownership⟩ := (CallPlanAssembly.source_execution physicalPlan).2
  obtain ⟨protocol, accepted, completed⟩ := constructed_protocol
  exact ⟨⟨memory, protocol, ran, accepted, bound⟩, completed,
    CallPlanAssembly.closed_of_keys ownership (by decide +kernel)⟩
theorem automatic_resource_certificate :
    ∃ result : VerifiedResources.Certificate timing program.env supply factories 2
      (Materialize.asProgram scheduled), result.ledger.peak ≤ 6 := by
  obtain ⟨composed, complete, closed⟩ := constructed_execution
  have capacity := source_services.machine_check (CallPlanAssembly.source_execution physicalPlan).1
    6 (by decide +kernel) (by decide +kernel)
  let result := ExecutionComposition.verified (dataWidth := 2) composed
    (by decide +kernel) (by decide +kernel) closed complete capacity
  exact ⟨result, composed.peakBound⟩
theorem concrete_completion : TextResourceAudit.completionNs timing program.env scheduled =
    35700 := by decide +kernel
#verify_clean all_local_work_finished
#verify_clean constructed_protocol
#verify_clean constructed_execution
#verify_clean automatic_resource_certificate
#verify_clean concrete_completion
#verify_clean exact_source_order
end Three
end FormalRV.Examples.MixedSystemCalls.AutomaticComposition
