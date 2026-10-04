import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly
import FormalRV.QParamSpecSys.Execution.MixedProtocolExecution
import FormalRV.QParamSpecSys.Composition.ExecutionComposition
import FormalRV.QParamSpecSys.CallContracts.CallProofRegistry

/-! The compiler schedules two nested gadget trees concurrently on disjoint data qubits.
Local source admission is established once per instantiated callee. Caller construction has
fuel two and cannot descend through the five gadget layers: it must reuse the local proofs.
The independent finite certificate below cross-checks the resulting physical execution.
-/
namespace FormalRV.Examples.LocalGadgetScaling
open FormalRV.System.SysProg QParamSpecSys SourceServices
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/LocalGadgetScaling/nested_pair.sysprog"

def firstCall : SysProg := .call "layer4" [.lit 0] ⟨.lit 0, .ns⟩
def secondCall : SysProg := .call "layer4" [.lit 1] ⟨.lit 0, .ns⟩

def firstProof := (SourceServices.compile timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) 32 [] [] 0 firstCall).get (by decide +kernel)
def secondProof := (SourceServices.compile timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) 32 [] [] 0 secondCall).get (by decide +kernel)

def savedCalls := [CallProofRegistry.Entry.ofBlock firstProof,
  CallProofRegistry.Entry.ofBlock secondProof]

def proved : ProvenRegions timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) := CallProofRegistry.regions savedCalls

theorem registered_call_reused (fuel : Nat) :
    (compileUsing timing program.gadgets program.witness specFields
      (VerifiedResources.factoryDemand factories) proved (fuel + 1) [] [] 0 firstCall).isSome =
        true :=
  CallProofRegistry.assemble_present savedCalls (CallProofRegistry.Entry.ofBlock firstProof)
    (by simp [savedCalls]) fuel

theorem mismatched_context_refused :
    (proved [("q", 0)] [] 0 firstCall).isNone ∧
    (proved [] ["layer4"] 0 firstCall).isNone ∧
    (proved [] [] 1 firstCall).isNone ∧
    (proved [] [] 0 (.call "layer4" [.lit 2] ⟨.lit 0, .ns⟩)).isNone ∧
    (proved [] [] 0 (.call "layer4" [.lit 0] ⟨.lit 1, .ns⟩)).isNone ∧
    (proved [] [] 0 (.call "layer4" [.lit 0] ⟨.lit 0, .us⟩)).isNone := by
  decide +kernel

def caller := (compileUsing timing program.gadgets program.witness specFields
  (VerifiedResources.factoryDemand factories) proved 2 [] [] 0 program.body).get
  (by decide +kernel)

def admitted := (certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

theorem source_exact : Materialize.Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem call_boundary_count : caller.groups.length = 2 ∧ caller.actions.length = 2 := by
  decide +kernel

theorem missing_proof_refused : (compileUsing timing program.gadgets program.witness specFields
    (VerifiedResources.factoryDemand factories) (fun _ _ _ _ ↦ none) 32 [] [] 0 firstCall).isNone :=
  by decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1600 := by
  decide +kernel

def items := CallPlanAssembly.entries admitted.block.registry
def localProtocols := (items.mapM fun item ↦
  MixedProtocolExecution.certifyLocal timing program.env
    (CallLifetimeContract.ordered program.env item.ops) (Protocol.initial [])).get
      (by decide +kernel)
def localEvents := CallPlanAssembly.sourceEvents admitted
def localSchedule := localEvents.flatMap CallPlanAssembly.Event.ops
def physicalPlan := (CallPlanAssembly.assembleSource admitted).get (by decide +kernel)
def protocolPlan := (MixedProtocolExecution.weave timing program.env localSchedule
  localProtocols 0).get (by decide +kernel)

theorem protocol_from_local_proofs : ∃ output,
    Protocol.run timing program.env localSchedule (Protocol.initial []) = some output ∧
      Protocol.complete output = true := by
  obtain ⟨output, ran, records, _, _⟩ := protocolPlan.plan.execute
    (global := Protocol.initial []) (by decide +kernel) (by decide +kernel) rfl
  have done : Protocol.complete (MixedProtocolExecution.aggregate protocolPlan.final) = true :=
    by decide +kernel
  exact ⟨output, ran, (MixedProtocolExecution.complete_of_records_perm records).trans done⟩

/-- The final physical certificate is constructed from saved local callee proofs and caller
admission. The independently interpreted `certificate` above is not a premise. -/
theorem resources_from_local_proofs :
    ∃ result : VerifiedResources.Certificate timing program.env supply factories 2
      (Materialize.asProgram localSchedule), result.ledger.peak ≤ 2 := by
  obtain ⟨memory, ran, bound, _, keys⟩ := (CallPlanAssembly.source_execution physicalPlan).2
  obtain ⟨protocol, protocolRun, done⟩ := protocol_from_local_proofs
  let composed : ExecutionComposition.Certificate timing program.env localSchedule
      (Lifetimes.initial (CallPlanAssembly.sourceInputs admitted)) (Protocol.initial []) 2 :=
    ⟨memory, protocol, ran, protocolRun, bound⟩
  have capacity := admitted.machine_check (CallPlanAssembly.source_execution physicalPlan).1
    2 (by decide +kernel) (by decide +kernel)
  let result := ExecutionComposition.verified (dataWidth := 2) composed
    (by decide +kernel) (by decide +kernel)
    (CallPlanAssembly.closed_of_keys keys (by decide +kernel)) done capacity
  exact ⟨result, composed.peakBound⟩

theorem local_time : TextResourceAudit.completionNs timing program.env localSchedule = 1600 := by
  decide +kernel

#verify_clean firstProof
#verify_clean registered_call_reused
#verify_clean mismatched_context_refused
#verify_clean secondProof
#verify_clean caller
#verify_clean admitted
#verify_clean source_exact
#verify_clean all_services
#verify_clean call_boundary_count
#verify_clean missing_proof_refused
#verify_clean hand_observation
#verify_clean protocol_from_local_proofs
#verify_clean resources_from_local_proofs
#verify_clean local_time
end FormalRV.Examples.LocalGadgetScaling
