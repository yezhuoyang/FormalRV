import FormalRV.Examples.ScalableResourceBounds.PrimitiveLocalParts
import FormalRV.QParamSpecSys.CallContracts.CallTemplateSynthesis

/-! A segmented local proof becomes a reusable template without another admission run.
The existing source assembler reconstructs caller bindings and returns a complete admitted
program. A second caller scope relocates private identities while retaining the same timing. -/
namespace FormalRV.Examples.ScalableResourceBounds.PrimitiveTemplateParts
open FormalRV.System.SysProg FormalRV.QParamSpecSys PrimitiveLocalParts
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def template := CallTemplateSynthesis.Template.ofProof localProof

theorem original_seed : CallTemplateSynthesis.seed timing specFields program.env
    "preparePulse" 0 1600 raw (raw.map CallMemory.Action.primitive) = some template :=
  CallTemplateSynthesis.seed_eq template

def caller := (CallTemplateSynthesis.assemble [template]
  (gadgets := program.gadgets) (globals := program.witness)
  (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).get
    (by decide +kernel)

def admission := (SourceServices.certifyBlock timing
  (VerifiedResources.factoryDemand factories) specFields supply program caller).get
    (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admission, source_completion⟩⟩

theorem source_exact : Materialize.Expands program.gadgets program.witness [] [] 0
    program.body (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load caller.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

theorem qubits : admission.memory.final.peak ≤ 3 := admission.memoryBudget

def relocated := (CallTemplateSynthesis.assemble [template]
  (gadgets := program.gadgets) (globals := program.witness)
  (extra := VerifiedResources.factoryDemand factories) 8 [("data", 0), ("workspace", 40)] [] 0
  (.call "preparePulse" [.var "data", .var "workspace"] ⟨.lit 0, .ns⟩)).get (by decide +kernel)

theorem relocated_allocations :
    (relocated.groups.flatMap GadgetServices.CertifiedGroup.ops).flatMap
      (Lifetimes.allocationKeys program.env) = [(Reg.anc, 40), (Reg.anc, 41)] := by
  decide +kernel

theorem missing_template_refused :
    (CallTemplateSynthesis.assemble [] (timing := timing) (gadgets := program.gadgets)
      (globals := program.witness) (fields := specFields)
      (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).isNone := by
  decide +kernel

theorem unbound_input_refused :
    (CallTemplateSynthesis.assemble [template] (gadgets := program.gadgets)
      (globals := program.witness) (extra := VerifiedResources.factoryDemand factories)
      8 [] [] 0 (.call "preparePulse" [.lit 0, .var "missing"] ⟨.lit 0, .ns⟩)).isNone := by
  decide +kernel

#verify_clean template
#verify_clean original_seed
#verify_clean caller
#verify_clean admission
#verify_clean complete
#verify_clean source_exact
#verify_clean every_service
#verify_clean qubits
#verify_clean relocated
#verify_clean relocated_allocations
#verify_clean missing_template_refused
#verify_clean unbound_input_refused
end FormalRV.Examples.ScalableResourceBounds.PrimitiveTemplateParts
