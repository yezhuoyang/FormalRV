import FormalRV.Examples.CallStorage.AutomaticTemplateProofs

/-! Seed two gadget proofs once, then infer all four nested call specializations from source.
No list of target bases, target renaming function or per-call image proof is supplied.
-/
namespace FormalRV.Examples.CallStorage.AutomaticNestedProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize SourceServices
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallStorage/automatic_nested.sysprog"

def magic := (program.gadgets.find? (fun g ↦ g.name == "produceMagic")).get (by decide +kernel)
def envelope := (program.gadgets.find? (fun g ↦ g.name == "envelope")).get (by decide +kernel)

def magicBody := (CallTemplateSynthesis.assemble [] (timing := timing)
  (gadgets := program.gadgets) (globals := program.witness) (fields := specFields)
  (extra := VerifiedResources.factoryDemand factories) 8 [("base", 0)] ["produceMagic"] 0
  magic.body).get (by decide +kernel)

def magicTemplate := (CallTemplateSynthesis.seed timing specFields program.env "produceMagic"
  0 6000 (magicBody.groups.flatMap GadgetServices.CertifiedGroup.ops) magicBody.actions).get
    (by decide +kernel)

def envelopeBody := (CallTemplateSynthesis.assemble [magicTemplate]
  (gadgets := program.gadgets) (globals := program.witness)
  (extra := VerifiedResources.factoryDemand factories) 8 [("base", 0)] ["envelope"] 0
  envelope.body).get (by decide +kernel)

def envelopeTemplate := (CallTemplateSynthesis.seed timing specFields program.env "envelope"
  0 6000 (envelopeBody.groups.flatMap GadgetServices.CertifiedGroup.ops) envelopeBody.actions).get
    (by decide +kernel)

def caller := (CallTemplateSynthesis.assemble [magicTemplate, envelopeTemplate]
  (gadgets := program.gadgets) (globals := program.witness)
  (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).get
    (by decide +kernel)

def admitted := (SourceServices.certifyBlock timing (VerifiedResources.factoryDemand factories)
  specFields supply program caller).get (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admitted, source_completion⟩⟩

theorem source_exact : Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admitted.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admitted.services_fit axis time

theorem qubits : admitted.memory.final.peak ≤ 12 := admitted.memoryBudget

theorem observed : TextResourceAudit.ScheduledMatches certificate 12 6000 := by decide +kernel

theorem refused_missing_child :
    (CallTemplateSynthesis.assemble [envelopeTemplate]
      (gadgets := program.gadgets) (globals := program.witness)
      (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).isNone :=
  by decide +kernel

#verify_clean magicTemplate
#verify_clean envelopeBody
#verify_clean envelopeTemplate
#verify_clean caller
#verify_clean admitted
#verify_clean complete
#verify_clean source_exact
#verify_clean every_service
#verify_clean qubits
#verify_clean observed
#verify_clean refused_missing_child
end FormalRV.Examples.CallStorage.AutomaticNestedProofs
