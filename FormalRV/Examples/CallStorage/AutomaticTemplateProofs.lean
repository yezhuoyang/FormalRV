import FormalRV.Examples.CallStorage.ReboundPairProofs
import FormalRV.QParamSpecSys.CallContracts.CallTemplateSynthesis

/-! Actual loop callers and mixed protocol traces specialized without handwritten maps.
The original local resource proof is the only supplied template; target identities and all
image obligations are reconstructed from the instantiated source body.
-/
namespace FormalRV.Examples.CallStorage.AutomaticTemplateProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize SourceServices
open ReboundPairProofs
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def magicTemplate : CallTemplateSynthesis.Template timing specFields :=
  ⟨"produceMagic", returned_magic.program.env, 0, 6000, returned_magic.sourceCall.ops,
    returned_magic.sourceCall.ops.map CallMemory.Action.primitive, template⟩

def automaticCaller := (CallTemplateSynthesis.assemble [magicTemplate]
  (gadgets := program.gadgets) (globals := program.witness)
  (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).get
    (by decide +kernel)

def automaticAdmission := (SourceServices.certifyBlock timing
  (VerifiedResources.factoryDemand factories) specFields supply program automaticCaller).get
    (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, automaticAdmission, source_completion⟩⟩

theorem exact_source : Expands program.gadgets program.witness [] [] 0 program.body
    (automaticCaller.groups.flatMap GadgetServices.CertifiedGroup.ops) :=
  automaticCaller.layout.expands

theorem peak : automaticAdmission.memory.final.peak ≤ 6 := automaticAdmission.memoryBudget

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load automaticAdmission.block.groups axis time ≤
      MachineContract.capacity supply axis := automaticAdmission.services_fit axis time

theorem missing_template_refused :
    (CallTemplateSynthesis.assemble [] (timing := timing) (gadgets := program.gadgets)
      (globals := program.witness) (fields := specFields)
      (extra := VerifiedResources.factoryDemand factories) 8 [] [] 0 program.body).isNone :=
  by decide +kernel

theorem unbound_actual_refused :
    (CallTemplateSynthesis.assemble [magicTemplate] (gadgets := program.gadgets)
      (globals := program.witness) (extra := VerifiedResources.factoryDemand factories)
      8 [] [] 0 (.call "produceMagic" [.var "missing"] ⟨.lit 0, .ns⟩)).isNone :=
  by decide +kernel

theorem recursive_context_refused :
    (CallTemplateSynthesis.assemble [magicTemplate] (gadgets := program.gadgets)
      (globals := program.witness) (extra := VerifiedResources.factoryDemand factories)
      8 [] ["produceMagic"] 0 (.call "produceMagic" [.lit 40] ⟨.lit 0, .ns⟩)).isNone :=
  by decide +kernel

def inference (targets : List SysOp) := IdentityInference.infer returned_magic.program.env
  program.env returned_magic.sourceCall.ops targets
  (returned_magic.sourceCall.ops.map CallMemory.Action.primitive)
  (targets.map CallMemory.Action.primitive)

theorem relocated_inferred : (inference IdentityContractProofs.sourceCall.ops).isSome :=
  by decide +kernel

theorem missing_release_refused :
    (inference (IdentityContractProofs.sourceCall.ops.take 2)).isNone := by decide +kernel

theorem changed_time_refused :
    (inference (IdentityContractProofs.sourceCall.ops.map
      (fun op ↦ {op with startAt := ⟨.lit 0, .ns⟩}))).isNone := by decide +kernel

def aliasSite (site : Site) : Site := {site with idx := .lit 40, hi := some (.lit 41)}

def aliasTarget := IdentityContractProofs.sourceCall.ops.map (fun op ↦
  {op with work := op.work.map aliasSite})

theorem workspace_alias_refused : (inference aliasTarget).isNone := by decide +kernel

def changeWork (op : SysOp) : SysOp :=
  match op.kind with
  | .requestAncilla _ => {op with kind := .requestAncilla (.lit 2)}
  | _ => op

theorem changed_work_refused :
    (inference (IdentityContractProofs.sourceCall.ops.map changeWork)).isNone := by decide +kernel

#verify_clean magicTemplate
#verify_clean automaticCaller
#verify_clean automaticAdmission
#verify_clean complete
#verify_clean exact_source
#verify_clean peak
#verify_clean every_service
#verify_clean missing_template_refused
#verify_clean unbound_actual_refused
#verify_clean recursive_context_refused
#verify_clean relocated_inferred
#verify_clean missing_release_refused
#verify_clean changed_time_refused
#verify_clean workspace_alias_refused
#verify_clean changed_work_refused
end FormalRV.Examples.CallStorage.AutomaticTemplateProofs

namespace FormalRV.Examples.MixedSystemCalls.AutomaticImages
open FormalRV.System.SysProg FormalRV.QParamSpecSys IdentityProofs
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def images := (IdentityInference.infer mixed_two.program.env Relocated.program.env
  mixed_two.ops Relocated.ops mixed_two.source_services.block.actions
  Relocated.source_services.block.actions).get (by decide +kernel)

def execution := IdentityTransport.execution images.mapping images.operations original

theorem peak : execution.memoryAfter.peak ≤ 6 := execution.peakBound

theorem decoder_records :
    (Protocol.recordKeys Relocated.program.env (Relocated.ops.flatMap SysOp.reads)) =
      (Protocol.recordKeys mixed_two.program.env (mixed_two.ops.flatMap SysOp.reads)).map
        images.mapping.classical := by decide +kernel

#verify_clean images
#verify_clean execution
#verify_clean peak
#verify_clean decoder_records
end FormalRV.Examples.MixedSystemCalls.AutomaticImages
