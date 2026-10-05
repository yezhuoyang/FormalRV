import FormalRV.Examples.GadgetServices.ResolvedBatch
import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-! The actual nested-loop source uses resolved composite contracts instead of parent rechecking. -/
namespace FormalRV.Examples.GadgetServices.ResolvedBatchFile
open FormalRV.System.SysProg FormalRV.QParamSpecSys SourceServices
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/GadgetServices/resolved_batch_scopes.sysprog"

def caller := (ResolvedBatch.build [] [] 0 program.body).get (by decide +kernel)

def admission := (certifyBlock timing (VerifiedResources.factoryDemand [])
  specFields supply program caller).get (by decide +kernel)

theorem exact_source : Materialize.Expands program.gadgets program.witness [] [] 0 program.body
    (caller.groups.flatMap GadgetServices.CertifiedGroup.ops) := caller.layout.expands

theorem observed : TextResourceAudit.ScheduledMatches certificate 2 9700 := by decide +kernel

theorem allocation_ssa : (raw.flatMap (Lifetimes.allocationKeys program.env)).Nodup := by
  decide +kernel

theorem parameter_scope : ParameterScope.checkFile program.params program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load caller.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

#verify_clean caller
#verify_clean admission
#verify_clean exact_source
#verify_clean observed
#verify_clean allocation_ssa
#verify_clean parameter_scope
#verify_clean every_service
end FormalRV.Examples.GadgetServices.ResolvedBatchFile
