import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25Completion
import FormalRV.QParamSpecSys.OwnershipAssembly

/-! Whole-call ownership for the actual optimized distance-25 component. Physical
capacity, protocol and the complete resource bounds still require their separate
certificates. The footprint of every call is tied to its proved source expansion. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Ownership
open FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_contract_fields machineFields "machine" from
  "FormalRV/Audit/Resource/PaperInputs/components/Gidney2025Surface25Fast/one.sysprog"
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)

theorem machine_declared :
    AuthoredResourceSpec.machineBinds machineFields program timing supply = true := by
  decide +kernel

def ownership : SourceOwnership.Certificate timing program := by ownership_by_parts

theorem whole_call_exclusion :
    ownership.regions.Pairwise (fun a b ↦ SourceOwnership.interferes a b = true →
      List.Disjoint a.footprint b.footprint) := ownership.pairwise_disjoint

#verify_clean machine_declared
#verify_clean ownership
#verify_clean whole_call_exclusion
end FormalRV.Audit.SystemPaperInputs.Surface25Ownership
