import FormalRV.QParamSpecSys.Normalization.NormalizedExecution
import FormalRV.QParamSpecSys.Normalization.OperandNormalizationAdmission

/-! Return an opaque service certificate from normalized coordinates to the original source.
This checks the same six canonical service axes and preserves the exact reservation. -/
namespace FormalRV.QParamSpecSys.NormalizedServiceContract
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

theorem check (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (parent : Reservation)
    (ops : List SysOp) :
    GadgetServices.check timing env (VerifiedResources.factoryDemand factories) parent
        (NormalizedExecution.operations env ops) =
      GadgetServices.check timing env (VerifiedResources.factoryDemand factories) parent ops := by
  have payload (items : List SysOp) :
      GadgetServices.check timing env (VerifiedResources.factoryDemand factories) parent
          (items.map (PayloadNormalization.operation env)) =
        GadgetServices.check timing env (VerifiedResources.factoryDemand factories)
          parent items := by
    simp only [GadgetServices.check, PayloadNormalization.service_peak]
    simp only [traceWindows, List.all_map, Function.comp_def, PayloadNormalization.start,
      PayloadNormalization.hold]
  rw [NormalizedExecution.operations, payload]
  exact (IdentityTransport.service_check OperandNormalization.identity timing factories
    (OperandNormalization.images env ops) parent).symm

def of_equal {timing : SysParams} {env : String → Nat}
    {factories : List VerifiedResources.FactoryFootprint} {ops : List SysOp}
    (saved : CertifiedGroup timing env (VerifiedResources.factoryDemand factories))
    (coordinates : NormalizedExecution.operations env ops = saved.ops) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand factories) :=
  ⟨saved.reservation, ops, by rw [← check, coordinates]; exact saved.accepted⟩

theorem timed (timing : SysParams) (env : String → Nat) (ops : List SysOp) :
    (NormalizedExecution.operations env ops).all (MachineContract.timed timing env) =
      ops.all (MachineContract.timed timing env) := by
  simp only [NormalizedExecution.operations, List.all_map, Function.comp_def,
    PayloadNormalization.timed, OperandNormalizationAdmission.timed]

#verify_clean check
#verify_clean of_equal
#verify_clean timed
end FormalRV.QParamSpecSys.NormalizedServiceContract
