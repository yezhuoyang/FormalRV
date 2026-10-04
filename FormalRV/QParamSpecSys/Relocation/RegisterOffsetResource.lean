import FormalRV.QParamSpecSys.Relocation.RegisterOffset
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Relocation.ResourceRelocationBoundary
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Moving register addresses changes neither time nor service demand. These equalities
reuse the canonical machine checker on all six axes, including bandwidth and factories. -/
namespace FormalRV.QParamSpecSys.RegisterOffsetResource
open FormalRV.System.SysProg
set_option autoImplicit false

variable (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
  (timing : SysParams) (ops : List SysOp)

theorem timed (op : SysOp) :
    MachineContract.timed timing env (RegisterOffset.operation env quantum classical op) =
      MachineContract.timed timing env op := by
  cases kind : op.kind <;>
    simp only [MachineContract.timed, RegisterOffset.operation, kind, List.isEmpty_map]

theorem machine (factories : List VerifiedResources.FactoryFootprint)
    (supply : MachineContract.Supply) (peak : Nat) :
    MachineContract.check timing env supply peak
      (ops.map (RegisterOffset.operation env quantum classical))
      (VerifiedResources.factoryDemand factories) =
    MachineContract.check timing env supply peak ops (VerifiedResources.factoryDemand factories) := by
  simp only [MachineContract.check, List.all_map, Function.comp_def,
    timed env quantum classical timing,
    IdentityTransport.service_peak (RegisterOffset.frameRenaming quantum classical)
      timing factories (RegisterOffset.images env quantum classical ops)]

theorem completion :
    TextResourceAudit.completionNs timing env
      (ops.map (RegisterOffset.operation env quantum classical)) =
      TextResourceAudit.completionNs timing env ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons, TextResourceAudit.completionNs, RegisterOffset.operation, ih]

theorem work (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing env factories axis
      (ops.map (RegisterOffset.operation env quantum classical)) =
      ProgramResourceBounds.work timing env factories axis ops :=
  ResourceTransport.work (RegisterOffset.frameRenaming quantum classical).resource env env
    (IdentityTransport.resource_images (RegisterOffset.images env quantum classical ops)) axis

#verify_clean timed
#verify_clean machine
#verify_clean completion
#verify_clean work
end FormalRV.QParamSpecSys.RegisterOffsetResource
