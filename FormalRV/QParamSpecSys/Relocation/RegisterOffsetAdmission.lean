import FormalRV.QParamSpecSys.Relocation.RegisterOffset
import FormalRV.QParamSpecSys.Services.IdentityServices

/-! Preserve static physical admission when moving a gadget into fresh register intervals.
The supported-instruction predicate, widths and factory contracts retain their canonical meanings. -/
namespace FormalRV.QParamSpecSys.RegisterOffsetAdmission
open FormalRV.System.SysProg
set_option autoImplicit false

theorem supported (env : String → Nat) (quantum : Reg → Nat) (classical : CReg → Nat)
    (op : SysOp) : VerifiedResources.supported env (RegisterOffset.operation env quantum classical op) =
      VerifiedResources.supported env op := by
  unfold VerifiedResources.supported
  simp only [RegisterOffset.operation, RegisterOffset.keys env quantum classical,
    List.length_map, List.all_append, List.all_map, Function.comp_def, RegisterOffset.site,
    List.isEmpty_map]

theorem factory (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint)
    (quantum : Reg → Nat) (classical : CReg → Nat) (op : SysOp) :
    VerifiedResources.factoryFits timing env factories (RegisterOffset.operation env quantum classical op) =
      VerifiedResources.factoryFits timing env factories op :=
  IdentityTransport.factory_contract (RegisterOffset.frameRenaming quantum classical) timing factories
    (RegisterOffset.image env quantum classical op)

#verify_clean supported
#verify_clean factory
end FormalRV.QParamSpecSys.RegisterOffsetAdmission
