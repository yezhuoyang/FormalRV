import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Normalization.OperandNormalization
import FormalRV.QParamSpecSys.Services.ClockServices

/-! Reuse canonical primitive reservations under identity and time transport. Every profile
field is inherited from the existing instruction weights, including all traffic and factories. -/
namespace FormalRV.QParamSpecSys.PrimitiveReservationTransport
open FormalRV.System.SysProg GadgetServices
set_option autoImplicit false

theorem image {rho : IdentityTransport.Renaming} {fromEnv toEnv : String → Nat}
    {source target : SysOp} (same : IdentityTransport.OpImage rho fromEnv toEnv source target)
    (timing : SysParams) (factories : List VerifiedResources.FactoryFootprint) :
    PrimitiveServiceGroups.reservation timing toEnv (VerifiedResources.factoryDemand factories)
      target = PrimitiveServiceGroups.reservation timing fromEnv
        (VerifiedResources.factoryDemand factories) source := by
  simp only [PrimitiveServiceGroups.reservation, SourceServices.instructionProfile,
    same.start, same.hold timing, same.weight timing factories]

theorem normalized (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (op : SysOp) :
    PrimitiveServiceGroups.reservation timing env (VerifiedResources.factoryDemand factories)
      (OperandNormalization.operation env op) =
      PrimitiveServiceGroups.reservation timing env (VerifiedResources.factoryDemand factories) op :=
  image (OperandNormalization.forward env op) timing factories

theorem clock (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (delta : Nat) (op : SysOp) :
    PrimitiveServiceGroups.reservation timing env (VerifiedResources.factoryDemand factories)
      (ClockTranslation.operation env delta op) = ClockTranslation.reservation delta
        (PrimitiveServiceGroups.reservation timing env (VerifiedResources.factoryDemand factories) op) := by
  simp only [PrimitiveServiceGroups.reservation, SourceServices.instructionProfile,
    ClockTranslation.weight_shift, ClockTranslation.reservation]
  change (⟨op.startAt.toNs env + delta,
    op.startAt.toNs env + delta + opHoldNsAt timing env op.kind, _⟩ : Reservation) = _
  congr 1
  omega

#verify_clean image
#verify_clean normalized
#verify_clean clock
end FormalRV.QParamSpecSys.PrimitiveReservationTransport
