import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkReuse

/-! The compact claims already saved for upper service admission also determine mandatory
work. Removing zero-load claims changes neither area nor the scheduling-independent floor. -/
namespace FormalRV.QParamSpecSys.CompactServiceWork
open FormalRV.System.SysProg ServiceWorkReuse
set_option autoImplicit false

theorem nonzero_area (claims : List ServiceSweep.Claim) :
    area (ServiceSweep.nonzero claims) = area claims := by
  induction claims with
  | nil => rfl
  | cons claim rest ih =>
    by_cases positive : 0 < claim.amount
    · simpa [ServiceSweep.nonzero, area, positive] using
        congrArg (claim.amount * (claim.finish - claim.start) + ·) ih
    · have zero : claim.amount = 0 := by omega
      simpa [ServiceSweep.nonzero, area, positive, zero] using ih

theorem work_from_claims (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis)
    (ops : List SysOp) :
    ProgramResourceBounds.work timing env factories axis ops =
      area (ServiceSweep.nonzero (ServiceSweep.windows
        (MachineContract.weight timing env axis (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing env ops))) := by
  rw [nonzero_area, ServiceWorkReuse.windows_area]

#verify_clean nonzero_area
#verify_clean work_from_claims
end FormalRV.QParamSpecSys.CompactServiceWork
