import FormalRV.QParamSpecSys.Services.ServiceSweep
import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds

/-! Reuse exact compact service claims for schedule-independent work bounds. The area equation
uses the existing instruction weights and durations; the time floor follows from the canonical
machine check and the existing integral theorem, independently of the selected schedule. -/
namespace FormalRV.QParamSpecSys.ServiceWorkReuse
open FormalRV.System.SysProg MachineContract
set_option autoImplicit false

def area (claims : List ServiceSweep.Claim) : Nat :=
  (claims.map (fun claim ↦ claim.amount * (claim.finish - claim.start))).sum

theorem windows_area (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis) (ops : List SysOp) :
    area (ServiceSweep.windows (weight timing env axis
      (extra := VerifiedResources.factoryDemand factories)) (traceWindows timing env ops)) =
        ProgramResourceBounds.work timing env factories axis ops := by
  simp only [area, ServiceSweep.windows, traceWindows, List.map_map, Function.comp_def,
    Nat.add_sub_cancel_left, ProgramResourceBounds.work]

theorem machine_work_bound {timing : SysParams} {env : String → Nat}
    {supply : Supply} {peak : Nat} {factories : List VerifiedResources.FactoryFootprint}
    {ops : List SysOp} (accepted : MachineContract.check timing env supply peak ops
      (VerifiedResources.factoryDemand factories) = true) (axis : Axis) (finish : Nat)
    (ends : ∀ op ∈ ops, op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish) :
    ProgramResourceBounds.work timing env factories axis ops ≤ capacity supply axis * finish := by
  rw [ProgramResourceBounds.work_eq_integral timing env factories axis ops finish ends]
  calc
    _ ≤ ∑ _t ∈ Finset.range finish, capacity supply axis := by
      apply Finset.sum_le_sum
      intro time _
      exact MachineContract.check_service_bound timing env supply peak ops accepted axis time
    _ = _ := by simp [Nat.mul_comm]

theorem every_machine_schedule {timing : SysParams} {env : String → Nat}
    {supply : Supply} {peak : Nat} {factories : List VerifiedResources.FactoryFootprint}
    {original candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions original candidate)
    (accepted : MachineContract.check timing env supply peak candidate
      (VerifiedResources.factoryDemand factories) = true) (axis : Axis) :
    ProgramResourceBounds.work timing env factories axis original ≤ capacity supply axis *
      TextResourceAudit.completionNs timing env candidate := by
  rw [← ProgramResourceBounds.work_invariant timing env factories axis same]
  exact machine_work_bound accepted axis _ (fun _ member ↦
    SourceScheduleBounds.completion_member timing env member)

#verify_clean windows_area
#verify_clean machine_work_bound
#verify_clean every_machine_schedule
end FormalRV.QParamSpecSys.ServiceWorkReuse
