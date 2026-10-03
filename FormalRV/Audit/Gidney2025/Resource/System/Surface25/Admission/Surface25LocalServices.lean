import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25StorageFacts
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25ServiceBounds
import FormalRV.QParamSpecSys.GadgetServiceReuse

/-! The exact printed extraction-gadget service envelope. Four axes reuse saved whole-trace
bounds; the factory and decoder reservations are zero only because every local operation has
zero demand on those axes. The trailing decoder remains charged in the caller. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25LocalServices
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def extra := VerifiedResources.factoryDemand Surface25ServiceBounds.factories
def profile : GadgetServices.Profile := ⟨64, 0, 0, 128, 16, 16⟩
def parent : GadgetServices.Reservation := ⟨0, 202175, profile⟩

theorem named : GadgetServiceSpec.readProfile fields "surfaceRound" = some profile := by rfl

theorem inherited (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis (extra := extra))
      (MachineContract.traceWindows timing program.env bodyOps) time ≤
        MachineContract.capacity Surface25ServiceBounds.supply axis := by
  apply (GadgetServiceReuse.prefix_load_le _ bodyOps tailOps time).trans
  rw [← partition]
  exact Surface25ServiceBounds.every_service axis time

theorem no_factories : bodyOps.all (fun op ↦ decide
    (MachineContract.weight timing program.env .factories op (extra := extra) = 0)) = true := by
  rfl

theorem no_decoders : bodyOps.all (fun op ↦ decide
    (MachineContract.weight timing program.env .decoders op (extra := extra) = 0)) = true := by
  rfl

theorem every_axis (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis (extra := extra))
      (MachineContract.traceWindows timing program.env bodyOps) time ≤ profile.capacity axis := by
  cases axis with
  | gates => exact inherited .gates time
  | classical => exact inherited .classical time
  | routing => exact inherited .routing time
  | ancilla => exact inherited .ancilla time
  | factories =>
      apply Nat.le_of_eq
      apply GadgetServiceReuse.zero_load
      simpa only [List.all_eq_true, decide_eq_true_eq] using no_factories
  | decoders =>
      apply Nat.le_of_eq
      apply GadgetServiceReuse.zero_load
      simpa only [List.all_eq_true, decide_eq_true_eq] using no_decoders

theorem accepted : GadgetServices.check timing program.env extra parent bodyOps = true :=
  GadgetServiceReuse.accepted (by decide +kernel) Surface25StorageFacts.windows every_axis

theorem reserved (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis (extra := extra))
      (MachineContract.traceWindows timing program.env bodyOps) time ≤ parent.load axis time :=
  GadgetServices.check_load_bound accepted axis time

#verify_clean named
#verify_clean inherited
#verify_clean no_factories
#verify_clean no_decoders
#verify_clean every_axis
#verify_clean accepted
#verify_clean reserved
end FormalRV.Audit.SystemPaperInputs.Surface25LocalServices
