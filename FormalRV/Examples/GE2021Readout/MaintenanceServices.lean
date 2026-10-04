import FormalRV.Examples.GE2021Readout.MaintenanceTiming
import FormalRV.QParamSpecSys.Services.ReservationAdmission

/-! A compact service contract for maintenance. The decoder contributes one slot and
182 bits/us, including its complete 2,184-bit input. Every machine capacity is an input;
the primitive durations are those of the saved extraction and decoder implementations. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceServices
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def profile : Profile := ⟨12, 0, 1, 182, 12, 18⟩
def batchParent : Reservation := ⟨0, 1073400, profile⟩

theorem batch_fits : ReservationAdmission.parentFits (MaintenanceBatch.groups 3) batchParent =
    true := by decide +kernel

def batch : CertifiedGroup timing program.env (VerifiedResources.factoryDemand []) :=
  ⟨batchParent, MaintenanceBatch.operations 3, by
    have checked := (ReservationAdmission.composed (MaintenanceBatch.groups 3) batchParent
      batch_fits).accepted
    change GadgetServices.check timing program.env (VerifiedResources.factoryDemand [])
      batchParent ((MaintenanceBatch.groups 3).flatMap CertifiedGroup.ops) = true at checked
    rwa [MaintenanceBatch.exact_ops] at checked⟩

def child (data ancilla syndrome epoch i : Nat) :=
  ClockTranslation.group (1073400*i+epoch) (IdentityTransport.group
    (MaintenanceIterations.mapping data ancilla syndrome i) timing [] batch
    (MaintenanceIterations.body data ancilla syndrome i)
    (RegisterOffset.images program.env (MaintenanceIterations.quantum data ancilla i)
      (MaintenanceIterations.classical syndrome i) (MaintenanceBatch.operations 3)))

def groups (n data ancilla syndrome epoch : Nat) :=
  (List.range n).map (child data ancilla syndrome epoch)
def parent (n epoch : Nat) : Reservation := ⟨epoch, 1073400*n+epoch, profile⟩

theorem exact_ops (n data ancilla syndrome epoch : Nat) :
    (groups n data ancilla syndrome epoch).flatMap CertifiedGroup.ops =
      MaintenanceIterations.operations n data ancilla syndrome epoch := by
  simp only [groups, List.flatMap_map]
  rfl

theorem ordered (n data ancilla syndrome epoch : Nat) :
    (groups n data ancilla syndrome epoch).Pairwise
      (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  apply IterationResources.ordered_groups
  intro i j earlier _
  change 1073400+(1073400*i+epoch) ≤ 0+(1073400*j+epoch)
  omega

theorem contained (n data ancilla syndrome epoch : Nat) :
    ∀ item ∈ groups n data ancilla syndrome epoch,
      (parent n epoch).startNs ≤ item.reservation.startNs ∧
      item.reservation.finishNs ≤ (parent n epoch).finishNs := by
  intro item member
  obtain ⟨i, index, rfl⟩ := List.mem_map.mp member
  have earlier := List.mem_range.mp index
  change epoch ≤ 0+(1073400*i+epoch) ∧
    1073400+(1073400*i+epoch) ≤ 1073400*n+epoch
  omega

def group (n data ancilla syndrome epoch : Nat) :
    CertifiedGroup timing program.env (VerifiedResources.factoryDemand []) :=
  ⟨parent n epoch, MaintenanceIterations.operations n data ancilla syndrome epoch, by
    have checked := (composeWithin (groups n data ancilla syndrome epoch) (parent n epoch)
      (by change epoch ≤ 1073400*n+epoch; omega) (contained n data ancilla syndrome epoch)
      (by
        intro axis time
        unfold Reservation.load
        split
        · apply sequential_load_bound _ (ordered n data ancilla syndrome epoch) axis time
          intro item member
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
          exact Nat.le_refl _
        · rename_i outside
          have zero : load (groups n data ancilla syndrome epoch) axis time = 0 := by
            apply List.sum_eq_zero
            intro value member
            obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
            have inside := contained n data ancilla syndrome epoch item present
            unfold Reservation.load
            rw [if_neg (by omega)]
          rw [zero])).accepted
    change GadgetServices.check timing program.env (VerifiedResources.factoryDemand [])
      (parent n epoch) ((groups n data ancilla syndrome epoch).flatMap CertifiedGroup.ops) =
      true at checked
    rwa [exact_ops] at checked⟩

theorem timed (n data ancilla syndrome epoch : Nat) :
    (MaintenanceIterations.operations n data ancilla syndrome epoch).all
      (MachineContract.timed timing program.env) = true := by
  apply IterationResources.all_trips
  intro i _
  have image (op : SysOp) : MachineContract.timed timing program.env
      (ClockTranslation.operation program.env (1073400*i+epoch)
        (RegisterOffset.operation program.env (MaintenanceIterations.quantum data ancilla i)
          (MaintenanceIterations.classical syndrome i) op)) =
      MachineContract.timed timing program.env op := by
    cases kind : op.kind <;>
      simp [MachineContract.timed, RegisterOffset.operation, ClockTranslation.operation, kind]
  simpa only [MaintenanceIterations.body, List.all_map, Function.comp_def, image]
    using MaintenanceBatch.timed 3

theorem admitted (n data ancilla syndrome epoch peak : Nat) (machine : Supply)
    (room : peak ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check timing program.env machine peak
      (MaintenanceIterations.operations n data ancilla syndrome epoch)
      (VerifiedResources.factoryDemand []) = true := by
  apply machine_check_of_reservations [group n data ancilla syndrome epoch]
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, group]
        exact List.Perm.refl _) machine
  · intro axis time
    apply sequential_load_bound _ (by simp) axis time
    intro item member
    have same := List.mem_singleton.mp member
    subst item
    exact capacities axis
  · exact room
  · exact timed n data ancilla syndrome epoch

#verify_clean batch_fits
#verify_clean exact_ops
#verify_clean ordered
#verify_clean contained
#verify_clean group
#verify_clean timed
#verify_clean admitted
end FormalRV.Examples.GE2021Readout.MaintenanceServices
