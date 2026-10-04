import FormalRV.Examples.GE2021Readout.SurgeryIterations
import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkReuse

/-! Reuse one service reservation per surgery round. Every machine axis is checked;
the lower bound quantifies over every admitted retiming and reordering. It is a capacity
bound, not an optimality claim or the full readout's causal lower bound. -/
namespace FormalRV.Examples.GE2021Readout.SurgeryResources
open FormalRV.System.SysProg QParamSpecSys MachineContract GadgetServices
open SurgerySource SurgeryLeaf
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
set_option Elab.async false

def profile : Profile := ⟨1, 0, 0, 2, 12, 0⟩
def parent : Reservation := ⟨0, 9800, profile⟩

theorem local_services : GadgetServices.check Input.timing env
    (VerifiedResources.factoryDemand []) parent (SurgeryLeaf.operations 0) = true := by
  decide +kernel

def group (i : Nat) : CertifiedGroup Input.timing env (VerifiedResources.factoryDemand []) :=
  ClockTranslation.group (9800 * i) (IdentityTransport.group (SurgeryTransport.mapping i)
    Input.timing [] ⟨parent, SurgeryLeaf.operations 0, local_services⟩
    (SurgeryLeaf.operations i) (SurgeryTransport.images i))

def groups (n : Nat) := (List.range n).map group

theorem exact_ops (n : Nat) :
    (groups n).flatMap CertifiedGroup.ops = SurgeryIterations.operations n := by
  simp only [groups, List.flatMap_map]
  rfl

theorem ordered (n : Nat) : (groups n).Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  apply IterationResources.ordered_groups
  intro i j earlier _
  change 9800 + 9800 * i ≤ 0 + 9800 * j
  omega

theorem reserved (n : Nat) (machine : Supply)
    (room : ∀ axis, profile.capacity axis ≤ capacity machine axis) (axis : Axis) (time : Nat) :
    GadgetServices.load (groups n) axis time ≤ capacity machine axis := by
  apply sequential_load_bound _ (ordered n) axis time
  intro item member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact room axis

theorem timed (n : Nat) : (SurgeryIterations.operations n).all
    (MachineContract.timed Input.timing env) = true := by
  have one (g : Nat) : opHoldNsAt Input.timing env (.gate1q g) = 40 := rfl
  have two (g : Nat) : opHoldNsAt Input.timing env (.gate2q g) = 80 := rfl
  have measured : opHoldNsAt Input.timing env (.measure 0) = 700 := rfl
  have routed : opHoldNsAt Input.timing env .route = 1500 := rfl
  apply IterationResources.all_trips
  intro i _
  simp [SurgeryLeaf.operations, op, SurgeryLeaf.measure, MachineContract.timed,
    ClockTranslation.operation, one, two, measured, routed]

theorem admitted (n : Nat) : MachineContract.check Input.timing env Input.supply 82
    (SurgeryIterations.operations n) (VerifiedResources.factoryDemand []) = true := by
  apply machine_check_of_reservations (groups n) ((exact_ops n).symm ▸ List.Perm.refl _)
    Input.supply (reserved n Input.supply (by intro axis; cases axis <;> decide +kernel))
    82 (by decide +kernel) (timed n)

theorem completion (n : Nat) :
    TextResourceAudit.completionNs Input.timing env (SurgeryIterations.operations n) ≤
      9800 * n := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  rw [← exact_ops]
  have within := windows_within_parent (groups n) ⟨0, 9800 * n, profile⟩ (by
    intro item member
    obtain ⟨i, indexMember, rfl⟩ := List.mem_map.mp member
    have earlier := List.mem_range.mp indexMember
    change 0 ≤ 0 + 9800 * i ∧ 9800 + 9800 * i ≤ 9800 * n
    omega)
  exact fun window member ↦ (within window member).2

theorem local_work : ProgramResourceBounds.work Input.timing env [] .routing
    (SurgeryLeaf.operations 0) = 36000 := by decide +kernel

theorem routing_work (n : Nat) : ProgramResourceBounds.work Input.timing env [] .routing
    (SurgeryIterations.operations n) = 36000 * n := by
  apply ServiceWorkTransport.iterations
  intro i _
  rw [ServiceWorkTransport.shift,
    ServiceWorkTransport.image (SurgeryTransport.images i)]
  exact local_work

theorem lower_every_machine (n : Nat) (machine : Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions (SurgeryIterations.operations n) candidate)
    (accepted : MachineContract.check Input.timing env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    36000 * n ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rw [routing_work] at bound
  exact bound

#verify_clean local_services
#verify_clean exact_ops
#verify_clean ordered
#verify_clean reserved
#verify_clean timed
#verify_clean admitted
#verify_clean completion
#verify_clean local_work
#verify_clean routing_work
#verify_clean lower_every_machine
end FormalRV.Examples.GE2021Readout.SurgeryResources
