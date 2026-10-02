import FormalRV.Examples.GE2021Readout.CallerMaintenanceServices
import FormalRV.Examples.GE2021Readout.ReadoutCompletion
import FormalRV.Examples.GE2021Readout.ClosedIterationResources

/-! Service admission for the complete printed readout, including its actual caller addresses.
This closes service capacities and positive primitive durations, not memory, protocol or SSA.
The opaque root reservation remains 116,787,945 ns even though physical work finishes earlier. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutServices
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
open MachineContract GadgetServices CallerServicePhases
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option Elab.async false

def locals (i : Nat) : Bindings := ("i", i) :: ReadoutAssembly.locals
def epoch (i : Nat) := i*38929315
def profile : Profile := ClosedIterationResources.profile
def iterationParent (i : Nat) : Reservation := ⟨epoch i, epoch i+38929315, profile⟩

theorem preparation_scope (i : Nat) :
    ParameterScope.Supplies PreparationSource.scope (locals i ++ Input.program.witness) :=
  SourceLoopFamily.restrict (ReadoutLower.root_iteration_scope i)
    (by intro name member
        simp only [PreparationSource.scope, CallerSource.scope,
          List.mem_cons, List.mem_singleton] at member ⊢
        tauto)

def tailOps (i : Nat) := CallerFinalization.operations Input.program.witness (locals i) (epoch i)
def tailGroups (i : Nat) := PrimitiveServiceGroups.groups Input.timing program.env
  (VerifiedResources.factoryDemand []) (tailOps i)

def phases (i : Nat) : List Group :=
  [CallerServicePhases.preparation Input.program.witness (locals i) (epoch i) (preparation_scope i),
    CallerServicePhases.surgery Input.program.witness (locals i) (epoch i)
      (ReadoutLower.root_iteration_scope i),
    CallerServicePhases.active Input.program.witness (locals i) (epoch i),
    CallerMaintenanceServices.group Input.program.witness (locals i) (epoch i)
      (ReadoutLower.root_iteration_scope i)] ++ tailGroups i

theorem phase_ops (i : Nat) : (phases i).flatMap CertifiedGroup.ops =
    ReadoutAssembly.iterationOps Input.program.witness (locals i) (epoch i) := by
  rw [phases, List.flatMap_append, tailGroups, PrimitiveServiceGroups.exact_ops]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    CallerServicePhases.preparation, CallerServicePhases.surgery, CallerServicePhases.active,
    CallerMaintenanceServices.group, NormalizedServiceContract.of_equal,
    ReadoutAssembly.iterationOps, List.append_assoc, tailOps]

theorem ordered (i : Nat) (legal : i < 3) :
    (phases i).Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  interval_cases i <;> decide +kernel

theorem contained (i : Nat) (legal : i < 3) :
    ∀ item ∈ phases i, (iterationParent i).startNs ≤ item.reservation.startNs ∧
      item.reservation.finishNs ≤ (iterationParent i).finishNs := by
  have checked : (phases i).all (fun item ↦ decide
      ((iterationParent i).startNs ≤ item.reservation.startNs ∧
        item.reservation.finishNs ≤ (iterationParent i).finishNs)) = true := by
    interval_cases i <;> decide +kernel
  intro item member
  exact of_decide_eq_true (List.all_eq_true.mp checked item member)

theorem fits (i : Nat) (legal : i < 3) : ∀ item ∈ phases i, ∀ axis,
    item.reservation.profile.capacity axis ≤ profile.capacity axis := by
  have checked : (phases i).all (fun item ↦ Axis.all.all (fun axis ↦ decide
      (item.reservation.profile.capacity axis ≤ profile.capacity axis))) = true := by
    interval_cases i <;> decide +kernel
  intro item member axis
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked item member)
    axis axis.mem_all)

def iteration (i : Fin 3) : Group := ⟨iterationParent i,
    ReadoutAssembly.iterationOps Input.program.witness (locals i) (epoch i), by
  have combined := (SequentialServiceContract.compose (phases i) (iterationParent i)
    (by change epoch i ≤ epoch i+38929315; omega) (ordered i i.isLt) (contained i i.isLt)
    (fits i i.isLt)).accepted
  change GadgetServices.check _ _ _ (iterationParent i)
    ((phases i).flatMap CertifiedGroup.ops) = true at combined
  rwa [phase_ops] at combined⟩

theorem iteration_timed (i : Nat) (legal : i < 3) :
    (ReadoutAssembly.iterationOps Input.program.witness (locals i) (epoch i)).all
      (MachineContract.timed Input.timing program.env) = true := by
  have tail : (tailOps i).all (MachineContract.timed Input.timing program.env) = true := by
    interval_cases i <;> decide +kernel
  simp only [ReadoutAssembly.iterationOps, List.all_append, Bool.and_eq_true]
  exact ⟨CallerServicePhases.preparation_timed _ _ _ (preparation_scope i),
    CallerServicePhases.surgery_timed _ _ _ (ReadoutLower.root_iteration_scope i),
    CallerServicePhases.active_timed _ _ _,
    CallerMaintenanceServices.timed _ _ _ (ReadoutLower.root_iteration_scope i), tail⟩

def groups := (List.finRange 3).map iteration
def parent : Reservation := ⟨0, 116787945, profile⟩

theorem exact_ops : groups.flatMap CertifiedGroup.ops = ReadoutAssembly.rootOps := by
  simp only [groups, List.flatMap_map, Function.comp_def, iteration]
  unfold ReadoutAssembly.rootOps ReadoutAssembly.operations
  dsimp only
  rw [ReadoutAssembly.root_coordinates.2.1, ReadoutAssembly.root_coordinates.2.2]
  simp only [Nat.zero_add]
  rw [← List.map_coe_finRange_eq_range (n := 3), List.flatMap_map]
  rfl

def root : Group := ⟨parent, ReadoutAssembly.rootOps, by
  have combined := (SequentialServiceContract.compose groups parent (by decide)
    (by decide +kernel)
    (by
      intro item member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      have legal := i.isLt
      change 0 ≤ epoch i ∧ epoch i+38929315 ≤ 116787945
      dsimp only [epoch]
      omega)
    (by
      intro item member axis
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_refl _)).accepted
  change GadgetServices.check _ _ _ parent (groups.flatMap CertifiedGroup.ops) = true at combined
  rwa [exact_ops] at combined⟩

theorem timed : ReadoutAssembly.rootOps.all (MachineContract.timed Input.timing program.env) =
    true := by
  rw [← exact_ops]
  apply List.all_eq_true.mpr
  intro op member
  obtain ⟨item, groupMember, inside⟩ := List.mem_flatMap.mp member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp groupMember
  exact List.all_eq_true.mp (iteration_timed i i.isLt) op inside

/-- Every capacity is explicit. The supplied peak must separately be justified by a memory proof. -/
theorem admitted (machine : Supply) (peak : Nat) (room : peak ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing program.env machine peak ReadoutAssembly.rootOps
      (VerifiedResources.factoryDemand []) = true := by
  apply machine_check_of_reservations [root]
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, root]
        exact List.Perm.refl _) machine
  · intro axis time
    apply sequential_load_bound [root] (by simp) axis time
    intro item member
    rw [List.mem_singleton.mp member]
    exact capacities axis
  · exact room
  · exact timed

#verify_clean preparation_scope
#verify_clean phase_ops
#verify_clean ordered
#verify_clean contained
#verify_clean fits
#verify_clean iteration
#verify_clean iteration_timed
#verify_clean exact_ops
#verify_clean root
#verify_clean timed
#verify_clean admitted
end FormalRV.Examples.GE2021Readout.ReadoutServices
