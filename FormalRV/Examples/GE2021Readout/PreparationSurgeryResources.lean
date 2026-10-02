import FormalRV.Examples.GE2021Readout.PreparationResources
import FormalRV.Examples.GE2021Readout.PreparationComposition
import FormalRV.Examples.GE2021Readout.SurgeryResources

/-! Compose the preparation and surgery service contracts for their actual source interval.
The caller checks whole child reservations, not the 27 copies of the surgery implementation. -/
namespace FormalRV.Examples.GE2021Readout.PreparationSurgeryResources
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract GadgetServices
open SurgerySource (env bindings)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

def sourceOps (epoch : Nat) := PreparationSource.operations (bindings 0) [] epoch ++
  SurgeryExpansion.operations (bindings 0) [] epoch
def physical (epoch : Nat) :=
  PreparationSource.localOps.map (ClockTranslation.operation env epoch) ++
    (SurgeryIterations.operations 27).map (ClockTranslation.operation env (epoch + 3240))
def roundGroup (epoch i : Nat) := ClockTranslation.group (epoch + 3240) (SurgeryResources.group i)
def groups (epoch : Nat) := ClockTranslation.group epoch PreparationResources.group ::
  (List.range 27).map (roundGroup epoch)

theorem normalized (epoch : Nat) : NormalizedExecution.operations env (sourceOps epoch) =
    physical epoch := by
  unfold sourceOps physical
  have distributed (a b : List SysOp) : NormalizedExecution.operations env (a ++ b) =
      NormalizedExecution.operations env a ++ NormalizedExecution.operations env b := by
    simp only [NormalizedExecution.operations, List.map_append]
  rw [distributed, PreparationSource.normalized, SurgeryExecution.normalized]

theorem exact_ops (epoch : Nat) : (groups epoch).flatMap CertifiedGroup.ops = physical epoch := by
  unfold groups physical
  rw [List.flatMap_cons, ← SurgeryResources.exact_ops 27]
  simp only [List.map_flatMap, SurgeryResources.groups, List.flatMap_map,
    ClockTranslation.group, roundGroup]
  rfl

theorem ordered (epoch : Nat) : (groups epoch).Pairwise
    (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  apply List.pairwise_cons.mpr
  constructor
  · intro item member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    change 3240 + epoch ≤ 0 + 9800*i + (epoch + 3240)
    omega
  · apply IterationResources.ordered_groups
    intro i j earlier _
    change 9800 + 9800*i + (epoch + 3240) ≤ 0 + 9800*j + (epoch + 3240)
    omega

theorem reserved (epoch : Nat) (machine : Supply)
    (prepareFits : ∀ axis, PreparationResources.profile.capacity axis ≤ capacity machine axis)
    (surgeryFits : ∀ axis, SurgeryResources.profile.capacity axis ≤ capacity machine axis)
    (axis : Axis) (time : Nat) : load (groups epoch) axis time ≤ capacity machine axis := by
  apply sequential_load_bound _ (ordered epoch) axis time
  intro item member
  rcases List.mem_cons.mp member with rfl | tailMember
  · exact prepareFits axis
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tailMember
    exact surgeryFits axis

theorem timed (epoch : Nat) : (physical epoch).all (MachineContract.timed Input.timing env) =
    true := by
  have prepared : PreparationSource.localOps.all (MachineContract.timed Input.timing env) =
      true := by decide +kernel
  have shifted (ops : List SysOp) (offset : Nat) :
      (ops.map (ClockTranslation.operation env offset)).all
          (MachineContract.timed Input.timing env) =
        ops.all (MachineContract.timed Input.timing env) := by
    simp only [List.all_map, Function.comp_def]
    rfl
  simp only [physical, List.all_append, shifted, prepared, SurgeryResources.timed, Bool.and_self]

/-- Joint admission checks both phases and all machine capacities at every time. -/
theorem source_admission (epoch : Nat) (machine : Supply) (peak : Nat)
    (room : peak ≤ machine.qubits)
    (prepareFits : ∀ axis, PreparationResources.profile.capacity axis ≤ capacity machine axis)
    (surgeryFits : ∀ axis, SurgeryResources.profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing env machine peak (sourceOps epoch)
      (VerifiedResources.factoryDemand []) = true := by
  rw [OperandNormalizationAdmission.capacity, ← PayloadNormalization.capacity]
  change MachineContract.check Input.timing env machine peak
    (NormalizedExecution.operations env (sourceOps epoch))
    (VerifiedResources.factoryDemand []) = true
  rw [normalized]
  exact machine_check_of_reservations (groups epoch)
    ((exact_ops epoch).symm ▸ List.Perm.refl _) machine
    (reserved epoch machine prepareFits surgeryFits) peak room (timed epoch)

theorem completion (epoch : Nat) : TextResourceAudit.completionNs Input.timing env
    (sourceOps epoch) ≤ epoch + 267840 := by
  rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion]
  change TextResourceAudit.completionNs Input.timing env
    (NormalizedExecution.operations env (sourceOps epoch)) ≤ _
  rw [normalized, ← exact_ops]
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  have windows := windows_within_parent (groups epoch)
    ⟨epoch, epoch + 267840, PreparationResources.profile⟩ (by
      intro item member
      rcases List.mem_cons.mp member with rfl | tailMember
      · change epoch ≤ 0 + epoch ∧ 3240 + epoch ≤ epoch + 267840
        omega
      · obtain ⟨i, indexMember, rfl⟩ := List.mem_map.mp tailMember
        have legal := List.mem_range.mp indexMember
        change epoch ≤ 0 + 9800*i + (epoch + 3240) ∧
          9800 + 9800*i + (epoch + 3240) ≤ epoch + 267840
        omega)
  exact fun window member ↦ (windows window member).2

theorem fixed_admission (epoch : Nat) : MachineContract.check Input.timing env Input.supply 82
    (sourceOps epoch) (VerifiedResources.factoryDemand []) = true :=
  source_admission epoch Input.supply 82 (by decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)

theorem routing_work (epoch : Nat) : ProgramResourceBounds.work Input.timing env [] .routing
    (sourceOps epoch) = 972000 := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change ProgramResourceBounds.work Input.timing env [] .routing
    (NormalizedExecution.operations env (sourceOps epoch)) = _
  rw [normalized, physical, ServiceWorkTransport.append, ServiceWorkTransport.shift,
    ServiceWorkTransport.shift, SurgeryResources.routing_work]
  have prep : ProgramResourceBounds.work Input.timing env [] .routing
      PreparationSource.localOps = 0 := by decide +kernel
  rw [prep]

theorem ancilla_work (epoch : Nat) : 55200 ≤ ProgramResourceBounds.work Input.timing env [] .ancilla
    (sourceOps epoch) := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change 55200 ≤ ProgramResourceBounds.work Input.timing env [] .ancilla
    (NormalizedExecution.operations env (sourceOps epoch))
  rw [normalized, physical, ServiceWorkTransport.append, ServiceWorkTransport.shift,
    PreparationResources.local_work]
  omega

theorem lower_every_machine (epoch : Nat) (machine : Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions (sourceOps epoch) candidate)
    (accepted : MachineContract.check Input.timing env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    972000 ≤ machine.routedQubitsPerUs * TextResourceAudit.completionNs Input.timing env candidate ∧
    55200 ≤ machine.ancillaQubitsPerUs *
      TextResourceAudit.completionNs Input.timing env candidate := by
  have routed := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rw [routing_work] at routed
  exact ⟨routed, (ancilla_work epoch).trans
    (ServiceWorkReuse.every_machine_schedule same accepted .ancilla)⟩

/-- An inhabited starting state reaches the claimed boundary; the proof is not conditional
on already owning the 55 ancillas that the prefix is supposed to allocate. -/
theorem inhabited : ∃ result : ExecutionComposition.Certificate Input.timing env (sourceOps 0)
    (Lifetimes.initial PreparationExecution.inputs) (Protocol.initial []) 82,
    ClosedExecutionEpoch.ReadyBoundary SurgeryLeaf.inputs 267840 82
      result.memoryAfter result.protocolAfter ∧ result.protocolAfter.records.length = 54 := by
  have before := (ClosedExecutionEpoch.initial_boundary PreparationExecution.inputs 82
    (by decide +kernel)).readyOnly
  obtain ⟨_, result, ready, count⟩ := PreparationExecution.through_surgery 0 _ _ before (by simp
    [Protocol.initial])
  exact ⟨result, ready, by simpa only [Protocol.initial, List.length_nil, Nat.zero_add] using count⟩

#verify_clean normalized
#verify_clean exact_ops
#verify_clean ordered
#verify_clean reserved
#verify_clean timed
#verify_clean source_admission
#verify_clean completion
#verify_clean fixed_admission
#verify_clean routing_work
#verify_clean ancilla_work
#verify_clean lower_every_machine
#verify_clean inhabited
end FormalRV.Examples.GE2021Readout.PreparationSurgeryResources
