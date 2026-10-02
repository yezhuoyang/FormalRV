import FormalRV.Examples.GE2021Readout.ActiveExtractionSource
import FormalRV.Examples.GE2021Round.RepetitionResource

/-! Compose saved service contracts across preparation, surgery and active extraction.
All supply capacities remain parameters. Repetition changes contract arithmetic, not the
primitive execution proof. Latencies belong to the fixed timing model used by the callees. -/
namespace FormalRV.Examples.GE2021Readout.ActiveExtractionResources
open FormalRV.System.SysProg QParamSpecSys MachineContract GadgetServices GE2021Round
open Resource (program)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def profile : Profile := ⟨12, 0, 0, 12, 12, 20⟩

def roundGroup (data ancilla syndrome epoch i : Nat) :=
  ClockTranslation.group (epoch + 267840) (IdentityTransport.group
    (RegisterOffset.frameRenaming (LeafTemplate.qDelta data ancilla)
      (LeafTemplate.cDelta syndrome)) Input.timing [] (RepetitionServices.roundGroup i)
    ((RepetitionServices.roundGroup i).ops.map (RegisterOffset.operation program.env
      (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome)))
    (RegisterOffset.images program.env (LeafTemplate.qDelta data ancilla)
      (LeafTemplate.cDelta syndrome) (RepetitionServices.roundGroup i).ops))

def prefixGroups (epoch : Nat) :
    List (CertifiedGroup Input.timing program.env (VerifiedResources.factoryDemand [])) :=
  PreparationSurgeryResources.groups epoch

def groups (rounds data ancilla syndrome epoch : Nat) :=
  prefixGroups epoch ++ (List.range rounds).map (roundGroup data ancilla syndrome epoch)

def operations (rounds data ancilla syndrome epoch : Nat) :=
  PreparationSurgeryResources.physical epoch ++
    ExtractionFrame.operations rounds data ancilla syndrome (epoch + 267840)

theorem exact_ops (rounds data ancilla syndrome epoch : Nat) :
    (groups rounds data ancilla syndrome epoch).flatMap CertifiedGroup.ops =
      operations rounds data ancilla syndrome epoch := by
  have before : (prefixGroups epoch).flatMap CertifiedGroup.ops =
      PreparationSurgeryResources.physical epoch := PreparationSurgeryResources.exact_ops epoch
  rw [groups, List.flatMap_append, before, operations]
  apply congrArg (PreparationSurgeryResources.physical epoch ++ ·)
  simp only [List.flatMap_map, ExtractionFrame.operations, ExtractionFrame.relocated,
    Repetition.operations, List.map_flatMap]
  rfl

theorem ordered (rounds data ancilla syndrome epoch : Nat) :
    (groups rounds data ancilla syndrome epoch).Pairwise
      (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  rw [groups, List.pairwise_append]
  refine ⟨PreparationSurgeryResources.ordered epoch, ?_, ?_⟩
  · apply IterationResources.ordered_groups
    intro i j earlier _
    change 353800 + 353800*i + (epoch+267840) ≤ 0 + 353800*j + (epoch+267840)
    omega
  · intro a earlier b later
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp later
    rcases List.mem_cons.mp earlier with rfl | tailMember
    · change 3240 + epoch ≤ 0 + 353800*j + (epoch+267840)
      omega
    · obtain ⟨i, present, rfl⟩ := List.mem_map.mp tailMember
      have legal := List.mem_range.mp present
      change 9800 + 9800*i + (epoch+3240) ≤ 0 + 353800*j + (epoch+267840)
      omega

theorem fits (rounds data ancilla syndrome epoch : Nat) :
    ∀ item ∈ groups rounds data ancilla syndrome epoch,
      ∀ axis, item.reservation.profile.capacity axis ≤ profile.capacity axis := by
  intro item member axis
  rcases List.mem_append.mp member with before | extraction
  · rcases List.mem_cons.mp before with rfl | surgery
    · change PreparationResources.profile.capacity axis ≤ profile.capacity axis
      cases axis <;> decide +kernel
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp surgery
      change SurgeryResources.profile.capacity axis ≤ profile.capacity axis
      cases axis <;> decide +kernel
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp extraction
    change LeafServices.profile.capacity axis ≤ profile.capacity axis
    cases axis <;> decide +kernel

theorem timed (rounds data ancilla syndrome epoch : Nat) :
    (operations rounds data ancilla syndrome epoch).all
      (MachineContract.timed Input.timing program.env) = true := by
  have relocated (op : SysOp) : MachineContract.timed Input.timing program.env
      (RegisterOffset.operation program.env (LeafTemplate.qDelta data ancilla)
        (LeafTemplate.cDelta syndrome) op) =
      MachineContract.timed Input.timing program.env op := by
    cases kind : op.kind <;> simp [MachineContract.timed, RegisterOffset.operation, kind]
  have clock (op : SysOp) : MachineContract.timed Input.timing program.env
      (ClockTranslation.operation program.env (epoch+267840) op) =
      MachineContract.timed Input.timing program.env op := rfl
  have prepared : (PreparationSurgeryResources.physical epoch).all
      (MachineContract.timed Input.timing program.env) = true :=
    PreparationSurgeryResources.timed epoch
  rw [operations, List.all_append, prepared, Bool.true_and]
  simp only [ExtractionFrame.operations, ExtractionFrame.relocated, List.all_map,
    Function.comp_def, clock, relocated]
  exact IterationResources.all_trips _ rounds _
    (fun i _ ↦ (RepetitionServices.call_static i).2.2)

theorem admitted (rounds data ancilla syndrome epoch peak : Nat) (machine : Supply)
    (room : peak ≤ machine.qubits)
    (capacities : ∀ axis, profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing program.env machine peak
      (operations rounds data ancilla syndrome epoch) (VerifiedResources.factoryDemand []) =
      true := by
  apply machine_check_of_reservations (groups rounds data ancilla syndrome epoch)
    ((exact_ops rounds data ancilla syndrome epoch).symm ▸ List.Perm.refl _) machine
  · intro axis time
    apply sequential_load_bound _ (ordered rounds data ancilla syndrome epoch) axis time
    intro item member
    exact (fits rounds data ancilla syndrome epoch item member axis).trans (capacities axis)
  · exact room
  · exact timed rounds data ancilla syndrome epoch

theorem completion (rounds data ancilla syndrome epoch : Nat) :
    TextResourceAudit.completionNs Input.timing program.env
      (operations rounds data ancilla syndrome epoch) ≤ epoch + 267840 + 353800*rounds := by
  rw [← exact_ops]
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  have windows := windows_within_parent (groups rounds data ancilla syndrome epoch)
    ⟨epoch, epoch+267840+353800*rounds, profile⟩ (by
      intro item member
      rcases List.mem_append.mp member with before | extraction
      · rcases List.mem_cons.mp before with rfl | surgery
        · change epoch ≤ 0+epoch ∧ 3240+epoch ≤ epoch+267840+353800*rounds
          omega
        · obtain ⟨i, present, rfl⟩ := List.mem_map.mp surgery
          have legal := List.mem_range.mp present
          change epoch ≤ 0+9800*i+(epoch+3240) ∧
            9800+9800*i+(epoch+3240) ≤ epoch+267840+353800*rounds
          omega
      · obtain ⟨i, present, rfl⟩ := List.mem_map.mp extraction
        have legal := List.mem_range.mp present
        change epoch ≤ 0+353800*i+(epoch+267840) ∧
          353800+353800*i+(epoch+267840) ≤ epoch+267840+353800*rounds
        omega)
  exact fun window member ↦ (windows window member).2

theorem routing_work (rounds data ancilla syndrome epoch : Nat) :
    ProgramResourceBounds.work Input.timing program.env [] .routing
      (operations rounds data ancilla syndrome epoch) = 972000 + 4212000*rounds := by
  rw [operations, ServiceWorkTransport.append]
  have prepared : ProgramResourceBounds.work Input.timing program.env [] .routing
      (PreparationSurgeryResources.physical epoch) = 972000 := by
    have saved := PreparationSurgeryResources.routing_work epoch
    rw [OperandNormalization.work, ← PayloadNormalization.work] at saved
    change ProgramResourceBounds.work Input.timing program.env [] .routing
      (NormalizedExecution.operations program.env
        (PreparationSurgeryResources.sourceOps epoch)) = 972000 at saved
    have coordinates : NormalizedExecution.operations program.env
        (PreparationSurgeryResources.sourceOps epoch) =
        PreparationSurgeryResources.physical epoch := PreparationSurgeryResources.normalized epoch
    exact coordinates ▸ saved
  rw [prepared, ExtractionFrame.operations, ServiceWorkTransport.shift,
    ExtractionFrame.relocated, ServiceWorkTransport.image (RegisterOffset.images program.env
      (LeafTemplate.qDelta data ancilla) (LeafTemplate.cDelta syndrome) _)]
  apply congrArg (972000 + ·)
  apply ServiceWorkTransport.iterations
  intro i _
  rw [ServiceWorkTransport.shift, Repetition.body, ServiceWorkTransport.image
    (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i) _)]
  exact RepetitionResource.local_routing_work

theorem lower_every_machine (rounds data ancilla syndrome epoch peak : Nat) (machine : Supply)
    (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions
      (operations rounds data ancilla syndrome epoch) candidate)
    (accepted : MachineContract.check Input.timing program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    972000+4212000*rounds ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rwa [routing_work] at bound

#verify_clean exact_ops
#verify_clean ordered
#verify_clean fits
#verify_clean timed
#verify_clean admitted
#verify_clean completion
#verify_clean routing_work
#verify_clean lower_every_machine
end FormalRV.Examples.GE2021Readout.ActiveExtractionResources
