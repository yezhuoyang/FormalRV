import FormalRV.Examples.GE2021PreparationShared.WholeSource
import FormalRV.Examples.GE2021PreparationShared.EncoderServices
import FormalRV.Examples.GE2021PreparationShared.PreparationAdmission

/-! All actual caller reservations fit the fixed machine. Four phase envelopes
hide implementation details; their half-open intervals make sequential reuse explicit. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeServices
open FormalRV.System.SysProg QParamSpecSys EncoderInput MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option Elab.async false

abbrev Group := CertifiedGroup Input.timing env (VerifiedResources.factoryDemand [])
def profile : Profile := ⟨96, 28, 12, 192, 12, 20⟩
theorem capacity_eq : profile.capacity = capacity Input.supply := by funext axis; cases axis <;> rfl
def allocationGroups := PrimitiveServiceGroups.groups Input.timing env (VerifiedResources.factoryDemand []) AllocationLoop.operations
def encoderGroups := PrimitiveServiceGroups.groups Input.timing env (VerifiedResources.factoryDemand []) operations
noncomputable def maintenanceGroups := (PreparationMemory.block [] [] (by rfl)).groups
def releaseGroups := (FinalRelease.block []).groups
def allocationParent : Reservation := ⟨0, 36800, profile⟩
def maintenanceParent : Reservation := ⟨1735720, 11396320, profile⟩
def releaseParent : Reservation := ⟨11396320, 11396320, profile⟩

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "allocation"
theorem allocation_admitted : ReservationAdmission.parentFits allocationGroups allocationParent = true := by
  rw [allocationGroups, PrimitiveServiceGroups.parent_eq, ← ServiceSweepAdmission.gadget_eq]
  decide +kernel

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "encoder"
theorem encoder_admitted : ReservationAdmission.parentFits encoderGroups EncoderServices.parent = true := by
  exact (PrimitiveServiceGroups.parent_eq _ _ _ _ _).trans EncoderServices.admitted

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "maintenance containment"
theorem maintenance_contained : ∀ item ∈ maintenanceGroups,
    maintenanceParent.startNs ≤ item.reservation.startNs ∧ item.reservation.finishNs ≤ maintenanceParent.finishNs := by
  intro item member
  change item ∈ (PreparationMemory.block [] [] (by rfl)).groups at member
  rw [PreparationAdmission.exact_groups] at member
  obtain ⟨i, hi, inside⟩ := List.mem_flatMap.mp member
  have legal := List.mem_range.mp hi
  have bounds := PreparationServices.contained [] i legal item inside
  dsimp [PreparationServices.parent, PreparationLoop.epoch, maintenanceParent] at bounds ⊢
  omega

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "maintenance admission"
theorem maintenance_admitted : ReservationAdmission.parentFits maintenanceGroups maintenanceParent = true := by
  simp only [ReservationAdmission.parentFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨by decide, maintenance_contained⟩, ?_⟩
  change ReservationAdmission.fits maintenanceGroups profile.capacity = true
  rw [capacity_eq]
  exact PreparationAdmission.fixed_machine []

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "release"
theorem release_admitted : ReservationAdmission.parentFits releaseGroups releaseParent = true := by decide +kernel

noncomputable def children : List (List Group) := [allocationGroups, encoderGroups, maintenanceGroups, releaseGroups]
noncomputable def parents : List Group :=
  [ReservationAdmission.composed allocationGroups allocationParent allocation_admitted,
   ReservationAdmission.composed encoderGroups EncoderServices.parent encoder_admitted,
   ReservationAdmission.composed maintenanceGroups maintenanceParent maintenance_admitted,
   ReservationAdmission.composed releaseGroups releaseParent release_admitted]

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "group equality"
theorem exact_groups : (WholeSource.block [] (by rfl)).groups = children.flatten := by
  change _ ++ (PrimitiveServiceGroups.groups _ _ _ (operations.map (Materialize.instantiateOp [] 0)) ++ (_ ++ _)) = _
  rw [WholeSource.normalized]
  simp only [children, List.flatten_cons, List.flatten_nil]
  rfl

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "refinement"
theorem refined (axis : Axis) (time : Nat) : load children.flatten axis time ≤ load parents axis time := by
  have a := (ReservationAdmission.parentFits_sound allocation_admitted).2.2 axis time
  have e := (ReservationAdmission.parentFits_sound encoder_admitted).2.2 axis time
  have m := (ReservationAdmission.parentFits_sound maintenance_admitted).2.2 axis time
  have r := (ReservationAdmission.parentFits_sound release_admitted).2.2 axis time
  simpa only [children, parents, load, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    using Nat.add_le_add a (Nat.add_le_add e (Nat.add_le_add m r))

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "reservation"
theorem reserved (supply : Supply) (room : ∀ axis, capacity Input.supply axis ≤ capacity supply axis)
    (axis : Axis) (time : Nat) : load (WholeSource.block [] (by rfl)).groups axis time ≤ capacity supply axis := by
  rw [exact_groups]
  apply (refined axis time).trans
  apply sequential_load_bound parents (by decide +kernel) axis time (capacity supply axis)
  intro item member
  simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (congrFun capacity_eq axis).le.trans (room axis)
  · apply le_trans (b := capacity Input.supply axis) ?_ (room axis)
    cases axis <;> decide +kernel
  · exact (congrFun capacity_eq axis).le.trans (room axis)
  · exact (congrFun capacity_eq axis).le.trans (room axis)

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "admitted"
theorem admitted : ReservationAdmission.fits (WholeSource.block [] (by rfl)).groups (capacity Input.supply) = true := by
  apply List.all_eq_true.mpr
  intro anchor _
  apply List.all_eq_true.mpr
  intro axis _
  exact decide_eq_true (reserved Input.supply (fun _ ↦ Nat.le_refl _) axis anchor.reservation.startNs)

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-services-progress.txt" "upper"
theorem upper : TextResourceAudit.completionNs Input.timing env WholeSource.operations ≤ 11396320 := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
  simp only [WholeSource.operations, List.mem_append, List.mem_singleton] at present
  rcases present with ((allocation | encoder) | maintenance) | rfl
  · obtain ⟨i, legal, same⟩ := List.mem_flatMap.mp allocation
    have eq : op = AllocationLoop.op i := List.mem_singleton.mp same
    subst op
    change (AllocationLoop.op i).startAt.toNs env + opHoldNsAt Input.timing env (AllocationLoop.op i).kind ≤ _
    rw [AllocationLoop.start, AllocationLoop.duration]
    have bound := List.mem_range.mp legal
    omega
  · exact (EncoderServices.windows op encoder).2.trans (by decide)
  · exact (TextResourceAudit.completion_le_iff _ _ _ _).mp (PreparationServices.upper []) _
      (List.mem_map.mpr ⟨op, maintenance, rfl⟩)
  · decide +kernel

#verify_clean capacity_eq
#verify_clean allocation_admitted
#verify_clean encoder_admitted
#verify_clean maintenance_contained
#verify_clean maintenance_admitted
#verify_clean release_admitted
#verify_clean exact_groups
#verify_clean refined
#verify_clean reserved
#verify_clean admitted
#verify_clean upper
end FormalRV.Examples.GE2021PreparationShared.WholeServices
