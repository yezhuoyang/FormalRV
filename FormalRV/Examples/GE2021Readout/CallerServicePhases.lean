import FormalRV.Examples.GE2021Readout.CallerSurgery
import FormalRV.Examples.GE2021Readout.ClosedIterationResources
import FormalRV.QParamSpecSys.Services.SequentialServiceContract
import FormalRV.QParamSpecSys.Normalization.NormalizedServiceContract

/-! Service contracts for each actual caller phase. Saved extraction and maintenance contracts
remain opaque. Register relocation and lexical normalization reuse their proofs unchanged. -/
namespace FormalRV.Examples.GE2021Readout.CallerServicePhases
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
open MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option Elab.async false

abbrev Group := CertifiedGroup Input.timing program.env (VerifiedResources.factoryDemand [])

def relocate (saved : Group) (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) : Group := ClockTranslation.group epoch
  (IdentityTransport.group (RegisterOffset.frameRenaming quantum classical) Input.timing []
    saved (saved.ops.map (RegisterOffset.operation program.env quantum classical))
    (RegisterOffset.images program.env quantum classical saved.ops))

theorem relocated_timed (ops : List SysOp) (quantum : Reg → Nat) (classical : CReg → Nat)
    (epoch : Nat) (saved : ops.all (MachineContract.timed Input.timing program.env) = true) :
    ((ops.map (RegisterOffset.operation program.env quantum classical)).map
      (ClockTranslation.operation program.env epoch)).all
        (MachineContract.timed Input.timing program.env) = true := by
  have each (op : SysOp) : MachineContract.timed Input.timing program.env
      (ClockTranslation.operation program.env epoch
        (RegisterOffset.operation program.env quantum classical op)) =
      MachineContract.timed Input.timing program.env op := by
    cases kind : op.kind <;>
      simp only [MachineContract.timed, RegisterOffset.operation, ClockTranslation.operation,
        kind, List.isEmpty_map]
  simpa only [List.all_map, Function.comp_def, each] using saved

def preparation (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies PreparationSource.scope (locals ++ globals)) : Group :=
  NormalizedServiceContract.of_equal
    (relocate PreparationResources.group
      (LeafTemplate.qDelta 0 (CallerPreparation.ancilla (envOf (locals ++ globals))))
      (fun _ ↦ 0) epoch) (CallerPreparation.normalized globals locals epoch supplied)

def surgeryParent : Reservation := ⟨0, 264600, SurgeryResources.profile⟩

def surgerySaved : Group := ⟨surgeryParent, SurgeryIterations.operations 27, by
  have combined := (SequentialServiceContract.compose (SurgeryResources.groups 27) surgeryParent
    (by decide) (SurgeryResources.ordered 27) (by
      intro item member
      obtain ⟨i, index, rfl⟩ := List.mem_map.mp member
      have legal := List.mem_range.mp index
      change 0 ≤ 0+9800*i ∧ 9800+9800*i ≤ 264600
      omega) (by
      intro item member axis
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_refl _)).accepted
  change GadgetServices.check _ _ _ surgeryParent
    ((SurgeryResources.groups 27).flatMap CertifiedGroup.ops) = true at combined
  rwa [SurgeryResources.exact_ops] at combined⟩

def surgery (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) : Group :=
  let values := envOf (locals ++ globals)
  NormalizedServiceContract.of_equal (relocate surgerySaved
    (LeafTemplate.qDelta (CallerSurgery.data values) (CallerPreparation.ancilla values))
    (fun _ ↦ CallerSurgery.record values) (epoch+3240))
      (CallerSurgery.normalized globals locals epoch supplied)

def activeGroups (globals locals : Bindings) (epoch : Nat) :=
  let values := envOf (locals ++ globals)
  (List.range 27).map (ActiveExtractionResources.roundGroup
    (ActiveExtractionSource.data values) (ActiveExtractionSource.ancilla values)
    (ActiveExtractionSource.syndrome values) epoch)

def activeParent (epoch : Nat) : Reservation := ⟨epoch+267840, epoch+9820440, LeafServices.profile⟩

theorem active_exact (globals locals : Bindings) (epoch : Nat) :
    NormalizedExecution.operations program.env
      (ActiveExtractionSource.operations globals locals epoch) =
      (activeGroups globals locals epoch).flatMap CertifiedGroup.ops := by
  rw [ActiveExtractionSource.normalized]
  simp only [activeGroups, List.flatMap_map, ExtractionFrame.operations,
    ExtractionFrame.relocated, Repetition.operations, List.map_flatMap]
  rfl

def activePhysical (globals locals : Bindings) (epoch : Nat) : Group :=
  SequentialServiceContract.compose (activeGroups globals locals epoch) (activeParent epoch)
    (by change epoch+267840 ≤ epoch+9820440; omega)
    (by
      apply IterationResources.ordered_groups
      intro i j earlier _
      change 353800+353800*i+(epoch+267840) ≤ 0+353800*j+(epoch+267840)
      omega)
    (by
      intro item member
      obtain ⟨i, index, rfl⟩ := List.mem_map.mp member
      have legal := List.mem_range.mp index
      change epoch+267840 ≤ 0+353800*i+(epoch+267840) ∧
        353800+353800*i+(epoch+267840) ≤ epoch+9820440
      omega)
    (by
      intro item member axis
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact Nat.le_refl _)

def active (globals locals : Bindings) (epoch : Nat) : Group :=
  NormalizedServiceContract.of_equal (activePhysical globals locals epoch)
    (active_exact globals locals epoch)

def maintenance (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) : Group :=
  let values := envOf (locals ++ globals)
  NormalizedServiceContract.of_equal
    (MaintenanceServices.group 9 (MaintenanceNormalization.data values)
      (MaintenanceNormalization.ancilla values) (MaintenanceNormalization.syndrome values)
      (epoch+9820440))
    (MaintenanceNormalization.normalized globals locals epoch supplied)

theorem preparation_timed (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies PreparationSource.scope (locals ++ globals)) :
    (PreparationSource.operations globals locals epoch).all
      (MachineContract.timed Input.timing program.env) = true := by
  rw [← NormalizedServiceContract.timed, CallerPreparation.normalized globals locals epoch supplied]
  exact relocated_timed _ _ _ _ (by decide +kernel)

theorem surgery_timed (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    (SurgeryExpansion.operations globals locals epoch).all
      (MachineContract.timed Input.timing program.env) = true := by
  rw [← NormalizedServiceContract.timed, CallerSurgery.normalized globals locals epoch supplied]
  exact relocated_timed _ _ _ _ (SurgeryResources.timed 27)

theorem active_timed (globals locals : Bindings) (epoch : Nat) :
    (ActiveExtractionSource.operations globals locals epoch).all
      (MachineContract.timed Input.timing program.env) = true := by
  rw [← NormalizedServiceContract.timed, ActiveExtractionSource.normalized]
  have both := ActiveExtractionResources.timed 27
    (ActiveExtractionSource.data (envOf (locals ++ globals)))
    (ActiveExtractionSource.ancilla (envOf (locals ++ globals)))
    (ActiveExtractionSource.syndrome (envOf (locals ++ globals))) epoch
  simp only [ActiveExtractionResources.operations, List.all_append, Bool.and_eq_true] at both
  exact both.2

theorem maintenance_timed (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) :
    (MaintenanceExpansion.operations globals locals epoch).all
      (MachineContract.timed Input.timing program.env) = true := by
  rw [← NormalizedServiceContract.timed]
  have coordinates : NormalizedExecution.operations program.env
      (MaintenanceExpansion.operations globals locals epoch) = _ :=
    MaintenanceNormalization.normalized globals locals epoch supplied
  rw [coordinates]
  exact MaintenanceServices.timed _ _ _ _ _

#verify_clean relocated_timed
#verify_clean surgerySaved
#verify_clean active_exact
#verify_clean activePhysical
#verify_clean preparation
#verify_clean surgery
#verify_clean active
#verify_clean maintenance
#verify_clean preparation_timed
#verify_clean surgery_timed
#verify_clean active_timed
#verify_clean maintenance_timed
end FormalRV.Examples.GE2021Readout.CallerServicePhases
