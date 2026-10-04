import FormalRV.Examples.GE2021Readout.ReadoutLower
import FormalRV.Examples.GE2021Readout.CallerPreparation
import FormalRV.Examples.GE2021Readout.ActiveExtractionResources
import FormalRV.QParamSpecSys.Normalization.InstantiationTiming
import FormalRV.QParamSpecSys.LowerBounds.OperationListFold

/-! Completion of the actual full readout's concrete emitted timestamps. This is a timing
theorem, not yet its complete memory/protocol and opaque-call admission certificate. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutCompletion
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option Elab.async false

theorem preparation (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies PreparationSource.scope (locals ++ globals)) :
    TextResourceAudit.completionNs Input.timing program.env
      (PreparationSource.operations globals locals epoch) ≤ epoch+3240 := by
  rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion]
  change TextResourceAudit.completionNs Input.timing program.env
    (NormalizedExecution.operations program.env
      (PreparationSource.operations globals locals epoch)) ≤ _
  rw [CallerPreparation.normalized globals locals epoch supplied]
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨shifted, shiftedMember, rfl⟩ := List.mem_map.mp present
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp shiftedMember
  have saved := (TextResourceAudit.completion_le_iff _ _ _ _).mp
    PreparationResources.local_completion.le _ (List.mem_map.mpr ⟨original, inside, rfl⟩)
  change original.startAt.toNs program.env + epoch +
    opHoldNsAt Input.timing program.env original.kind ≤ _
  change original.startAt.toNs program.env +
    opHoldNsAt Input.timing program.env original.kind ≤ 3240 at saved
  omega

theorem surgery_static : SurgerySource.templates.all InstantiationTiming.fixed = true := by
  decide +kernel

theorem surgery_local : TextResourceAudit.completionNs Input.timing program.env
    SurgerySource.templates ≤ 13040 := by decide +kernel

theorem surgery (globals locals : Bindings) (epoch : Nat) :
    TextResourceAudit.completionNs Input.timing program.env
      (SurgeryExpansion.operations globals locals epoch) ≤ epoch+267840 := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
  unfold SurgeryExpansion.operations at present
  obtain ⟨i, index, inside⟩ := List.mem_flatMap.mp present
  have bound := InstantiationTiming.completion Input.timing program.env
    ((("rv_s", i) :: locals) ++ globals) (epoch+i*9800) 13040
      SurgerySource.templates surgery_static surgery_local
  have endAt := (TextResourceAudit.completion_le_iff _ _ _ _).mp bound _
    (List.mem_map.mpr ⟨op, inside, rfl⟩)
  have legal := List.mem_range.mp index
  exact endAt.trans (by omega)

theorem active (globals locals : Bindings) (epoch : Nat) :
    TextResourceAudit.completionNs Input.timing program.env
      (ActiveExtractionSource.operations globals locals epoch) ≤ epoch+9820440 := by
  rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion]
  change TextResourceAudit.completionNs Input.timing program.env
    (NormalizedExecution.operations program.env
      (ActiveExtractionSource.operations globals locals epoch)) ≤ _
  rw [ActiveExtractionSource.normalized]
  have bound := ActiveExtractionResources.completion 27
    (ActiveExtractionSource.data (envOf (locals ++ globals)))
    (ActiveExtractionSource.ancilla (envOf (locals ++ globals)))
    (ActiveExtractionSource.syndrome (envOf (locals ++ globals))) epoch
  rw [ActiveExtractionResources.operations, OperationListFold.completion_append] at bound
  exact (le_max_right _ _).trans (bound.trans (by omega))

def finish (i : Nat) := if i = 1 then 38929315 else 29268715

theorem slots (i : Nat) (legal : i < 3) :
    let values := envOf ((("i", i) :: ReadoutAssembly.locals) ++ Input.program.witness)
    CallerSource.upper.eval values - CallerSource.lower.eval values = if i = 1 then 3 else 2 := by
  interval_cases i <;> decide +kernel

theorem tail_shift (globals locals : Bindings) (epoch : Nat) :
    CallerFinalization.operations globals locals epoch =
      (CallerFinalization.operations globals locals 0).map
        (ClockTranslation.operation program.env epoch) := by
  simp only [CallerFinalization.operations, List.map_cons, List.map_nil, instantiateOp,
    ClockTranslation.operation, Time.toNs, nexpr_eval, Nat.zero_add, Nat.add_comm]

theorem tail_local (i : Nat) (legal : i < 3) : TextResourceAudit.completionNs Input.timing
    program.env (CallerFinalization.operations Input.program.witness
      (("i", i) :: ReadoutAssembly.locals) 0) ≤ finish i := by
  interval_cases i <;> decide +kernel

theorem iteration (i epoch : Nat) (legal : i < 3) :
    TextResourceAudit.completionNs Input.timing program.env
      (ReadoutAssembly.iterationOps Input.program.witness
        (("i", i) :: ReadoutAssembly.locals) epoch) ≤ epoch+finish i := by
  have supplied := ReadoutLower.root_iteration_scope i
  have a := preparation Input.program.witness (("i", i) :: ReadoutAssembly.locals) epoch
    (SourceLoopFamily.restrict supplied (by
      intro name member
      simp only [PreparationSource.scope, CallerSource.scope, List.mem_cons,
        List.mem_singleton] at member ⊢
      tauto))
  have b := surgery Input.program.witness (("i", i) :: ReadoutAssembly.locals) epoch
  have c := active Input.program.witness (("i", i) :: ReadoutAssembly.locals) epoch
  have d := CallerMaintenanceSchedule.completion Input.program.witness
    (("i", i) :: ReadoutAssembly.locals) epoch supplied
  have e : TextResourceAudit.completionNs Input.timing program.env
      (CallerFinalization.operations Input.program.witness
        (("i", i) :: ReadoutAssembly.locals) epoch) ≤ epoch+finish i := by
    rw [tail_shift, ClockTranslation.completion _ _ _ _ (by
      change (_ :: _ : List SysOp) ≠ []
      exact List.cons_ne_nil _ _)]
    simpa only [Nat.add_comm] using Nat.add_le_add_right (tail_local i legal) epoch
  rw [ReadoutAssembly.iterationOps, OperationListFold.completion_append,
    OperationListFold.completion_append, OperationListFold.completion_append,
    OperationListFold.completion_append]
  rw [slots i legal] at d
  have minimum : 9820440 ≤ finish i := by
    by_cases middle : i = 1 <;> simp [finish, middle]
  have lastSlot : (if i = 1 then 3 else 2)*9660600+9820440 ≤ finish i := by
    by_cases middle : i = 1 <;> simp [finish, middle]
  have dFits : epoch+(if i = 1 then 3 else 2)*9660600+9820440 ≤ epoch+finish i := by
    simpa only [Nat.add_assoc] using Nat.add_le_add_left lastSlot epoch
  exact max_le (a.trans (Nat.add_le_add_left ((by decide : 3240 ≤ 9820440).trans minimum) epoch))
    (max_le (b.trans (Nat.add_le_add_left ((by decide : 267840 ≤ 9820440).trans minimum) epoch))
      (max_le (c.trans (Nat.add_le_add_left minimum epoch)) (max_le (d.trans dFits) e)))

theorem root_completion : TextResourceAudit.completionNs Input.timing program.env
    ReadoutAssembly.rootOps ≤ 107127345 := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, present, rfl⟩ := List.mem_map.mp member
  unfold ReadoutAssembly.rootOps ReadoutAssembly.operations at present
  dsimp only at present
  obtain ⟨i, index, inside⟩ := List.mem_flatMap.mp present
  have legal : i < 3 := by
    have bound := List.mem_range.mp index
    rwa [ReadoutAssembly.root_coordinates.2.1] at bound
  have bound := iteration i (0+i*ReadoutAssembly.period.toNs
    (envOf (ReadoutAssembly.locals ++ Input.program.witness))) legal
  have endAt := (TextResourceAudit.completion_le_iff _ _ _ _).mp bound _
    (List.mem_map.mpr ⟨op, inside, rfl⟩)
  rw [ReadoutAssembly.root_coordinates.2.2] at endAt
  exact endAt.trans (by interval_cases i <;> decide +kernel)

/-- The caller owns the entire printed call interval, including its final unused slot. -/
theorem root_reservation : Input.readout.span.toNs
    (envOf (ReadoutAssembly.locals ++ Input.program.witness)) = 116787945 := by decide +kernel

theorem within_reservation : TextResourceAudit.completionNs Input.timing program.env
    ReadoutAssembly.rootOps ≤ Input.readout.span.toNs
      (envOf (ReadoutAssembly.locals ++ Input.program.witness)) := by
  rw [root_reservation]
  exact root_completion.trans (by decide)

#verify_clean preparation
#verify_clean surgery_static
#verify_clean surgery_local
#verify_clean surgery
#verify_clean active
#verify_clean slots
#verify_clean tail_shift
#verify_clean tail_local
#verify_clean iteration
#verify_clean root_completion
#verify_clean root_reservation
#verify_clean within_reservation
end FormalRV.Examples.GE2021Readout.ReadoutCompletion
