import FormalRV.QParamSpecSys.CallLeases.CallMemoryPermutedInputs
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryOne
import FormalRV.QParamSpecSys.CallExecution.PhysicalDataPreservation
import FormalRV.QParamSpecSys.CallMemory.BorrowedPortCoverage

/-! Small controls for input abstraction. Reordering ports preserves occupied private slots
and return readiness. Mere instruction support must not admit an illegal data workspace. -/
namespace FormalRV.QParamSpecSys.BoundaryInputControls
open FormalRV.System.SysProg Lifetimes CallMemory
set_option autoImplicit false

private def timing : SysParams := ⟨7, 17, 23, 11, 31, 43, 59, 2⟩
private def env : String → Nat := fun _ ↦ 0
private def summary : Summary := ⟨5, 19, [(.data, 0)], [(.anc, 4), (.anc, 5)], 2, []⟩
private def saved := ClosedCallMemoryOne.certificate timing env 2 summary
  (by decide) (by decide) (by decide) rfl
private def reversed : List Key := [(.data, 1), (.data, 0)]
private theorem order : reversed.Perm (VerifiedResources.dataInputs 2) := by decide
private noncomputable def moved := CallMemoryPermutedInputs.transport saved order

theorem private_slots_survive : moved.final.peak = 4 :=
  (CallMemoryPermutedInputs.peak saved order).trans (by decide)

theorem readiness_survives : moved.final.outside.live.any
    (fun lease ↦ lease.key == (Reg.data, 0) && lease.busyUntil == 19) = true := by
  exact (CallMemoryPermutedInputs.equivalent saved order).outside.live.any_eq.trans (by decide)

theorem no_peak_discount : ¬ moved.final.peak ≤ 3 := by rw [private_slots_survive]; decide

private def badWorkspace : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)],
    work := [Site.dataAt (.lit 1)], startAt := ⟨.lit 0, .ns⟩ }

/-- The shape premise in the data-preservation rule is necessary. -/
theorem support_alone_is_insufficient : VerifiedResources.supported env badWorkspace = true ∧
    LifetimeSelectionReturn.privateData env badWorkspace = false ∧
    shapeOK env badWorkspace = false ∧
    step timing env (Lifetimes.initial [(.data, 0), (.data, 1)]) badWorkspace = none := by decide

private def child : List SysOp :=
  [{ kind := .gate1q 0, qubits := [Site.dataAt (.lit 1)], startAt := ⟨.lit 0, .ns⟩ }]

theorem missing_occurrence_refused : (Reg.data, 1) ∈ CallLifetimeContract.borrowed env child ∧
    ¬ child ⊆ ([] : List SysOp) ∧ (Reg.data, 1) ∉ CallLifetimeContract.borrowed env [] := by decide

#verify_clean private_slots_survive
#verify_clean readiness_survives
#verify_clean no_peak_discount
#verify_clean support_alone_is_insufficient
#verify_clean missing_occurrence_refused
end FormalRV.QParamSpecSys.BoundaryInputControls
