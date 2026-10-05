import FormalRV.Compile.Execution.GuardedPreparationCursor
import FormalRV.Examples.CompilerExport.AllFixtures

/-! Static reservations and dynamic bindings at the actual Tdg correction guard. -/

namespace FormalRV.CompilerExportTests.GuardedPreparationControls

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog)
open GuardedPreparationCursor

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Structural reservation order; a retained guard reserves its body's declared bands. -/
def allocationBands : Prog → List TargetExecution.Pair
  | .seq a b => allocationBands a ++ allocationBands b
  | .guard _ body | .forRange _ _ _ body => allocationBands body
  | .stmt (.alloc .logical band) => [band.at {}]
  | _ => []

theorem actual_t_bands : allocationBands TInjection.target.body = [(0, 1), (1, 2)] := by decide

theorem actual_tdg_bands :
    allocationBands TdgInjection.target.body = [(0, 1), (1, 2), (2, 3)] := by decide

def afterT : Cursor := ({} : Cursor).prepare true .tState 0
def afterGuard (taken : Bool) : Cursor := afterT.prepare taken .yState 1
def afterNegative (taken : Bool) : Cursor := (afterGuard taken).prepare true .yState 2

theorem negative_band_both_branches (taken : Bool) :
    (afterGuard taken).band .yState = (2, 3) := rfl

theorem negative_band_matches_actual (taken : Bool) :
    (allocationBands TdgInjection.target.body)[2]? = some ((afterGuard taken).band .yState) := by
  rw [actual_tdg_bands]
  rfl

/-- This is the incorrect policy: the false branch does not visit the reserved preparation. -/
def naiveAfterGuard : PreparationExecution.Ports := ({} : PreparationExecution.Ports).bind .tState 0

theorem naive_false_guard_chooses_wrong_band :
    naiveAfterGuard.band .yState = (1, 2) ∧
      naiveAfterGuard.band .yState ≠ (afterGuard false).band .yState := by decide

theorem false_guard_keeps_unbound_port :
    (afterGuard false).addressing.ancilla 1 = none := rfl

theorem true_guard_binds_optional_port :
    (afterGuard true).addressing.ancilla 1 = some ("LogicalAncilla", 1, 0) := rfl

theorem negative_port_both_branches (taken : Bool) :
    (afterNegative taken).addressing.ancilla 2 = some ("LogicalAncilla", 2, 0) := by
  exact true_port (afterGuard taken) .yState 2 0 (by decide)

theorem reservation_does_not_determine_active_ports :
    (afterGuard false).reserved = (afterGuard true).reserved ∧
      (afterGuard false).addressing.ancilla 1 ≠ (afterGuard true).addressing.ancilla 1 := by decide

def oldRecord : Cursor := ({} : Cursor).write true .m 2 (80, 82)
def newRecord (taken : Bool) : Cursor := oldRecord.write taken .m 2 (16, 18)
def recordState : TargetExecution.State Unit := ⟨(), fun pair ↦ pair == (16, 18)⟩
def initial : CReg → Nat → Bool := fun _ _ ↦ true

theorem false_guard_preserves_old_record :
    (ExecutionSimulation.observe (newRecord false).records initial recordState).records .m 2 = false := by decide

theorem naive_record_join_changes_visible_event :
    (ExecutionSimulation.observe (newRecord false).records initial recordState).records .m 2 ≠
      (ExecutionSimulation.observe (newRecord true).records initial recordState).records .m 2 := by decide

#verify_clean actual_t_bands
#verify_clean actual_tdg_bands
#verify_clean negative_band_both_branches
#verify_clean negative_band_matches_actual
#verify_clean naive_false_guard_chooses_wrong_band
#verify_clean false_guard_keeps_unbound_port
#verify_clean true_guard_binds_optional_port
#verify_clean negative_port_both_branches
#verify_clean reservation_does_not_determine_active_ports
#verify_clean false_guard_preserves_old_record
#verify_clean naive_record_join_changes_visible_event

end FormalRV.CompilerExportTests.GuardedPreparationControls
