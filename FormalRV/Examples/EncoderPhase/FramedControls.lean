import FormalRV.Examples.EncoderPhase.CompleteCaller

/-! Branch order, impossible outcomes, and dispatcher errors remain observable in the
complete framed contract. These are quantum/control checks, not guarded resource admission. -/
namespace FormalRV.Examples.EncoderPhase.FramedControls

set_option autoImplicit false

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentQuantum CompleteCaller BorrowedCaller PhysicalExecution

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem outcomes_in_order (state : DensityState (S × Fin 8)) :
    (output state).map (fun next ↦ next.records .m 0) = [false, true] := by
  simp [output, measuredState, State.write]

theorem dropping_impossible_outcome_changes_result (state : DensityState (S × Fin 8)) :
    (output state).take 1 ≠ output state := by
  intro same
  have lengths := congrArg List.length same
  simp [output] at lengths

theorem reversing_outcomes_changes_result (state : DensityState (S × Fin 8)) :
    (output state).reverse ≠ output state := by
  intro same
  have records := congrArg (List.map (fun next ↦ next.records .m 0)) same
  rw [List.map_reverse, outcomes_in_order] at records
  cases records

theorem zero_fuel_reports_call (state : DensityState (S × Fin 8)) :
    execute (SystemFramedInstrument.leaf block) program.gadgets program.witness 0 env 0
      program.body state = .error (.callFuel "preparePhase") := by
  rw [actual_call]
  rfl

theorem wrong_arity_reports_call (state : DensityState (S × Fin 8)) :
    execute (SystemFramedInstrument.leaf block) program.gadgets program.witness 1 env 0
      (.call "preparePhase" [.lit 1] ⟨.lit 0, .ns⟩) state =
        .error (.callArity "preparePhase" 0 1) := rfl

theorem missing_callee_reports_call (state : DensityState (S × Fin 8)) :
    execute (SystemFramedInstrument.leaf block) [] [] 1 env 0
      (.call "absent" [] ⟨.lit 0, .ns⟩) state = .error (.missingGadget "absent") := rfl

#verify_clean outcomes_in_order
#verify_clean dropping_impossible_outcome_changes_result
#verify_clean reversing_outcomes_changes_result
#verify_clean zero_fuel_reports_call
#verify_clean wrong_arity_reports_call
#verify_clean missing_callee_reports_call

end FormalRV.Examples.EncoderPhase.FramedControls
