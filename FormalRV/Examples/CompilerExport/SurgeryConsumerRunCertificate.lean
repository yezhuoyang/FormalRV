import FormalRV.Examples.CompilerExport.SurgeryRunCertificate
import FormalRV.Examples.CompilerExport.SurgeryConsumerCertificate

/-!
The actual measurement-and-frame example is observed in the source's named record namespace.
Its retained surgery plan is compared to the previously proved plan, while the conditional
frame word and its single XOR read group are independently read from the actual system call.
The source and system frame operators are never equated by a whole-program assumption.

The ideal primitive, decoder and virtual-frame contracts remain explicit interpretation
boundaries. This is a source-record observation of the checked final-pair convention, not a
claim that scratch system records have the source's raw addresses or that physical pulses
have independently proved this virtual-frame implementation.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryConsumerRunCertificate

open Matrix FormalRV.PauliRotation
open FormalRV.Compile
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryRun
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.QParamPPM.Instrument (measuredState)

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := SurgeryConsumerCertificate.code
abbrev layout := SurgeryConsumerCertificate.layout
abbrev sourceEnv := SurgeryConsumerCertificate.sourceEnv
abbrev sourceUnit := SurgeryConsumerCertificate.sourceUnit
abbrev logical := SurgeryRunCertificate.logical
abbrev logicalFrame := SurgeryConsumerCertificate.logicalFrame
abbrev interpretedCode := SurgeryRunCertificate.interpretedCode

def plan : Plan := (Plan.read SurgeryConsumerCertificate.view).get (by decide +kernel)

abbrev ProgramState :=
  FormalRV.QParamPPM.Instrument.State (SystemSurgeryQuantum.Density code.n)

theorem actual_plan_read : Plan.read SurgeryConsumerCertificate.view = some plan := by
  decide +kernel

theorem exact_retained_plan :
    plan.mergeChecks = SurgeryConsumerCertificate.view.mergeChecks ∧
      plan.parents = SurgeryConsumerCertificate.view.parentChecks :=
  Plan.read_sound actual_plan_read

/-- The additional actual frame and changed release times leave every retained check intact. -/
theorem same_retained_plan : plan = SurgeryRunCertificate.plan := by decide +kernel

theorem source_code_interpretation :
    CodeInterpretation.interpretCode code = some interpretedCode := by decide +kernel

theorem exact_source_factors :
    sourceUnit.measurement = [⟨.lit 0, .y, .q⟩] ∧
      sourceUnit.frame = [⟨.lit 0, .x, .q⟩] := by decide +kernel

theorem selected_source_measurement :
    CodeInterpretation.selectedLogical code .y 0 = some logical := by decide +kernel

theorem selected_source_frame :
    CodeInterpretation.selectedLogical code .x 0 = some logicalFrame :=
  SurgeryConsumerCertificate.source_selected_frame.1

/-- The actual one-group selector evaluates the final pair's XOR; other groups are refused. -/
theorem actual_selected_outcome (b : Bool) :
    SystemConsumer.selectedOutcome code.d layout SurgeryConsumerCertificate.env
      SurgeryConsumerCertificate.consumer b = some b :=
  SurgeryConsumerCertificate.selected_outcome b

theorem actual_measurement_branch (ρ : SystemSurgeryQuantum.Density code.n) (b : Bool)
    (hstate : ∀ g ∈ interpretedCode.checks,
      signedMatrix code.n g * ρ = ρ ∧ ρ * signedMatrix code.n g = ρ) :
    run code.n layout plan ρ b =
      some (projHalf (signedMatrix code.n logical) b * ρ *
        projHalf (signedMatrix code.n logical) b) := by
  rw [same_retained_plan]
  exact SurgeryRunCertificate.run_measures_actual_logical ρ b hstate

/-- Run the actual retained words, read the actual final-pair group, and interpret the actual
annotated frame. The checked record renaming exposes the result at its source destination. -/
noncomputable def runObserved (state : ProgramState) (b : Bool) : Option ProgramState := do
  let ρ ← run code.n layout plan state.quantum b
  let active ← SystemConsumer.selectedOutcome code.d layout SurgeryConsumerCertificate.env
    SurgeryConsumerCertificate.consumer b
  let frame ← SystemConsumer.frameWord code.n layout.dataBase SurgeryConsumerCertificate.env
    SurgeryConsumerCertificate.consumer
  return measuredState state sourceUnit.destination.reg
    (ValidatedAdaptive.recordIndex sourceEnv sourceUnit.destination) b
    (ValidatedAdaptive.frameIf (signedMatrix code.n frame) active ρ)

/-- Every outcome branch agrees with the existing source measurement/conditional-frame
semantics, including its named classical record and the complete data density matrix. -/
theorem runObserved_eq_source (state : ProgramState) (b : Bool)
    (hstate : ∀ g ∈ interpretedCode.checks,
      signedMatrix code.n g * state.quantum = state.quantum ∧
        state.quantum * signedMatrix code.n g = state.quantum) :
    runObserved state b = some (ValidatedAdaptive.sourceBranch sourceEnv sourceUnit
      (signedMatrix code.n logical) (signedMatrix code.n logicalFrame) state b) := by
  simp only [runObserved, actual_measurement_branch state.quantum b hstate,
    actual_selected_outcome, SurgeryConsumerCertificate.actual_frame_word]
  apply congrArg some
  exact (ValidatedAdaptive.sourceBranch_sameRecord sourceEnv sourceUnit
    (signedMatrix code.n logical) (signedMatrix code.n logicalFrame) state b
    SurgeryConsumerCertificate.source_guard_is_destination).symm

/-- The result observed at the parsed source destination contains exactly this branch's bit. -/
theorem source_named_result (state : ProgramState) (b : Bool)
    (hstate : ∀ g ∈ interpretedCode.checks,
      signedMatrix code.n g * state.quantum = state.quantum ∧
        state.quantum * signedMatrix code.n g = state.quantum) :
    (runObserved state b).map (fun out => out.records sourceUnit.destination.reg
      (ValidatedAdaptive.recordIndex sourceEnv sourceUnit.destination)) = some b := by
  rw [runObserved_eq_source state b hstate, Option.map_some,
    ValidatedAdaptive.sourceBranch_sameRecord sourceEnv sourceUnit
      (signedMatrix code.n logical) (signedMatrix code.n logicalFrame) state b
      SurgeryConsumerCertificate.source_guard_is_destination]
  simp [measuredState, FormalRV.QParamPPM.Instrument.State.write]

#verify_clean actual_plan_read
#verify_clean exact_retained_plan
#verify_clean same_retained_plan
#verify_clean source_code_interpretation
#verify_clean exact_source_factors
#verify_clean selected_source_measurement
#verify_clean selected_source_frame
#verify_clean actual_selected_outcome
#verify_clean actual_measurement_branch
#verify_clean runObserved_eq_source
#verify_clean source_named_result

end FormalRV.Examples.CompilerExport.SurgeryConsumerRunCertificate
