import FormalRV.Compile.System.Protocol.SystemConsumer
import FormalRV.Examples.CompilerExport.SurgeryConsumerSource
import FormalRV.Examples.CompilerExport.SurgeryConsumerResourceCertificate

/-!
The actual compiler output for a Steane logical-Y measurement into source c[0], followed by
a logical-X frame conditioned on that same source record. The exported QEC selector and the
actual system read group independently select the final pair c[4:5]. The signed source frame
and the frame reconstructed from physical site annotations are compared directly.

Resource and source/circuit certificates use one identical materialized 198-instruction trace.
This bounded boundary uses ideal instruction and decoder contracts; it does not certify a
physical decoder's error correction or supply a whole-program hardware denotation.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryConsumerCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Compile
open FormalRV.Compile.SystemSurgery

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def code := SurgeryConsumerSource.sourceCode
def sourceEnv : TranslationValidation.Environment := {}
def layout : Layout := ⟨0, 0, 1, 7, 0, 0⟩
def sourceProgram := SurgeryConsumerSource.source.progBody.get (by decide +kernel)
def sourceUnit : ValidatedAdaptive.SourceUnit :=
  (ValidatedAdaptive.readSource sourceProgram).get (by decide +kernel)
def targetUnit : ValidatedAdaptive.TargetUnit :=
  (ValidatedAdaptive.readTarget SurgeryConsumerSource.target.body).get (by decide +kernel)

abbrev ops := SurgeryConsumerResourceCertificate.certificate.ops
abbrev env := SurgeryConsumerResourceCertificate.emitted.env
abbrev timing := SurgeryConsumerResourceCertificate.timing
abbrev consumer := SurgeryConsumerResourceCertificate.consumer

def logicalFrame : FormalRV.Framework.PauliSem.PauliString :=
  (CodeInterpretation.selectedLogical code .x 0).get (by decide +kernel)
def logical : FormalRV.Framework.PauliSem.PauliString :=
  (CodeInterpretation.selectedLogical code .y 0).get (by decide +kernel)
def view : View :=
  (decode env code.d code.stabs.length (SystemConsumer.withoutFrame ops)).get
    (by decide +kernel)

def accepts (instructions : List SysOp) : Bool :=
  SystemConsumer.check timing code SurgeryConsumerSource.target.mergedDecls sourceEnv
    sourceProgram SurgeryConsumerSource.target.body layout env instructions

theorem code_is_actual_declaration : SurgeryConsumerSource.target.codes = [code] := by
  decide +kernel
theorem source_read : ValidatedAdaptive.readSource sourceProgram = some sourceUnit := by
  decide +kernel
theorem target_read :
    ValidatedAdaptive.readTarget SurgeryConsumerSource.target.body = some targetUnit := by
  decide +kernel
theorem source_guard_is_destination : ValidatedAdaptive.sameRecord sourceEnv sourceUnit := by
  decide +kernel
theorem qppm_to_qec_checked :
    ValidatedAdaptive.checkAdaptive code SurgeryConsumerSource.target.mergedDecls sourceEnv
      sourceProgram SurgeryConsumerSource.target.body = true := by decide +kernel

theorem all_emitted_instructions_checked : accepts ops = true := by decide +kernel

theorem actual_binding : SystemConsumer.Accepted timing code
    SurgeryConsumerSource.target.mergedDecls sourceEnv sourceProgram
    SurgeryConsumerSource.target.body layout env ops :=
  SystemConsumer.check_sound all_emitted_instructions_checked

theorem actual_frame_match :
    SystemConsumer.FrameMatch timing code layout env ops consumer logicalFrame := by
  decide +kernel

theorem actual_frame_word :
    SystemConsumer.frameWord code.n layout.dataBase env consumer = some logicalFrame := by
  decide +kernel

theorem logical_frame_x : logicalFrame.phase = .plus ∧
    logicalFrame.ops = [.X, .X, .X, .I, .I, .I, .I] := by decide +kernel

theorem source_selected_frame :
    CodeInterpretation.selectedLogical code .x 0 = some logicalFrame ∧
    SystemConsumer.selectedFrame code sourceEnv layout targetUnit = some logicalFrame := by
  decide +kernel

theorem actual_read_group : consumer.reads.length = 1 ∧
    Protocol.recordKeys env consumer.reads = [(.c, 4), (.c, 5)] := by decide +kernel

theorem selected_outcome (b : Bool) :
    SystemConsumer.selectedOutcome code.d layout env consumer b = some b :=
  SystemConsumer.selectedOutcome_of_match actual_frame_match b

theorem emitted_selector : targetUnit.protocol.checkSelector sourceEnv targetUnit.selector =
    true := by decide +kernel

theorem decoder_complete_before_frame :
    (SystemConsumer.beforeFrame ops).any
      (SystemConsumer.matchingDecoder timing code layout env consumer) = true ∧
    SystemConsumer.inputsDecoded timing env ops consumer = true := by decide +kernel

theorem retained_view :
    decode env code.d code.stabs.length (SystemConsumer.withoutFrame ops) = some view := by
  decide +kernel

theorem exact_quantum_spine :
    ∃ tokens, List.Forall₂ (fun op token => tokenOf env op = some token)
      (SystemConsumer.withoutFrame ops) tokens ∧
      tokens.filter (fun token => !token.neutral) = view.tokens :=
  decode_exact_spine retained_view

theorem actual_source_match : SourceMatch code layout logical view :=
  matchesSource_sound (by decide +kernel)

private def changeFrame (f : SysOp → SysOp) : List SysOp :=
  ops.map fun op => if SystemConsumer.isFrame op then f op else op

private def withoutOutcomeDecoder : List SysOp :=
  ops.filter fun op => match op.kind with
    | .decodeSyndrome _ => !(op.reads.any fun record => record.reg == .c)
    | _ => true

theorem raw_source_address_refused :
    accepts (changeFrame fun op => { op with reads := [⟨.lit 0, .lit 0, .c⟩] }) = false := by
  decide +kernel
theorem split_scratch_address_refused :
    accepts (changeFrame fun op => { op with reads := [⟨.lit 18, .lit 18, .c⟩] }) = false := by
  decide +kernel
theorem split_parity_group_refused :
    accepts (changeFrame fun op => { op with reads :=
      [⟨.lit 4, .lit 4, .c⟩, ⟨.lit 5, .lit 5, .c⟩] }) = false := by decide +kernel
theorem unconditional_frame_refused :
    accepts (changeFrame fun op => { op with reads := [] }) = false := by decide +kernel
theorem changed_frame_axis_refused :
    accepts (changeFrame fun op => { op with
      qubits := op.qubits.map fun site => { site with pauli := some 2 } }) = false := by
  decide +kernel
theorem missing_frame_support_refused :
    accepts (changeFrame fun op => { op with
      qubits := op.qubits.map fun site => { site with hi := some (.lit 1) } }) = false := by
  decide +kernel
theorem missing_outcome_decode_refused : accepts withoutOutcomeDecoder = false := by
  decide +kernel
theorem unfinished_decode_refused :
    accepts (changeFrame fun op => { op with startAt := ⟨.lit 1373, .ns⟩ }) = false := by
  decide +kernel

#verify_clean code_is_actual_declaration
#verify_clean source_read
#verify_clean target_read
#verify_clean source_guard_is_destination
#verify_clean qppm_to_qec_checked
#verify_clean all_emitted_instructions_checked
#verify_clean actual_binding
#verify_clean actual_frame_match
#verify_clean actual_frame_word
#verify_clean logical_frame_x
#verify_clean source_selected_frame
#verify_clean actual_read_group
#verify_clean selected_outcome
#verify_clean emitted_selector
#verify_clean decoder_complete_before_frame
#verify_clean retained_view
#verify_clean exact_quantum_spine
#verify_clean actual_source_match
#verify_clean raw_source_address_refused
#verify_clean split_scratch_address_refused
#verify_clean split_parity_group_refused
#verify_clean unconditional_frame_refused
#verify_clean changed_frame_axis_refused
#verify_clean missing_frame_support_refused
#verify_clean missing_outcome_decode_refused
#verify_clean unfinished_decode_refused

end FormalRV.Examples.CompilerExport.SurgeryConsumerCertificate
