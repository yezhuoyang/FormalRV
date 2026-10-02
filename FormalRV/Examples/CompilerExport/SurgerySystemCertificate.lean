import FormalRV.Compile.SystemSurgeryQuantum
import FormalRV.Examples.CompilerExport.SurgerySource
import FormalRV.Examples.CompilerExport.SurgeryResourceCertificate

/-!
Independent source comparison for the entire actual Rules1/Rules2 Steane logical-Y fixture.
The resource proof and circuit recognizer consume exactly the same materialized instructions.
All signed observables, records and decoder bands are derived from the two exported ASTs.
The single-check matrix bridge is an ideal instruction contract; a global address/tensor
adapter and a full physical SysProg denotation remain separate proof obligations.
This fixture has no output consumer or exported source-result map. Its derived selector
checks the final-pair convention, not the compiler's binding of the source destination.
-/

namespace FormalRV.Examples.CompilerExport.SurgerySystemCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Compile.SystemSurgery
open FormalRV.Compile

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def code := SurgerySource.sourceCode
def sourceEnv : TranslationValidation.Environment := {}
def layout : Layout := ⟨0, 0, 1, 7, 0, 0⟩

def sourceProtocol : TranslationValidation.Protocol :=
  (TranslationValidation.read SurgerySource.target.body).get (by decide +kernel)

def sourceFactors : List FormalRV.QParamPPM.PFactorS :=
  match SurgerySource.source.progBody with | some (.measP factors _) => factors | _ => []

abbrev ops := SurgeryResourceCertificate.certificate.ops
abbrev env := SurgeryResourceCertificate.emitted.env

def accepts (instructions : List SysOp) : Bool :=
  check code SurgerySource.target.mergedDecls sourceEnv sourceProtocol layout env instructions

def view : View := (decode env code.d code.stabs.length ops).get (by decide +kernel)

def logical : FormalRV.Framework.PauliSem.PauliString :=
  (CodeInterpretation.selectedLogical code .y 0).get (by decide +kernel)

theorem code_is_actual_declaration : SurgerySource.target.codes = [code] := by decide +kernel

theorem qppm_to_qec_checked :
    TranslationValidation.checkMeasurement code SurgerySource.target.mergedDecls sourceEnv
      sourceFactors SurgerySource.target.body = true := by decide +kernel

theorem source_protocol_read :
    TranslationValidation.read SurgerySource.target.body = some sourceProtocol := by decide +kernel

theorem source_code_valid : CodeInterpretation.checkCode code = true := by decide +kernel

theorem all_emitted_instructions_checked : accepts ops = true := by decide +kernel

theorem actual_view : decode env code.d code.stabs.length ops = some view := by decide +kernel

theorem exact_quantum_spine :
    ∃ tokens, List.Forall₂ (fun op token => tokenOf env op = some token) ops tokens ∧
      tokens.filter (fun token => !token.neutral) = view.tokens :=
  decode_exact_spine actual_view

theorem actual_source_match : SourceMatch code layout logical view :=
  matchesSource_sound (by decide +kernel)

theorem logical_y_sign : logical.phase = .minus ∧
    logical.ops = [.Y, .Y, .Y, .I, .I, .I, .I] := by decide +kernel

/-- The derived final pair required by the convention; no emitted consumer is checked here. -/
theorem final_outcome_pair : outcomePair code.d layout = [(.c, 4), (.c, 5)] := by decide +kernel

def selector : FormalRV.QParamQEC.Syntax.CSel :=
  .bits .cRec ⟨.lit (layout.outcomeBase + 2 * (code.d - 1)),
    .lit (layout.outcomeBase + 2 * code.d)⟩ 0

theorem derived_selector_matches_convention :
    sourceProtocol.checkSelector sourceEnv selector = true := by
  decide +kernel

theorem exact_decoders :
    view.parentDecodeRounds = 3 ∧ view.outcomeDecodeRounds = 3 ∧
    view.parentDecodeRecords = recordRange .syndrome 0 18 ∧
    view.outcomeDecodeRecords = recordRange .c 0 6 := by decide +kernel

/-- Every recognized merge check has the full branch for its signed source observable. -/
theorem merge_check_instrument (pair : Check × Nat) (member : pair ∈ view.mergeChecks.zipIdx)
    (ρ : SystemSurgeryQuantum.Density (code.n + 1)) (b : Bool) :
    SystemSurgeryQuantum.checkBranch pair.1 code.n layout true ρ b =
      some (FormalRV.QEC.Semantics.CanonicalSurgery.extractCheck
        (SignedPauliMatrix.signedMatrix (code.n + 1)
          (if pair.2 % 2 = 0 then connection logical else bare code.n)) ρ b) := by
  have matched := actual_source_match.2.2.2.1 pair member
  apply SystemSurgeryQuantum.checkBranch_eq_extractCheck pair.1 code.n layout true _
    matched.2.2.2.2 _ ρ b
  split <;> simp [connection, bare, logical_y_sign.1]

/-- Every actual parent check measures its declared stabilizer, including disturbance. -/
theorem parent_check_instrument (pair : Check × Nat) (member : pair ∈ view.parentChecks.zipIdx) :
    ∃ row, code.stabs[pair.2 % code.stabs.length]? = some row ∧
      ∀ (ρ : SystemSurgeryQuantum.Density code.n) (b : Bool),
        SystemSurgeryQuantum.checkBranch pair.1 code.n layout false ρ b =
          some (FormalRV.QEC.Semantics.CanonicalSurgery.extractCheck
            (SignedPauliMatrix.signedMatrix code.n (CodeInterpretation.denseOper code.n row))
            ρ b) := by
  obtain ⟨row, hrow, _, _, _, _, observable⟩ :=
    actual_source_match.2.2.2.2.2.1 pair member
  refine ⟨row, hrow, fun ρ b => ?_⟩
  exact SystemSurgeryQuantum.checkBranch_eq_extractCheck pair.1 code.n layout false _
    observable (CodeInterpretation.denseOper_real code.n row) ρ b

private def withoutPhase (instructions : List SysOp) : List SysOp :=
  instructions.filter fun op => match op.kind with | .gate1q 3 => false | _ => true

private def wrongControlledY (op : SysOp) : SysOp :=
  match op.kind with | .gate2q 2 => { op with kind := .gate2q 0 } | _ => op

private def reverseControlled (op : SysOp) : SysOp :=
  match op.kind with | .gate2q _ => { op with qubits := op.qubits.reverse } | _ => op

private def withoutDecoder (reg : CReg) : List SysOp :=
  ops.filter fun op => match op.kind with
    | .decodeSyndrome _ => !(op.reads.any fun record => record.reg == reg)
    | _ => true

private def wrongDecodeRounds (op : SysOp) : SysOp :=
  match op.kind with
  | .decodeSyndrome _ => { op with kind := .decodeSyndrome (.lit 1) }
  | _ => op

private def noSplitRecord (op : SysOp) : SysOp :=
  match op.kind with
  | .measure 1 =>
      if Lifetimes.keysOf env 1 op.qubits == [(.anc, layout.surgeryAncilla)] then
        { op with writes := [] } else op
  | _ => op

theorem missing_y_phase_refused : accepts (withoutPhase ops) = false := by decide +kernel
theorem changed_y_axis_refused : accepts (ops.map wrongControlledY) = false := by decide +kernel
theorem reversed_control_refused : accepts (ops.map reverseControlled) = false := by decide +kernel
theorem missing_parent_decode_refused : accepts (withoutDecoder .syndrome) = false := by
  decide +kernel
theorem missing_outcome_decode_refused : accepts (withoutDecoder .c) = false := by decide +kernel
theorem wrong_decode_rounds_refused : accepts (ops.map wrongDecodeRounds) = false := by
  decide +kernel
theorem missing_split_record_refused : accepts (ops.map noSplitRecord) = false := by decide +kernel

private def withoutRoutes : List SysOp :=
  ops.filter fun op => match op.kind with | .route => false | _ => true

private def withoutReleases : List SysOp :=
  ops.filter fun op => match op.kind with | .releaseAncilla _ => false | _ => true

/-- Erased quantum-neutral services must still pass the resource checker on the same trace. -/
theorem missing_route_refused :
    (VerifiedResources.certify SurgeryResourceCertificate.timing env
      SurgeryResourceCertificate.supply [] 7
      (Materialize.asProgram withoutRoutes)).isNone = true := by
  decide +kernel

theorem missing_release_refused :
    (VerifiedResources.certify SurgeryResourceCertificate.timing env
      SurgeryResourceCertificate.supply [] 7
      (Materialize.asProgram withoutReleases)).isNone = true := by
  decide +kernel

#verify_clean code_is_actual_declaration
#verify_clean qppm_to_qec_checked
#verify_clean source_protocol_read
#verify_clean source_code_valid
#verify_clean all_emitted_instructions_checked
#verify_clean actual_view
#verify_clean exact_quantum_spine
#verify_clean actual_source_match
#verify_clean logical_y_sign
#verify_clean final_outcome_pair
#verify_clean derived_selector_matches_convention
#verify_clean exact_decoders
#verify_clean merge_check_instrument
#verify_clean parent_check_instrument
#verify_clean missing_y_phase_refused
#verify_clean changed_y_axis_refused
#verify_clean reversed_control_refused
#verify_clean missing_parent_decode_refused
#verify_clean missing_outcome_decode_refused
#verify_clean wrong_decode_rounds_refused
#verify_clean missing_split_record_refused
#verify_clean missing_route_refused
#verify_clean missing_release_refused

end FormalRV.Examples.CompilerExport.SurgerySystemCertificate
