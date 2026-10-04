import FormalRV.Compile.System.Protocol.SystemExtraction
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Examples.CompilerExport.SystemCode
import FormalRV.Examples.CompilerExport.SystemResourceCertificate

/-!
The source code declaration and physical instructions are exported from the same R2 fixture.
The resource certificate checks its entire trace. Here its extraction prefix is independently
recognized and connected to the existing CSS per-check Heisenberg semantics. No instruction
or stabilizer support is copied into this proof.

This does not prove a noisy implementation, a full-round quantum channel, or magic injection.
The source exporter and reset/H-to-basis-preparation interpretation remain explicit boundaries.
-/

namespace FormalRV.Examples.CompilerExport.SystemExtractionCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Compile.SystemExtraction
open FormalRV.QEC.Circuit

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sourceCode := SystemCode.sourceCode

/-- Check matrices are derived from the exported source supports, without replaying R2. -/
def code : FormalRV.QEC.CSSCode where
  n := sourceCode.n
  hx := (sourceCode.stabs.filter (fun row => row.uniformKind == some .x)).map fun row =>
    (List.range sourceCode.n).map row.support.contains
  hz := (sourceCode.stabs.filter (fun row => row.uniformKind == some .z)).map fun row =>
    (List.range sourceCode.n).map row.support.contains

def placement : Placement := ⟨0, 0, 0⟩

/-- This exact prefix contains all eight checks and their explicit ancilla returns. -/
def extractionOps : List SysOp := SystemResourceCertificate.certificate.ops.take 60

theorem exact_prefix : SystemResourceCertificate.certificate.ops =
    extractionOps ++ SystemResourceCertificate.certificate.ops.drop 60 := by
  exact (List.take_append_drop 60 SystemResourceCertificate.certificate.ops).symm

theorem source_declaration_valid :
    FormalRV.Compile.CodeInterpretation.checkCode sourceCode = true := by decide +kernel

theorem source_css_valid : code.valid = true := by decide +kernel

/-- The CSS matrix interpretation agrees with the actual source's signed stabilizer list. -/
theorem source_stabilizers :
    (FormalRV.Compile.CodeInterpretation.interpretCode sourceCode).map
      (fun declared => declared.checks) = some code.toStabilizers := by decide +kernel

theorem emitted_round_checked :
    checkRound code SystemResourceCertificate.env placement extractionOps = true := by
  decide +kernel

/-- Each actual emitted check reads exactly its declared code stabilizer in block order. -/
theorem emitted_round_measures_source :
    Round.measuredDataObs (code.n + code.hx.length + code.hz.length) code.n
      ((decodeRound SystemResourceCertificate.env code.n placement extractionOps).getD []) =
        code.toStabilizers :=
  checked_round_measures_code emitted_round_checked (by decide +kernel)

/-- The independently decoded circuit and source declaration have the same signed observables. -/
theorem source_to_emitted_observables :
    (FormalRV.Compile.CodeInterpretation.interpretCode sourceCode).map
      (fun declared => declared.checks) =
        some (Round.measuredDataObs (code.n + code.hx.length + code.hz.length) code.n
          ((decodeRound SystemResourceCertificate.env code.n placement
            extractionOps).getD [])) := by
  rw [emitted_round_measures_source]
  exact source_stabilizers

private def reverseCnot (op : SysOp) : SysOp :=
  match op.kind with
  | .gate2q 0 => { op with qubits := op.qubits.reverse }
  | _ => op

private def wrongBasis (op : SysOp) : SysOp :=
  match op.kind with
  | .measure basis => { op with kind := .measure (if basis == 0 then 1 else 0) }
  | _ => op

private def eraseSyndromeType (op : SysOp) : SysOp :=
  { op with writes := op.writes.map fun record => { record with reg := .c } }

theorem reversed_cnot_refused :
    checkRound code SystemResourceCertificate.env placement
      (extractionOps.map reverseCnot) = false := by
  decide +kernel

theorem wrong_basis_refused :
    checkRound code SystemResourceCertificate.env placement
      (extractionOps.map wrongBasis) = false := by
  decide +kernel

theorem dropped_cnot_refused :
    checkRound code SystemResourceCertificate.env placement
      (extractionOps.eraseIdx 3) = false := by decide +kernel

theorem missing_reset_refused :
    checkRound code SystemResourceCertificate.env placement (extractionOps.drop 1) = false := by
  decide +kernel

theorem missing_hadamard_refused :
    checkRound code SystemResourceCertificate.env placement
      (extractionOps.eraseIdx 1) = false := by decide +kernel

theorem missing_return_refused :
    checkRound code SystemResourceCertificate.env placement
      (extractionOps.take 59) = false := by decide +kernel

/-- Retyping syndrome outputs as raw classical bits cannot bypass the source bridge. -/
theorem raw_classical_substitution_refused :
    checkRound code SystemResourceCertificate.env placement
      (extractionOps.map eraseSyndromeType) = false := by
  decide +kernel

/-- The recognizer consumes its entire region; a factory request cannot disappear from it. -/
theorem unrecognized_suffix_refused :
    checkRound code SystemResourceCertificate.env placement
      SystemResourceCertificate.certificate.ops = false := by decide +kernel

private def withoutDecode : List SysOp :=
  SystemResourceCertificate.certificate.ops.filter fun op =>
    match op.kind with | .decodeSyndrome _ => false | _ => true

private def programOfOps (ops : List SysOp) : SysProg :=
  ops.foldr (fun op tail => .seq (.op op) tail) .skip

/-- Keeping the circuit's required syndrome outputs makes omission of the decoder fail. -/
theorem missing_decoder_refused :
    (Protocol.check SystemResourceCertificate.timing SystemResourceCertificate.env []
      (programOfOps withoutDecode)).isNone = true := by decide +kernel

#verify_clean exact_prefix
#verify_clean source_declaration_valid
#verify_clean source_css_valid
#verify_clean source_stabilizers
#verify_clean emitted_round_checked
#verify_clean emitted_round_measures_source
#verify_clean source_to_emitted_observables
#verify_clean reversed_cnot_refused
#verify_clean wrong_basis_refused
#verify_clean dropped_cnot_refused
#verify_clean missing_reset_refused
#verify_clean missing_hadamard_refused
#verify_clean missing_return_refused
#verify_clean raw_classical_substitution_refused
#verify_clean unrecognized_suffix_refused
#verify_clean missing_decoder_refused

end FormalRV.Examples.CompilerExport.SystemExtractionCertificate
