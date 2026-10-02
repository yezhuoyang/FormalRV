import FormalRV.Examples.DirectFrames.Certificates
import FormalRV.Examples.SignedExtraction.five

namespace FormalRV.Examples.DirectFrames.Controls
open FormalRV.System.SysProg FormalRV.Compile FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def original := steane_y.raw[0]'(by decide +kernel)
def wrongAxis : SysOp :=
  { original with qubits := original.qubits.map (fun q : Site ↦ { q with pauli := some 0 }) }
def noAxis : SysOp :=
  { original with qubits := original.qubits.map (fun q : Site ↦ { q with pauli := none }) }

theorem wrong_axis_refused :
    (DirectFrame.certify steane_y.code steane_y.env0 steane_y.localSource
      [wrongAxis]).isNone = true := by
  decide +kernel
theorem missing_axis_refused :
    (DirectFrame.certify steane_y.code steane_y.env0 steane_y.localSource
      [noAxis]).isNone = true := by
  decide +kernel
theorem wrong_patch_refused :
    (DirectFrame.certify steane_y.code steane_y.env1 steane_y.localSource
      [original]).isNone = true := by
  decide +kernel
theorem hidden_record_refused :
    (DirectFrame.certify steane_y.code steane_y.env0 steane_y.localSource
      [{ original with reads := [{base := .lit 0, hi := .lit 0}] }]).isNone = true := by
  decide +kernel
theorem extra_op_refused :
    (DirectFrame.certify steane_y.code steane_y.env0 steane_y.localSource
      [original, original]).isNone = true := by decide +kernel

def anc : Site := {reg := .anc, idx := .lit 0}
def allocate : SysOp :=
  {kind := .requestAncilla (.lit 1), qubits := [anc], startAt := ⟨.lit 0, .ns⟩}
def release : SysOp :=
  {kind := .releaseAncilla (.lit 1), qubits := [anc], startAt := ⟨.lit 1000, .ns⟩}
def factory : SysOp := { original with work := [anc] }
def record (reg : CReg) : SysOp :=
  { original with writes := [⟨.lit 0, .lit 0, reg⟩] }

-- These test historical identity uniqueness only; they do not claim protocol admission.
theorem reallocation_after_release_refused :
    WholeTraceSSA.check (fun _ ↦ 0) [allocate, release, allocate] = false := by cbv
theorem factory_workspace_alias_refused :
    WholeTraceSSA.check (fun _ ↦ 0) [allocate, release, factory] = false := by cbv
theorem duplicate_record_refused :
    WholeTraceSSA.check (fun _ ↦ 0) [record .syndrome, record .syndrome] = false := by cbv
theorem different_record_namespaces_accepted :
    WholeTraceSSA.check (fun _ ↦ 0) [record .c, record .syndrome] = true := by cbv
theorem extraction_trace_ssa :
    WholeTraceSSA.check SignedExtraction.five.program.env SignedExtraction.five.raw = true := by
  cbv

theorem malformed_call_refused :
    (ArtifactRead.readTargetCall "flip(0) trailing".toList).isNone = true := by decide +kernel
theorem scalar_call_arguments_retained :
    ArtifactRead.readTargetCall "flip(q + 1, 7, LogicData)".toList =
      some (.call "flip" [.add (.var "q") (.lit 1), .lit 7, .var "LogicData"]) := by decide +kernel

#verify_clean wrong_axis_refused
#verify_clean missing_axis_refused
#verify_clean wrong_patch_refused
#verify_clean hidden_record_refused
#verify_clean extra_op_refused
#verify_clean reallocation_after_release_refused
#verify_clean factory_workspace_alias_refused
#verify_clean duplicate_record_refused
#verify_clean different_record_namespaces_accepted
#verify_clean extraction_trace_ssa
#verify_clean malformed_call_refused
#verify_clean scalar_call_arguments_retained
end FormalRV.Examples.DirectFrames.Controls
