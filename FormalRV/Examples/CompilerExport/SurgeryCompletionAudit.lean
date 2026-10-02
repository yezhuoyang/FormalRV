import FormalRV.Examples.CompilerExport.SurgerySystemCertificate

/-! Resource-relevant omissions in the actual canonical surgery fixture.
The independent source/circuit checker already specifies the complete protocol; these
controls tie the new native admission gate to concrete omissions it previously allowed.
This is an ideal protocol completeness check, not a noisy fault-tolerance claim.
-/
namespace FormalRV.Examples.CompilerExport.SurgeryCompletionAudit
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Compile.SystemSurgery
open SurgerySystemCertificate (ops env accepts layout)
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

sys_def current from "compiler/examples/checked_surgery.sysprog"
theorem current_artifact : current = SurgeryResourceCertificate.emitted := by rfl

def parentOperation (op : SysOp) : Bool :=
  op.qubits.any (fun site ↦ site.reg == .anc &&
    layout.parentAncillaBase ≤ site.idx.eval env) ||
  op.writes.any (fun band ↦ band.reg == .syndrome) ||
  op.reads.any (fun band ↦ band.reg == .syndrome)

def outcomeDecode (op : SysOp) : Bool := match op.kind with
  | .decodeSyndrome _ => op.reads.any (fun band ↦ band.reg == .c)
  | _ => false

def splitRead (op : SysOp) : Bool :=
  match tokenOf env op with
  | some (.measure .z site _) => site == (.anc, layout.surgeryAncilla)
  | _ => false

def missingParents := ops.filter (fun op ↦ !parentOperation op)
def missingOutcomeDecode := ops.filter (fun op ↦ !outcomeDecode op)
def shortOutcomeDecode := ops.map (fun (op : SysOp) ↦
  if outcomeDecode op then { op with kind := .decodeSyndrome (.lit 1) } else op)
def missingSplit := ops.filter (fun op ↦ !splitRead op)

theorem canonical_accepted : accepts ops = true :=
  SurgerySystemCertificate.all_emitted_instructions_checked

theorem actual_required_instructions_present :
    (ops.filter parentOperation).isEmpty = false ∧
    (ops.filter outcomeDecode).length = 1 ∧ (ops.filter splitRead).length = 1 := by
  decide +kernel

theorem missing_parents_rejected : accepts missingParents = false := by decide +kernel
theorem missing_outcome_decoder_rejected : accepts missingOutcomeDecode = false := by
  decide +kernel
theorem wrong_outcome_rounds_rejected : accepts shortOutcomeDecode = false := by decide +kernel
theorem missing_split_rejected : accepts missingSplit = false := by decide +kernel

-- Omitting these operations really does make the candidate appear cheaper.
theorem truncated_candidates_are_smaller :
    missingParents.length < ops.length ∧ missingOutcomeDecode.length < ops.length ∧
    missingSplit.length < ops.length := by decide +kernel

#verify_clean current_artifact
#verify_clean canonical_accepted
#verify_clean actual_required_instructions_present
#verify_clean missing_parents_rejected
#verify_clean missing_outcome_decoder_rejected
#verify_clean wrong_outcome_rounds_rejected
#verify_clean missing_split_rejected
#verify_clean truncated_candidates_are_smaller
end FormalRV.Examples.CompilerExport.SurgeryCompletionAudit
