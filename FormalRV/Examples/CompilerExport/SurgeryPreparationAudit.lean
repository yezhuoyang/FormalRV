import FormalRV.Compile.SystemSurgery
import FormalRV.Examples.CompilerExport.SurgerySource
import FormalRV.Examples.CompilerExport.SurgeryResourceCertificate

/-! Preparation obligations of the already verified surgery protocol. The actual emitted
Steane fixture is retained; deleting or doubling its helper preparation is not admitted as
that protocol. No claim is made that every alternative circuit has different quantum semantics. -/

namespace FormalRV.Examples.CompilerExport.SurgeryPreparationAudit

open FormalRV.System.SysProg FormalRV.Compile.SystemSurgery

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev ops := SurgeryResourceCertificate.certificate.ops
abbrev env := SurgeryResourceCertificate.emitted.env

sys_def current from "compiler/examples/checked_surgery.sysprog"

theorem current_artifact : current = SurgeryResourceCertificate.emitted := by rfl

def accepts (instructions : List SysOp) : Bool :=
  (decode env SurgerySource.sourceCode.d SurgerySource.sourceCode.stabs.length instructions).isSome

def helperPreparation (op : SysOp) : Bool :=
  tokenOf env op == some (.h (.anc, 0))

def missing : List SysOp := ops.filter (fun op ↦ !helperPreparation op)
def repeated : List SysOp := ops.flatMap (fun op ↦ if helperPreparation op then [op, op] else [op])

theorem actual_preparation_present :
    (ops.filter helperPreparation).length = 1 ∧ accepts ops = true := by
  decide +kernel

theorem missing_preparation_refused : accepts missing = false := by decide +kernel

theorem repeated_preparation_refused : accepts repeated = false := by decide +kernel

/-- Reuse the exact-spine theorem: every admitted circuit retains reset and helper preparation. -/
theorem accepted_preparation {environment : String → Nat} {rounds checks : Nat}
    {instructions : List SysOp} {parsed : View}
    (accepted : decode environment rounds checks instructions = some parsed) :
    ∃ tokens tail,
      List.Forall₂ (fun op token ↦ tokenOf environment op = some token) instructions tokens ∧
      tokens.filter (fun token ↦ !token.neutral) =
        .reset [parsed.surgery] :: .h parsed.surgery :: .reset parsed.allocatedChecks :: tail := by
  obtain ⟨tokens, read, exact⟩ := decode_exact_spine accepted
  refine ⟨tokens, parsed.tokens.drop 3, read, ?_⟩
  rw [exact]
  rfl

#verify_clean actual_preparation_present
#verify_clean current_artifact
#verify_clean missing_preparation_refused
#verify_clean repeated_preparation_refused
#verify_clean accepted_preparation

end FormalRV.Examples.CompilerExport.SurgeryPreparationAudit
