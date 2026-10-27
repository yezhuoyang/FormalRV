import FormalRV.Examples.CallRecords.Generated
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.QParamSys.FromSys

/-!
# Call-record reservation checks on actual compiler output

This module checks the call-records example against its actual artifacts: `qec_text_checked` binds the
QEC text `Incoming.qec` to the exported `target`, and `declared_window` reads the callee `reader`'s
declared record window. On `Incoming.sysprog`, `actual_split_destination` and `actual_callee_read`
give the record written by the direct operations (`directOps`) and the record read by the callee
`futureRead`; `old_scratch_collides` and `corrected_scratch_separated` show that the old scratch band
`(2, 3)` overlaps the band `(2, 3)` while the corrected band `(3, 4)` is disjoint from it.
-/

namespace FormalRV.Examples.CallRecords
open FormalRV.Compile FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def actualTarget from "FormalRV/Examples/CallRecords/Incoming.qec"
sys_def system from "FormalRV/Examples/CallRecords/Incoming.sysprog"
#sys_roundtrip "FormalRV/Examples/CallRecords/Incoming.sysprog"

theorem qec_text_checked : ArtifactSurface.checkTargetWithoutSummary actualTarget target = true := by
  unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    actualTarget
  simp only [String.toList_ofList]
  decide +kernel

def reader := target.gadgets[0]'(by decide +kernel)

theorem declared_window : reader.gtotals.tBits = .lit 3 ∧
    QecCallRecords.endpoint [] reader.gtotals.tBits = .lit 3 := by decide +kernel

-- These are precisely the operations outside retained loops/calls. The native regression
-- additionally evaluates the loop writes and parameterized-call controls.
def directOps : SysProg → List SysOp
  | .op op => [op]
  | .seq a b => directOps a ++ directOps b
  | _ => []

theorem actual_split_destination :
    (directOps system.body).flatMap (·.writes) = [⟨.lit 3, .lit 3, .c⟩] := by
  decide +kernel

theorem actual_callee_read :
    ((system.gadgets.find? (fun g ↦ g.name == "futureRead")).map
      (fun g ↦ (directOps g.body).flatMap (·.reads))) =
        some [⟨.lit 2, .lit 2, .c⟩] := by decide +kernel

theorem old_scratch_collides : ¬ TranslationValidation.disjoint (2, 3) (2, 3) := by decide

theorem corrected_scratch_separated : TranslationValidation.disjoint (2, 3) (3, 4) := by
  decide

-- Parameterized statement: the actuals are interpreted simultaneously in the caller.
theorem symbolic_call_end (env : TranslationValidation.Environment) (offset count : Nat) :
    env.eval
      (QecCallRecords.endpoint [("n", .lit count), ("rv_recbase", .lit offset)]
        (.add (.var "n") (.lit 1))) = offset + count + 1 := by
  rw [QecCallRecords.endpoint_eval]
  simp [QecCallRecords.base, CallSubstitution.bind, TranslationValidation.Environment.eval,
    nexpr_eval, List.lookup, Nat.add_assoc]

#verify_clean qec_text_checked
#verify_clean declared_window
#verify_clean actual_split_destination
#verify_clean actual_callee_read
#verify_clean old_scratch_collides
#verify_clean corrected_scratch_separated
#verify_clean symbolic_call_end
end FormalRV.Examples.CallRecords
