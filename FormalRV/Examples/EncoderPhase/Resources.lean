import FormalRV.Examples.EncoderPhase.Correctness
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.EncoderPhase
open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Baseline
sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/baseline.sysprog"
end Baseline
namespace SlowRoute
sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/slow_route.sysprog"
end SlowRoute
namespace SlowDecode
sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/slow_decode.sysprog"
end SlowDecode
namespace SlowPrepare
sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/slow_prepare.sysprog"
end SlowPrepare

def code : CodeBlock :=
  ⟨"PhasePair", 2, 1, 1, [.uniform .z [0, 1]], [.uniform .x [0, 1]], [.uniform .z [0]], []⟩

def source : File := {
  params := [], witness := [], codes := [code], mergedDecls := [], gadgets := []
  progFormals := [.fam "PhasePair" (.lit 0) "LogicData",
    .fam "PhasePair" (.lit 1) "LogicalAncilla"]
  progQ := some (.lit 0), progC := some (.lit 0), progAnc := some (.lit 0)
  body := .seq (.stmt (.alloc .logical ⟨.lit 0, .lit 1⟩))
    (.stmt (.prepState .yPlus ⟨.lit 0, .lit 1⟩))
  ftotals := ⟨.lit 0, .lit 0, .lit 1⟩ }

artifact_text_def qecText from "FormalRV/Examples/EncoderPhase/baseline.qec"

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem declared_code_checked : CodeInterpretation.checkCode code = true := by decide +kernel

/-- Recognize only the concrete two-wire preparation instructions, retaining operand order. -/
def recognize (op : SysOp) : Option SignedEncoderWord.Step :=
  let keys := Lifetimes.keysOf (fun _ ↦ 0) 1 op.qubits
  match op.kind, keys with
  | .gate1q 0, [(.anc, 0)] => some (.control .h)
  | .gate1q 1, [(.anc, 0)] => some (.control .s)
  | .gate2q 0, [(.anc, 0), (.anc, 1)] => some .cnot
  | _, _ => none

def encoderPrefix (ops : List SysOp) := (ops.take 6).filterMap recognize

theorem actual_encoder_word : encoderPrefix Baseline.ops = gates ∧
    encoderPrefix SlowRoute.ops = gates ∧ encoderPrefix SlowDecode.ops = gates ∧
    encoderPrefix SlowPrepare.ops = gates := by decide +kernel

theorem prefix_has_no_hidden_gates : (Baseline.ops.take 6).map SysOp.kind =
    [.requestAncilla (.lit 2), .requestAncilla (.lit 1), .gate1q 0, .gate1q 1,
      .route, .gate2q 0] := by decide +kernel

theorem declared_output_rows : CodeInterpretation.selectedLogical code .y 0 =
      some ⟨.plus, [.Y, .X]⟩ ∧ CodeInterpretation.denseOper 2 (code.stabs.get ⟨0, by decide⟩) =
      ⟨.plus, [.Z, .Z]⟩ := by decide +kernel

theorem compiled_preparation_normalized :
    let v := SystemControlled.chronologicalProduct
      ((encoderPrefix Baseline.ops).map SignedEncoderWord.matrix) *ᵥ zero
    star v ⬝ᵥ v = 1 := by
  rw [actual_encoder_word.1]
  exact prepared_normalized

theorem compiled_preparation_rows :
    let v := SystemControlled.chronologicalProduct
      ((encoderPrefix Baseline.ops).map SignedEncoderWord.matrix) *ᵥ zero
    SignedEncoderWord.observable (.plus, .Y, .X) *ᵥ v = v ∧
      SignedEncoderWord.observable (.plus, .Z, .Z) *ᵥ v = v := by
  rw [actual_encoder_word.1]
  exact prepared_rows

theorem baseline_exact : TextResourceAudit.ScheduledMatches Baseline.certificate 3 3100 := by
  decide +kernel
theorem routing_sensitive : TextResourceAudit.ScheduledMatches SlowRoute.certificate 3 4100 := by
  decide +kernel
theorem decoding_sensitive : TextResourceAudit.ScheduledMatches SlowDecode.certificate 3 3800 := by
  decide +kernel
theorem preparation_sensitive :
    TextResourceAudit.ScheduledMatches SlowPrepare.certificate 3 3200 := by decide +kernel

#verify_clean source_text
#verify_clean declared_code_checked
#verify_clean actual_encoder_word
#verify_clean prefix_has_no_hidden_gates
#verify_clean declared_output_rows
#verify_clean compiled_preparation_normalized
#verify_clean compiled_preparation_rows
#verify_clean baseline_exact
#verify_clean routing_sensitive
#verify_clean decoding_sensitive
#verify_clean preparation_sensitive

end FormalRV.Examples.EncoderPhase
