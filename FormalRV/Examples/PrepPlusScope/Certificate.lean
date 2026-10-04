import FormalRV.Compile.System.Physical.SystemPrepPlus
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! The actual compiler output with a source parameter named rv_plus. Its whole-program
resource certificate uses the authored machine. The preparation boundary theorem is universal
in that parameter; the allocation and whole-program resource witness below uses rv_plus = 3. -/
namespace FormalRV.Examples.PrepPlusScope.Certificate

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
open FormalRV.QEC.Parametric
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/PrepPlusScope/rv_plus.sysprog"
artifact_text_def qecText from "FormalRV/Examples/PrepPlusScope/rv_plus.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def sourceBand : FormalRV.QParamQEC.Syntax.Band := match qecSource.body with
  | .seq _ (.seq _ (.stmt (.prepPlus band))) => band
  | _ => ⟨.lit 0, .lit 0⟩

def boundary : SysProg := match program.body with
  | .seq _ (.seq _ (.seq preparation _)) => preparation
  | _ => .skip

def start : IdxExpr := match boundary with
  | .forRange _ _ _ _ (.op instruction) => instruction.startAt.value
  | _ => .lit 0

def env (n : Nat) : String → Nat := fun name ↦ if name = "rv_plus" then n else 0

theorem original_band : sourceBand = ⟨.var "rv_plus", .add (.var "rv_plus") (.lit 2)⟩ := rfl

theorem source_scope : QecScalarScope.checkFile qecSource = true := by decide +kernel

theorem source_linked (n : Nat) : SystemPrepPlus.checkAt ["rv_plus"] (env n)
    sourceBand (.var "rv_plus") start 125 boundary = true := by
  change (true && true && true && decide (2 = n + 2 - n)) = true
  simp

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 5 2250 := by decide +kernel

theorem authored_gate_latency : timing.gate1qNs = 125 := by decide +kernel

/-- The source parameter remains visible in both actual H operands, for every value. -/
theorem quantum_boundary {width : Nat} (arena : SystemEncoder.Block width) (n offset : Nat)
    (calls : Calls (Matrix (Fin (2 ^ (width + 2))) (Fin (2 ^ (width + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls (env n) offset boundary =
      runIndices (fun i ↦ SystemPhysicalInstrument.leaf arena (env n)
        (offset + i * 125) (SystemPrepPlus.hOp (.lit (n + i)) (.lit (start.eval (env n)))))
        [0, 1] := by
  have exactRun := SystemPrepPlus.checked_execution ["rv_plus"] (env n) arena
    sourceBand (.var "rv_plus") start 125 boundary (source_linked n) offset calls
  simpa [original_band, nexpr_eval, env] using exactRun

/-- This boundary always succeeds in the actual physical interpreter when its two allocated
ports are represented by the arena; the execution equation is not certified failure. -/
theorem quantum_success (n offset : Nat)
    (calls : Calls (Matrix (Fin 4) (Fin 4) ℂ)) :
    SystemInstrumentSequence.Succeeds
      (run (SystemPhysicalInstrument.leaf (⟨.anc, n⟩ : SystemEncoder.Block 0))
        calls (env n) offset boundary) := by
  rw [quantum_boundary]
  apply SystemInstrumentSuccess.indices
  intro i member
  have bound : i < 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
  exact SystemPrepPlus.h_succeeds ⟨.anc, n⟩ rfl (env n) ⟨i, bound⟩ _ _

theorem captured_binder_rejected (n : Nat) : SystemPrepPlus.checkAt ["rv_plus"] (env n)
    sourceBand (.var "rv_plus") start 125
      (SystemPrepPlus.lower "rv_plus" ⟨.lit 0, .lit 2⟩ (.var "rv_plus") start 125) = false := by
  rfl

#verify_clean source_text
#verify_clean original_band
#verify_clean source_scope
#verify_clean source_linked
#verify_clean hand_resources
#verify_clean authored_gate_latency
#verify_clean quantum_boundary
#verify_clean quantum_success
#verify_clean captured_binder_rejected

end FormalRV.Examples.PrepPlusScope.Certificate

namespace FormalRV.Examples.PrepPlusScope.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/PrepPlusScope/fast.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 5 1140 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.PrepPlusScope.Fast

namespace FormalRV.Examples.PrepPlusScope.Slow
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/PrepPlusScope/slow.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 5 3620 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.PrepPlusScope.Slow
