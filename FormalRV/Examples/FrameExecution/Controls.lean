import FormalRV.Examples.FrameExecution.Certificates
import FormalRV.Examples.FrameExecution.conditional_slow_source
import FormalRV.Compile.System.Physical.SystemGuardAssembly

/-! The compiler's conditional-frame fallback retains the original groups and reuses the
existing guard-transfer admission. These are boundary/path resource certificates; the four
unconditional whole-program quantum executions are in Certificates. -/
namespace FormalRV.Examples.FrameExecution.Controls
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace SlowTaken
sys_certify_scheduled_resources from
  "FormalRV/Examples/FrameExecution/conditional_slow_taken.sysprog"
end SlowTaken
namespace SlowSkipped
sys_certify_scheduled_resources from
  "FormalRV/Examples/FrameExecution/conditional_slow_skipped.sysprog"
end SlowSkipped
namespace FastTaken
sys_certify_scheduled_resources from
  "FormalRV/Examples/FrameExecution/conditional_fast_taken.sysprog"
end FastTaken
namespace FastSkipped
sys_certify_scheduled_resources from
  "FormalRV/Examples/FrameExecution/conditional_fast_skipped.sysprog"
end FastSkipped

sys_def slow from "FormalRV/Examples/FrameExecution/conditional_slow.sysprog"
sys_def fast from "FormalRV/Examples/FrameExecution/conditional_fast.sysprog"

def env (n : Nat) : Environment := fun name ↦ if name = "n" then n else 0
def boundary : SysProg → SysProg
  | .seq _ (.seq _ (.seq _ rest)) => rest
  | _ => .skip
def selectors : List SystemSelectors.Selector := match conditional_slow.source with
  | .stmt (.condFrame groups _) => groups
  | _ => []

theorem inferred_all_tested_payloads :
    (List.range 3).all (fun n ↦
      (SystemGuardAssembly.assemble SlowTaken.timing (env n) 0 none selectors
        (boundary slow.body)).isSome &&
      (SystemGuardAssembly.assemble FastTaken.timing (env n) 0 none selectors
        (boundary fast.body)).isSome) = true := by decide +kernel

theorem hand_paths :
    TextResourceAudit.ScheduledMatches SlowTaken.certificate 7 7500 ∧
    TextResourceAudit.ScheduledMatches SlowSkipped.certificate 7 5500 ∧
    TextResourceAudit.ScheduledMatches FastTaken.certificate 7 4500 ∧
    TextResourceAudit.ScheduledMatches FastSkipped.certificate 7 4000 := by decide +kernel

theorem fast_transfer_capacity :
    MachineContract.check FastTaken.timing FastTaken.program.env
      {FastTaken.supply with classicalBitsPerUs := 5} 7 FastTaken.ops = false := by decide +kernel

def original := steane_x.receipt.operation
def duplicateReads : List RecordBand := [⟨.lit 0, .lit 1, .c⟩, ⟨.lit 1, .lit 1, .c⟩]

theorem malformed_frames_refused :
    (SystemFrameExecution.read 7 0 (env 2) {original with reads := duplicateReads}).isNone ∧
    (SystemFrameExecution.read 7 0 (env 2)
      {original with qubits := original.qubits.map (fun site ↦ {site with pauli := none})}).isNone ∧
    (SystemFrameExecution.read 7 0 (env 2)
      {original with work := [⟨.anc, .lit 0, none, none⟩]}).isNone ∧
    (SystemFrameExecution.read 7 0 (env 2)
      {original with writes := [⟨.lit 0, .lit 0, .c⟩]}).isNone := by decide +kernel

theorem source_signs_are_present :
    steane_y.receipt.expected.phase = .minus ∧
    negative_x.receipt.expected.phase = .minus ∧ five_y.receipt.expected.phase = .plus :=
  by decide +kernel

#verify_clean inferred_all_tested_payloads
#verify_clean hand_paths
#verify_clean fast_transfer_capacity
#verify_clean malformed_frames_refused
#verify_clean source_signs_are_present

end FormalRV.Examples.FrameExecution.Controls
