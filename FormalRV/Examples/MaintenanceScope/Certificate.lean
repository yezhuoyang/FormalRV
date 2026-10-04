import FormalRV.Compile.System.Physical.SystemDecodeBatchScope
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Actual R2 maintenance output with a caller parameter named rv_maint_decode. The original
parameter controls every round, including decoder tails. Resource certificates use five rounds;
record coverage below is proved for all natural round counts without expanding the loop. -/
namespace FormalRV.Examples.MaintenanceScope.Certificate

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QEC.Parametric
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/MaintenanceScope/rv_maint_decode.sysprog"

def decoder : SysOp := match program.body with
  | .seq _ (.forRange _ _ _ _ (.op op)) => op
  | _ => { kind := .decodeSyndrome (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩ }

def env (n : Nat) : String → Nat := fun name ↦ if name = "rv_maint_decode" then n else 0
def iterationEnv (n i : Nat) := SystemInstrument.bind (env n) "rv_maint_decode_1" i

theorem actual_keys (n i : Nat) : Protocol.recordKeys (iterationEnv n i) decoder.reads =
    SystemSelectors.rangeKeys .syndrome (i * 2 * 2) (DecodeBatching.size n 2 i * 2) := by
  change Protocol.bandKeys (iterationEnv n i) (SystemSelectors.encode .syndrome
    (.mul (.mul (.var "rv_maint_decode_1") (.lit 2)) (.lit 2))
    (.mul (SystemDecodeBatchScope.sizeExpr "rv_maint_decode_1" (.var "rv_maint_decode") 2)
      (.lit 2))) ++ [] = _
  rw [List.append_nil, SystemSelectors.encode_keys]
  simp [nexpr_eval, iterationEnv, env, SystemInstrument.bind, SystemDecodeBatchScope.sizeExpr,
    DecodeBatching.emitted_size]

theorem actual_rounds (n i : Nat) :
    (match decoder.kind with | .decodeSyndrome rounds => rounds.eval (iterationEnv n i) | _ => 0) =
      DecodeBatching.size n 2 i := DecodeBatching.emitted_size n 2 i

theorem actual_start (n i : Nat) :
    i * timing.decoderLatencyNs + decoder.startAt.toNs (iterationEnv n i) =
    i * 2000 + n * 7700 := rfl

theorem original_record_once (n record : Nat) (inside : record < n * 2) : ∃! i,
    i < DecodeBatching.jobs n 2 ∧
      (.syndrome, record) ∈ Protocol.recordKeys (iterationEnv n i) decoder.reads := by
  simp only [actual_keys]
  have h := DecodeBatching.unique_record_batch n 2 2 record (by omega) (by omega) inside
  simpa only [← SystemDecodeBatchScope.record_member .syndrome 0, Nat.zero_add, Nat.add_mul]
    using h

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 5 44500 := by decide +kernel

#verify_clean actual_keys
#verify_clean actual_rounds
#verify_clean actual_start
#verify_clean original_record_once
#verify_clean hand_resources

end FormalRV.Examples.MaintenanceScope.Certificate

namespace FormalRV.Examples.MaintenanceScope.RoundName
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/MaintenanceScope/rv_maint_round.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 5 46000 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.MaintenanceScope.RoundName

namespace FormalRV.Examples.MaintenanceScope.Ordinary
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/MaintenanceScope/ordinary.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 5 44500 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.MaintenanceScope.Ordinary
