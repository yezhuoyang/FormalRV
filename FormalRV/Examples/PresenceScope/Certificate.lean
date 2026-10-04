import FormalRV.Compile.System.Protocol.SystemPresence
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Actual allocation and deferred retirement wrappers from R2. Their generated names
can change independently; the original payload and final-use lifetime remain the same. -/
namespace FormalRV.Examples.PresenceScope.Certificate
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/PresenceScope/rv_alloc_present.sysprog"

def allocation : SysOp := match program.body with
  | .seq (.forRange _ _ _ _ (.op op)) _ => op
  | _ => {kind := .requestAncilla (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}
def retirement : SysOp := match program.body with
  | .seq _ (.seq _ (.forRange _ _ _ _ (.op op))) => op
  | _ => {kind := .releaseAncilla (.lit 0), qubits := [], startAt := ⟨.lit 0, .ns⟩}
def allocationLoop : SysProg := match program.body with | .seq first _ => first | _ => .skip
def env (n : Nat) : String → Nat := fun name ↦ if name = "rv_alloc_present" then n else 0

theorem wrapper_execution {α : Type*} (leaf : Leaf α) (calls : Calls α) (n offset : Nat)
    (state : State α) : run leaf calls (env n) offset allocationLoop state =
      if n = 0 then .ok [state] else
        leaf (SystemInstrument.bind (env n) "rv_alloc_present_1" 0) offset allocation state := by
  exact SystemPresence.execution leaf calls (env n) offset "rv_alloc_present_1"
    (.var "rv_alloc_present") ⟨.lit 1000, .ns⟩ (.op allocation) state

theorem payload_unchanged (n : Nat) :
    (match allocation.kind with
      | .requestAncilla count => count.eval (SystemInstrument.bind (env n) "rv_alloc_present_1" 0)
      | _ => 0) = n := rfl

theorem exact_returned_identities (n : Nat) :
    Lifetimes.allocationKeys (SystemInstrument.bind (env n) "rv_alloc_present_1" 0) allocation =
      Lifetimes.releasedKeys (SystemInstrument.bind (env n) "rv_release_present" 0)
        retirement := rfl

theorem release_after_last_gate (n : Nat) (positive : 0 < n) :
    retirement.startAt.toNs (SystemInstrument.bind (env n) "rv_release_present" 0) =
      1000 + n * 125 := by
  change (1 - (1 - n)) * 1000 + n * 125 = _
  have present : 1 - (1 - n) = 1 := by omega
  simp [present]

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 3 1375 := by decide +kernel

#verify_clean wrapper_execution
#verify_clean payload_unchanged
#verify_clean exact_returned_identities
#verify_clean release_after_last_gate
#verify_clean hand_resources
end FormalRV.Examples.PresenceScope.Certificate

namespace FormalRV.Examples.PresenceScope.ReleaseName
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/PresenceScope/rv_release_present.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 3 1375 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.PresenceScope.ReleaseName
