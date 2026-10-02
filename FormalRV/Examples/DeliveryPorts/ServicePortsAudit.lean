import FormalRV.Compile.ServicePorts
import FormalRV.QParamSpecSys.SharedSource
import FormalRV.QParamSpecSys.HeaderTiming

/-! Concrete failures captured before the shared service-port boundary was installed.
The system parser is the usual trusted input boundary; the facts below use kernel reduction. -/
namespace FormalRV.Examples.DeliveryPorts.ServicePortsAudit

open FormalRV.System.SysProg FormalRV.QParamSpecSys

sys_def_shared reversed from "FormalRV/Examples/DeliveryPorts/DecoderBefore/reversed.sysprog"
sys_def_shared missing from "FormalRV/Examples/DeliveryPorts/DecoderBefore/missing.sysprog"

theorem reversed_decode_disappeared : Lifetimes.flatten reversed.body = some [] := by
  decide +kernel

def missingOps := (Lifetimes.flatten missing.body).get (by decide +kernel)
def timing := (HeaderTiming.read missing.header).get (by decide +kernel)

theorem missing_input_was_emitted : missingOps.length = 1 ∧
    missingOps.all (fun op ↦ op.reads.isEmpty) = true := by decide +kernel

theorem missing_input_refused :
    (Protocol.check timing missing.env [] missing.body).isNone = true := by decide +kernel

/-- The symbolic pre-fix loop executes zero times for every natural parameter. -/
theorem symbolic_reversal_disappears (n : Nat) :
    n < n + 1 ∧ n - (n + 1) = 0 ∧ 1 - (1 - (n - (n + 1))) = 0 := by omega

#verify_clean reversed_decode_disappeared
#verify_clean missing_input_was_emitted
#verify_clean missing_input_refused
#verify_clean symbolic_reversal_disappears

end FormalRV.Examples.DeliveryPorts.ServicePortsAudit
