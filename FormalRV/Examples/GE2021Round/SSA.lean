import FormalRV.Examples.GE2021Round.Trace
import FormalRV.QParamSpecSys.SSA.StableSSA

namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

sys_order identityCodes := (WholeTraceSSA.identities program.env raw).map WholeTraceSSA.Identity.code

theorem identityCodes_exact :
    (WholeTraceSSA.identities program.env raw).map WholeTraceSSA.Identity.code = identityCodes := by
  rfl

theorem whole_trace_ssa_checked : WholeTraceSSA.check program.env raw = true := by
  exact StableSSA.ofCodes identityCodes identityCodes_exact (by decide +kernel)

def source_ssa := WholeTraceSSA.source_linked materialized whole_trace_ssa_checked
#verify_clean source_ssa
#verify_clean identityCodes_exact
end FormalRV.Examples.GE2021Round.Resource
