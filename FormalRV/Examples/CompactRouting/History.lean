import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! The independent hand-calculated history example retains its earlier 29-qubit peak after
releasing all 25 ancillas, then running the two mixed gadget iterations on four data qubits.
-/
namespace FormalRV.Examples.CompactRouting.History
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_service_bounded_resources from "FormalRV/Examples/CompactRouting/history.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 29 4400 := by decide +kernel

#verify_clean observed

end FormalRV.Examples.CompactRouting.History
