import FormalRV.Examples.GE2021Round.LeafInput
import FormalRV.QParamSpecSys.Decode.ProtocolAssembly

/-! Saved protocol proof of the exact local extraction body. Its pending output records
are deliberately retained; the enclosing decoder is proved separately in Protocol. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.borrowedAssembly.progressFile "compiler/_scratch/resource-review/ge2021-round-protocol.txt"

def protocol_leaf : ProtocolAssembly.Execution timing program.env LeafInput.leafOps
    (Protocol.initial []) := by
  -- Check these projections once, before each fold segment clears its reduction cache.
  change ProtocolAssembly.Execution ⟨40, 80, 700, 400, 1500, 12000, 135000, 40⟩
    (fun _ ↦ 0) LeafInput.leafOps (Protocol.initial [])
  protocol_run_by_parts

#verify_clean protocol_leaf
end FormalRV.Examples.GE2021Round.Resource
