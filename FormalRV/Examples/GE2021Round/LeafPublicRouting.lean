import FormalRV.Examples.GE2021Round.LeafProtocol
import FormalRV.QParamSpecSys.Public.PublicRoutingFromProtocol

/-! The distance-27 leaf establishes all routes inside its own call. Reuse the saved
protocol derivation and order theorem without replaying or sorting its 6,084 instructions. -/
namespace FormalRV.Examples.GE2021Round.LeafPublicRouting
open FormalRV.System.SysProg QParamSpecSys Resource
set_option autoImplicit false

theorem admitted : PublicRoutingContract.Admitted timing program.env
    (LeafInput.leafOps.map CallMemory.Action.primitive) :=
  PublicRoutingFromProtocol.admitted protocol_leaf.run rfl LeafInput.ordered

#verify_clean admitted
end FormalRV.Examples.GE2021Round.LeafPublicRouting
