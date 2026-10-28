import FormalRV.Shor.VerifiedShor.Windowed.Window2StateEq.Case3StateEqAndCase1Companion
import FormalRV.Shor.VerifiedShor.Windowed.Window2StateEq.Case1PerPositionHelpers
import FormalRV.Shor.VerifiedShor.Windowed.Window2StateEq.Case1StateEquality
import FormalRV.Shor.VerifiedShor.Windowed.Window2StateEq.Case2PerPositionHelpers

/-!
# State equalities of the toy window-2 selected-add gates

This module imports the parts that prove the per-position facts and full state equalities of the
window-size-2 selected-add gates: `Case3StateEqAndCase1Companion` (case-3 state equality and case-1
read value and frame), `Case1PerPositionHelpers`, `Case1StateEquality` (case-1 workspace facts and
state equality) and `Case2StateEquality` (case-2 per-position helpers). All parts share the
namespace `FormalRV.Shor.VerifiedShor.Windowed`, so importers get every declaration from this one
module.
-/
