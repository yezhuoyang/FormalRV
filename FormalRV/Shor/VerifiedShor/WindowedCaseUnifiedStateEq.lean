import FormalRV.Shor.VerifiedShor.WindowedCaseUnifiedStateEq.Case2GateStateEq
import FormalRV.Shor.VerifiedShor.WindowedCaseUnifiedStateEq.Case1NoOpStateEqTT
import FormalRV.Shor.VerifiedShor.WindowedCaseUnifiedStateEq.Case1NoOpStateEqFT
import FormalRV.Shor.VerifiedShor.WindowedCaseUnifiedStateEq.Case1NoOpStateEqFF

/-!
# Case-2 state equality and case-1 no-op state equalities of the toy window-2 gates

This module imports the parts that prove the case-2 selected-add gate's full state equality
(`Case2GateStateEq`) and the case-1 gate's no-op state equalities on its three non-firing window
inputs (`Case1NoOpStateEqTT`, `Case1NoOpStateEqFT`, `Case1NoOpStateEqFF`), toward a state equality
unified over all inputs. All parts share the namespace `FormalRV.Shor.VerifiedShor.Windowed`, so
importers get every declaration from this one module.
-/
