import FormalRV.Compile.Lowering.Walk.ContextHistory

/-!
# Record outcome access for loop histories

This module defines `recordOutcome`, the outcome of a record site in a context history, shared by scalar
loop-family histories and the body compiler. It lives in the namespace `LoopBodyLowering`.
-/

namespace FormalRV.Compile.LoopBodyLowering

def recordOutcome (history : ContextHistory.History) (site : Nat) : Bool :=
  (history.records[site]?).map Prod.snd |>.getD false

end FormalRV.Compile.LoopBodyLowering
