import FormalRV.Compile.Lowering.Walk.ContextHistory

/-! Outcome access shared by scalar loop-family histories and the body compiler. -/
namespace FormalRV.Compile.LoopBodyLowering

def recordOutcome (history : ContextHistory.History) (site : Nat) : Bool :=
  (history.records[site]?).map Prod.snd |>.getD false

end FormalRV.Compile.LoopBodyLowering
