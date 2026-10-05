import FormalRV.QParamQEC.Syntax
namespace FormalRV.Examples.FrameExecution.conditional_fast
def source : FormalRV.QParamQEC.Syntax.Prog :=
(.stmt (.condFrame [(.bits .cRec { lo := (.lit 0), hi := (.var "n") } 0), (.bits .cRec { lo := (.lit 1), hi := (.lit 2) } 0)] [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .x, boundDepth := 0 }]))
end FormalRV.Examples.FrameExecution.conditional_fast
