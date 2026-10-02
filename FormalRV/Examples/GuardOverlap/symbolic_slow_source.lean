import FormalRV.QParamQEC.Syntax
namespace FormalRV.Examples.GuardOverlap.symbolic_slow
def source : FormalRV.QParamQEC.Syntax.Prog :=
(.guard [(.bits .cRec { lo := (.var "b"), hi := (.add (.var "b") (.lit 2)) } 0), (.bits .cRec { lo := (.add (.var "b") (.lit 1)), hi := (.add (.var "b") (.lit 2)) } 0)] (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 3), hi := (.lit 4) })))))
end FormalRV.Examples.GuardOverlap.symbolic_slow
