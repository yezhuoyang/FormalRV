import FormalRV.QParamQEC.Syntax
namespace FormalRV.Examples.GuardOverlap.literal_fast
def source : FormalRV.QParamQEC.Syntax.Prog :=
(.guard [(.bits .cRec { lo := (.lit 1), hi := (.lit 3) } 0), (.bits .cRec { lo := (.lit 2), hi := (.lit 3) } 0)] (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 3), hi := (.lit 4) })))))
end FormalRV.Examples.GuardOverlap.literal_fast
