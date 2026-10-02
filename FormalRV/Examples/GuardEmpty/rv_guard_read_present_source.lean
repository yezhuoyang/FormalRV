import FormalRV.QParamQEC.Syntax
namespace FormalRV.Examples.GuardEmpty.rv_guard_read_present
def source : FormalRV.QParamQEC.Syntax.Prog :=
(.guard [(.bits .cRec { lo := (.lit 0), hi := (.var "rv_guard_read_present") } 0), (.bits .cRec { lo := (.lit 1), hi := (.lit 2) } 0)] (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 2), hi := (.lit 3) })))))
end FormalRV.Examples.GuardEmpty.rv_guard_read_present
