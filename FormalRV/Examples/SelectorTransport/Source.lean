import FormalRV.QParamQEC.Syntax

namespace FormalRV.Examples.SelectorTransport

-- Exact QEC body passed to Rules2.compile by compiler/test/selector_bands.ml.
def source : FormalRV.QParamQEC.Syntax.Prog :=
  (.guard [
    (.bits .cRec { lo := (.lit 0), hi := (.var "n") } 0),
    (.bits .cRec { lo := (.var "base"), hi := (.add (.var "base") (.var "count")) } 0)
  ] (.stmt (.frame [
      { lfam := "LogicData",
        patch := (.lit 0),
        logical := (.lit 0),
        lkind := .x,
        boundDepth := 0 }
  ])))

end FormalRV.Examples.SelectorTransport
