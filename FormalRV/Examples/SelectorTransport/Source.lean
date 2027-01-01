import FormalRV.QParamQEC.Syntax

/-!
# QEC body of the selector-transport example

This module holds, as data, the exact QEC body `source` passed to `Rules2.compile` by
`compiler/test/export/selector_bands.ml`: a guard over the record bands `c[0,n)` and `c[base,base+count)`. The
source AST/text association remains an exporter trust boundary.
-/

namespace FormalRV.Examples.SelectorTransport

-- Exact QEC body passed to Rules2.compile by compiler/test/export/selector_bands.ml.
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
