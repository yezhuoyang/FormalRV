import FormalRV.Compile.Lowering.Calls.PublicCall

namespace FormalRV.Examples.PublicCalls

open FormalRV.QEC.Parametric (IdxExpr)

-- Actual compiler input/output arguments before installing callee formals.
def arguments : List (String × List String × List IdxExpr × List IdxExpr) := [
  ("child", ["rv_recbase", "width", "rv_pabase", "rv_synbase"],
   [
    (.var "i"),
    (.var "rv_pabase"),
    (.var "j"),
    (.var "k")
   ],
   [
    (.add (.var "rv_recbase") (.var "i")),
    (.var "rv_pabase"),
    (.add (.var "rv_pabase") (.var "j")),
    (.add (.var "rv_synbase") (.var "k"))
   ]),
  ("probe", ["rv_synbase", "unused", "rv_pabase"],
   [
    (.mul (.var "i") (.lit 2)),
    (.lit 99),
    (.mul (.var "i") (.lit 2))
   ],
   [
    (.add (.var "rv_synbase") (.mul (.var "i") (.lit 2))),
    (.lit 99),
    (.add (.var "rv_pabase") (.mul (.var "i") (.lit 2)))
   ]),
  ("surfaceRound", ["dbase", "abase", "cbase"],
   [
    (.var "d"),
    (.var "a"),
    (.var "c")
   ],
   [
    (.var "d"),
    (.add (.var "rv_pabase") (.var "a")),
    (.add (.var "rv_synbase") (.var "c"))
   ]),
  ("surfaceRoundLogicalAncilla", ["dbase", "abase", "cbase"],
   [
    (.var "d"),
    (.var "a"),
    (.var "c")
   ],
   [
    (.add (.var "rv_pabase") (.var "d")),
    (.add (.var "rv_pabase") (.var "a")),
    (.add (.var "rv_synbase") (.var "c"))
   ])]

end FormalRV.Examples.PublicCalls
