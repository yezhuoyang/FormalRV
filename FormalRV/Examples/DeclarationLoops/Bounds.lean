import FormalRV.Compile.Lowering.Loops.DeclarationCeiling

namespace FormalRV.Examples.DeclarationLoops

open FormalRV.QEC.Parametric (IdxExpr)

-- Exact loop endpoints, body ceilings and inferred outputs from the OCaml pass.
def cases : List (IdxExpr × IdxExpr × IdxExpr × IdxExpr) := [
  ((.lit 0),
   (.var "n"),
   (.add (.sub (.lit 10) (.var "i")) (.lit 1)),
   (.lit 11)),
  ((.lit 0),
   (.var "n"),
   (.add (.div (.lit 24) (.add (.var "i") (.lit 1))) (.lit 1)),
   (.lit 25)),
  ((.lit 0),
   (.var "n"),
   (.add (.mod (.var "i") (.lit 3)) (.lit 1)),
   (.lit 3)),
  ((.lit 0),
   (.var "n"),
   (.add (.arr "addresses" (.var "i")) (.lit 1)),
   (.add (.tableMax "addresses" (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1))),
  ((.add (.var "i") (.lit 1)),
   (.add (.var "i") (.lit 3)),
   (.add (.sub (.lit 10) (.var "i")) (.lit 1)),
   (.add (.sub (.lit 10) (.add (.var "i") (.lit 1))) (.lit 1)))]

end FormalRV.Examples.DeclarationLoops
