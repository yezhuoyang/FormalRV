import FormalRV.Compile.Lowering.Calls.DeclarationCall

/-!
# Declaration-call extents exported by the compiler

This module holds, as data, the `cases` of the declaration-call example exported by
`compiler/test/export/declaration_calls.ml`: for each call, the exact formal list, the actual arguments, the
emitted callee extents and the inferred caller extents (`Totals`).
-/

namespace FormalRV.Examples.DeclarationCalls

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.System.SysProg (Totals)

-- Exact formal lists, actual arguments, emitted callee extents and inferred caller extents.
def cases : List (List String × List IdxExpr × Totals × Totals) := [
  (["base", "width"],
   [(.var "offset"), (.var "count")],
   { data := (.add (.var "base") (.var "width")),
     ancilla := (.lit 0),
     c := (.lit 0),
     syndrome := (.lit 0) },
   { data := (.add (.var "offset") (.var "count")),
     ancilla := (.lit 0),
     c := (.lit 0),
     syndrome := (.lit 0) }),
  (["rv_pabase", "width", "unused"],
   [(.var "caller_base"), (.var "caller_width"), (.lit 99)],
   { data := (.lit 0),
     ancilla := (.add (.var "rv_pabase") (.var "width")),
     c := (.lit 0),
     syndrome := (.lit 0) },
   { data := (.lit 0),
     ancilla := (.add (.var "caller_base") (.var "caller_width")),
     c := (.lit 0),
     syndrome := (.lit 0) }),
  (["width", "rv_recbase", "rv_synbase", "rv_pabase"],
   [(.lit 3), (.lit 17), (.lit 11), (.lit 7)],
   { data := (.add (.var "width") (.var "global")),
     ancilla := (.add (.var "rv_pabase") (.var "width")),
     c := (.add (.add (.var "rv_synbase") (.var "rv_recbase")) (.var "width")),
     syndrome := (.add (.var "rv_synbase") (.var "width")) },
   { data := (.add (.lit 3) (.var "global")),
     ancilla := (.lit 10),
     c := (.lit 31),
     syndrome := (.lit 14) })]

end FormalRV.Examples.DeclarationCalls
