import FormalRV.QParamPPM.Ast

/-!
# Gadget calls of a PPM program with their arguments

This module defines `callArgs`, one fold over `QParamPPMAST` that collects every `.call` together
with its argument list. Its consumers pin the last argument of a call, which by the convention of
`GRAMMAR.md` §9.6 is the callee's record base and must carry the physical base.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang

/-- Every gadget call a program makes, with its arguments. -/
def callArgs : QParamPPMAST → List (String × List GExpr)
  | .call n as _           => [(n, as)]
  | .app a b | .ite _ a b  => callArgs a ++ callArgs b
  | .cond _ b | .condNot _ b | .embed _ b => callArgs b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callArgs b
  | _                      => []

end FormalRV.QParamPPM
