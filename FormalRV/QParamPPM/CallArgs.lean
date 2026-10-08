/-
  FormalRV.QParamPPM.CallArgs
  ───────────────────────────
  **THE GADGET CALLS A PPM PROGRAM MAKES, WITH THEIR ARGUMENTS.**

  One fold over `QParamPPMAST`, collecting every `.call` with the argument list it was given.

  ⚠ THIS IS A FACT ABOUT THE LANGUAGE, NOT ABOUT ANY EXAMPLE.  It lived in a cross-example sweep
  file next to two theorems that used it; both of those are now per-example, and the fold is here
  because `QParamPPM` is where things true of every PPM program belong.

  Its consumers pin a call's LAST argument, which by the `GRAMMAR.md` §9.6 convention is the
  callee's record base — the argument that must carry the PHYSICAL base and not the surface `0`.
-/

import FormalRV.QParamPPM.Ast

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
