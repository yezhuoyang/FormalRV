import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedStateValue

/-!
# The data columns of the `gModExpIdealLoaded` postcondition

This module states the arithmetic expressions of the `gModExpIdealLoaded` postcondition's two data
columns: `postLow` and `postHigh`, the low and high halves of the source's `geModState`. They do not
stand for a proof of the complete four-sum quantum assertion or of the gadget's spec triple.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedStateSource

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open HoareLoadedStateValue
open ResourceProof (geDefs geModExpReq)

private def stateExpr : SExpr := .app "geModState"
  [.var "numMults", .var "bits", .var "wExp", .var "wMul", .var "x", .var "y",
    .var "e", .var "numWinMul", .var "tSize"]

def postLow : SExpr := .mod stateExpr (.pow (.lit 2) (.var "bits"))
def postHigh : SExpr := .fdiv stateExpr (.pow (.lit 2) (.var "bits"))


end FormalRV.Audit.GidneyEkera2021.HoareLoadedStateSource
