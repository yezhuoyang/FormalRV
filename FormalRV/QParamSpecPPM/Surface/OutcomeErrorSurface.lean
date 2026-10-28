import FormalRV.QParamSpec.QParam.QParamParser

/-!
# An explicit approximation budget for the outcome column

The optional `within probability <= E` suffix belongs to the entire outcomes conjunction.
It is parsed separately from the existing source `Outcomes` syntax. Removing the suffix is
permitted only after its position, uniqueness and expression have been validated. Numerical
meaning and input presence are proof obligations, not parser defaults.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.OutcomeErrorSurface

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Parser

def marker : String := "within probability <="

/-- Preserve every source clause while extracting one validated outcome budget. A suffix may
sit on the outcomes header or a continuation, so multiline source predicates stay unchanged. -/
def read (pc : PCtx) (lines : List String) : Except String (List String × Option SExpr) := do
  let mut out : List String := []
  let mut budget : Option SExpr := none
  let mut inOutcomes := false
  let mut outcomeCount := 0
  for line in lines do
    let t := line.trimAscii.toString
    if t.startsWith "outcomes" then
      inOutcomes := true
      outcomeCount := outcomeCount + 1
    else if (specKeywords ++ ["∀", "∃", "verify"]).any (fun k ↦ t.startsWith k) then
      inOutcomes := false
    if (t.splitOn "within probability").length > 1 then
      if !inOutcomes then throw "probability budget is outside the outcomes clause"
      if budget.isSome then throw "duplicate probability budget for the outcomes conjunction"
      match line.splitOn marker with
      | [before, after] =>
          if after.trimAscii.toString.isEmpty then throw "empty probability budget"
          let e ← parseExpr pc (after.trimAscii.toString.replace "·" "*")
          budget := some e
          out := out ++ [before.trimAsciiEnd.toString]
      | _ => throw "expected one `within probability <= E` suffix"
    else out := out ++ [line]
  if budget.isSome then
    if outcomeCount != 1 then throw "a probability budget requires exactly one outcomes clause"
    let joined := logicalLines (specKeywords ++ ["∀", "∃", "verify"]) out
    let some outcome := joined.find? (fun l ↦ l.trimAscii.toString.startsWith "outcomes")
      | throw "probability budget has no outcomes clause"
    let parsed ← parseOutcomes pc ((outcome.trimAscii.toString.drop 8).toString)
    match parsed with
    | .none => throw "`outcomes none` cannot carry a probability budget"
    | _ => pure ()
  return (out, budget)

-- A conjunction receives one common budget; its original source spelling is preserved.
#guard (read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability <= eps"]).isOk
#guard (read {} ["  outcomes Pr[ c[0] = 0 ] = 1",
    "    ∧ Pr[ c[1] = 1 ] ≥ 0 within probability <= (n·eps)"]).isOk
#guard match read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability <= eps"] with
  | .ok (ls, some (.var name)) => ls == ["  outcomes Pr[ c[0] = 0 ] = 1"] && name == "eps"
  | _ => false
#guard !(read {} ["  ensures {{ |0⟩_q[0] }} within probability <= eps"]).isOk
#guard !(read {} ["  outcomes none within probability <= eps"]).isOk
#guard !(read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability <="]).isOk
#guard !(read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability < eps"]).isOk
#guard !(read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability <= (eps"]).isOk
#guard !(read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability <= eps",
    "    ∧ Pr[ c[1] = 1 ] = 1 within probability <= eps"]).isOk
#guard !(read {} ["  outcomes Pr[ c[0] = 0 ] = 1 within probability <= eps",
    "  outcomes Pr[ c[1] = 1 ] = 1"]).isOk

end FormalRV.QParamSpecPPM.OutcomeErrorSurface
