import FormalRV.QParamSpecPPM.Surface.OutcomeErrorSurface
import FormalRV.QParamSpec.QParam.QParamMeaning

/-!
# Conservative probability-budget emission

This module defines `annotate`, a conservative probability-budget emission. It produces proof
obligations: the eventual certificate must prove the input density norm bound and the readout width
bound.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.OutcomeErrorEmission

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Parser
open FormalRV.QParamSpec.QParamSpec.Meaning

/-- Keep the original outcome conjunction byte-for-byte, adding one shared suffix at its end.
Only basis-writer inputs get an automatic bound. An authored annotation is retained after the
common surface reader validates it. -/
def annotate (pc : PCtx) (quantumBudget : String) (lines : List String) :
    Except String (List String) := do
  let (_, authored) ← OutcomeErrorSurface.read pc lines
  if authored.isSome then return lines
  let joined := logicalLines (specKeywords ++ ["∀", "∃", "verify"]) lines
  let some outcome := joined.find? (fun l ↦ l.trimAscii.toString.startsWith "outcomes")
    | return lines
  if (outcome.trimAscii.toString.drop 8).toString.trimAscii.toString == "none" then return lines
  if (joined.filter (fun l ↦ l.trimAscii.toString.startsWith "outcomes")).length != 1 then
    throw "a probability budget requires exactly one outcomes clause"
  let _ ← parseOutcomes pc ((outcome.trimAscii.toString.drop 8).toString)
  let some pre := joined.find? (fun l ↦ l.trimAscii.toString.startsWith "assumes")
    | throw "approximate outcomes require a basis-writer assumes or an explicit authored `within probability <= E` budget"
  let assertion ← parseAssertion pc ((pre.trimAscii.toString.drop 7).toString)
  let basis := match assertion.ket with
    | .w w => isBasisWriter w
    | _ => false
  if !basis then
    throw "cannot infer normalization of an approximate outcome input; author `within probability <= E` and prove its input-norm bound"
  let _ ← parseExpr pc (quantumBudget.replace "·" "*")
  let mut last : Option Nat := none
  let mut inside := false
  for (line, i) in lines.zipIdx do
    let t := line.trimAscii.toString
    if t.startsWith "outcomes" then inside := true
    else if (specKeywords ++ ["∀", "∃", "verify"]).any (fun k ↦ t.startsWith k) then
      inside := false
    if inside && !t.isEmpty then last := some i
  let some i := last | throw "missing outcomes line"
  return lines.zipIdx.map fun (line, j) ↦
    if i == j then line ++ "  within probability <= (2^(2*dim) * (" ++ quantumBudget ++ "))"
    else line

#guard (annotate {} "n·synthEps[4]"
  ["assumes {{ |u⟩_q[0] ⊗ |0⟩_q[1,dim) }}", "outcomes Pr[ c[0] = 0 ] ≥ 0"]).isOk
#guard !(annotate {} "eps"
  ["assumes {{ |0⟩_q[0] + |1⟩_q[0] }}", "outcomes Pr[ c[0] = 0 ] ≥ 0"]).isOk
#guard (annotate {} "eps" ["outcomes none"]).toOption == some ["outcomes none"]
#guard (annotate {} "eps"
  ["outcomes Pr[ c[0] = 0 ] ≥ 0 within probability <= explicitE"]).isOk

end FormalRV.QParamSpecPPM.OutcomeErrorEmission
