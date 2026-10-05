import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpecPPM.Surface.OutcomeErrorEmission
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

/-! Check only the emitted outcome-budget surface against the shared Lean rule. This does not
claim any outcome theorem or claim agreement of the two compilers' circuit/resource lowering. -/

open FormalRV.QParamPPM FormalRV.QParamSpecPPM

private def getOk {α : Type} (e : Except String α) : IO α :=
  match e with
  | .ok a => pure a
  | .error msg => throw (IO.userError msg)

def main : IO Unit := do
  let mut total := 0
  let mut approximate := 0
  for name in SourceSpecs.corpusUnits do
    let f ← getOk (Parser.parseFile (← FormalRV.ProgramSource.readText (← SourceSpecs.resolveQppm name)))
    let pc ← getOk (SpecParse.pctxOf f)
    for (unit, lines) in f.specs do
      total := total + 1
      let (cleaned, probabilityBudget) ← getOk (OutcomeErrorSurface.read pc lines)
      let (_, bounds) := SpecParse.semanticLines cleaned
      match bounds with
      | [budget] =>
          let expected ← getOk (OutcomeErrorEmission.annotate pc budget cleaned)
          let (expectedClean, expectedBudget) ← getOk (OutcomeErrorSurface.read pc expected)
          if expectedClean != cleaned || Lean.toExpr expectedBudget != Lean.toExpr probabilityBudget then
            throw (IO.userError s!"{name}/{unit}: emitted probability budget differs from Lean rule")
          if probabilityBudget.isSome then approximate := approximate + 1
      | [] =>
          if probabilityBudget.isSome then
            throw (IO.userError s!"{name}/{unit}: unexpected automatic outcome budget on exact row")
      | _ => throw (IO.userError s!"{name}/{unit}: multiple quantum-error budgets")
  IO.println s!"Outcome emission agrees with Lean: {total} spec blocks, {approximate} explicit probability budgets"