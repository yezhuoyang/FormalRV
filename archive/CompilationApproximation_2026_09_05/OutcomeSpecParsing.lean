import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpecPPM.ErrorInputs

/-! End-to-end parser regressions for the separate outcome budget. These are runtime syntax
checks; they do not claim a probability theorem from successful parsing. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.OutcomeSpecParsing

open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.SpecParse

private def fixture (outcome : String) : String :=
  "params n, rec\nprogram[q: 2, c: 1]:\n  measure Z q[0] -> c[0]\n\nspec program:\n" ++
  "  requires 0 < dim\n  assumes {{ |0⟩_q[0] }}\n  ensures {{ |0⟩_q[0] }}\n" ++
  outcome ++ "\n" ++ String.intercalate "\n" CompilationChecks.render ++ "\n"

private def exactText := fixture "  outcomes Pr[ c[0] = 0 ] = 1"
private def approximateText := fixture
  "  outcomes Pr[ c[0] = 0 ] = 1 within probability <= (2^dim * eps)"

private def parse (txt : String) := do
  let f ← Parser.parseFile txt
  checkedBlockWithOutcomeOf f "program"

#guard (parse exactText).isOk
#guard (parse approximateText).isOk
#guard match parse approximateText with
  | .ok (_, _, _, some (.mul (.pow (.lit 2) (.var dimName)) (.var epsName))) =>
      dimName == "dim" && epsName == "eps"
  | _ => false
#guard ((parse exactText).toOption.map (fun (_, _, _, e) ↦ e.isNone)) == some true
#guard ((parse approximateText).toOption.map
    (fun (b, de, cs, _) ↦ (Lean.toExpr b, Lean.toExpr de, Lean.toExpr cs))) ==
  ((parse exactText).toOption.map
    (fun (b, de, cs, _) ↦ (Lean.toExpr b, Lean.toExpr de, Lean.toExpr cs)))

#guard (parse (fixture ("  outcomes Pr[ c[0] = 0 ] = 1\n" ++
  "    ∧ Pr[ c[0] = 1 ] ≤ 0 within probability <= eps"))).isOk
#guard !(parse (fixture "  outcomes Pr[ c[0] = 0 ] = 1 within probability <= (")).isOk
#guard !(parse (fixture ("  outcomes Pr[ c[0] = 0 ] = 1 within probability <= eps\n" ++
  "    ∧ Pr[ c[0] = 1 ] = 0 within probability <= eps"))).isOk
#guard !(parse (fixture "  outcomes none within probability <= eps")).isOk
#guard !(parse (fixture "  resource { meas: 1 } within probability <= eps")).isOk

-- A parsed scalar is not an implicitly supplied runtime input. The existing guard rejects it.
example : ¬ ErrorInputs.Supplied ({} : Ctx) (.var "eps") := by decide
example : ¬ ErrorInputs.Supplied ({} : Ctx) (.idx "probEps" (.lit 0)) := by decide
example : ¬ ErrorInputs.Supplied ({} : Ctx) (.app "hiddenError" []) := by decide

-- The extended macro keeps existing files/constant names working and exposes absence explicitly.
qppm_compilation_def primerChecked from "FormalRV/Examples/Primer/primer.qppm" for "rzLadder"
example : primerChecked_outcomeError = none := rfl

-- The generated Shor artifact exposes its actual nonzero-column annotation through the macro.
qppm_compilation_def shorChecked from "FormalRV/Examples/Shor/Shor.qppm" for "program"
example : shorChecked_outcomeError.isSome = true := rfl

end FormalRV.Audit.CompilationApproximation_2026_09_05.OutcomeSpecParsing
