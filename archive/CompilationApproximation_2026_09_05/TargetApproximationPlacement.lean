import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpecPPM.SpecSyntaxEquality

/-! Strict target-row parser controls. A budget written on an input or resource clause must
never be moved to the postcondition by the semantic-line slicer. These are parser controls,
not semantic certificates for the specimen's default program.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.TargetApproximationPlacement

open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec

private def specimen (lines : List String) : QppmFile :=
  { specs := [("program", CompilationChecks.attach lines)] }

private def exactLines : List String :=
  ["requires 1 ≤ dim", "assumes {{ |0⟩_q[0] }}", "ensures {{ |0⟩_q[0] }}",
   "outcomes none", "resource { meas: 0 }"]

private def approximateLines : List String :=
  ["requires 1 ≤ dim", "assumes {{ |0⟩_q[0] }}",
   "ensures {{ |0⟩_q[0] ∧ c[0] = 0 }} within ||.|| <= 1/16",
   "outcomes Pr[c[0] = 0] = 1 within probability <= 1/8", "resource { meas: 1 }"]

#guard match SpecParse.checkedBlockWithOutcomeOf (specimen exactLines) "program" with
  | .ok (b, _, _, p) => p.isNone && (b.ensures.bind Assertion.err).isNone
  | .error _ => false

#guard match SpecParse.checkedBlockWithOutcomeOf (specimen approximateLines) "program" with
  | .ok (b, _, checks, probability) =>
      decide (b.ensures.bind Assertion.err = some (.div (.lit 1) (.lit 16))) &&
      decide (probability = some (.div (.lit 1) (.lit 8))) &&
      b.ensures.any (fun post ↦ post.creg.length == 1) && CompilationChecks.complete checks
  | .error _ => false

#guard (SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "assumes {{ |0⟩_q[0] }}", "ensures {{ |0⟩_q[0] }}",
   "  within ||.|| <= 1/16", "outcomes none"]) "program").isOk

-- This was accepted by cutting the budget off `assumes` and attaching it to `ensures`.
#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "assumes {{ |0⟩_q[0] }} within ||.|| <= 1/16",
   "ensures {{ |0⟩_q[0] }}", "outcomes none"]) "program").isOk

#guard !(SpecParse.blockOf (specimen
  ["requires 1 ≤ dim", "assumes {{ |0⟩_q[0] }} within ||.|| <= 1/16",
   "ensures {{ |0⟩_q[0] }}", "outcomes none"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim within ||.|| <= 1/16", "ensures {{ |0⟩_q[0] }}",
   "outcomes none"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "ensures {{ |0⟩_q[0] }}", "outcomes none",
   "resource { meas: 0 } within ||.|| <= 1/16"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "ensures {{ |0⟩_q[0] }} within ||.|| <= 1/16",
   "ensures {{ |0⟩_q[0] }} within ||.|| <= 1/8", "outcomes none"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim",
   "ensures {{ |0⟩_q[0] }} within ||.|| <= 1/16 within ||.|| <= 1/8",
   "outcomes none"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "ensures {{ |0⟩_q[0] }} within ||.|| <=",
   "outcomes none"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "ensures {{ |0⟩_q[0] }} within ||.|| < 1/16",
   "outcomes none"]) "program").isOk

#guard !(SpecParse.checkedBlockOf (specimen
  ["requires 1 ≤ dim", "ensures {{ |0⟩_q[0] }} within ||.|| <= (1/16",
   "outcomes none"]) "program").isOk

end FormalRV.Audit.CompilationApproximation_2026_09_05.TargetApproximationPlacement
