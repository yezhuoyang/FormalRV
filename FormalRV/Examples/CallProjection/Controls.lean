import FormalRV.Compile.Admission.QecCallProjection
import FormalRV.Examples.CallProjection.Parallel
import FormalRV.Examples.CallProjection.Serial
import FormalRV.Examples.CallProjection.Nested

namespace FormalRV.Examples.CallProjection.Controls
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def signature : List Formal :=
  [.fam "FiveQubit" (.lit 1) "LogicData", .idx "x",
    .fam "FiveQubit" (.lit 0) "LogicalAncilla", .idx "y", .idx "rv_synbase"]

def actuals : List IdxExpr :=
  [.var "LogicData", .var "y", .var "LogicalAncilla", .var "x", .lit 77]

def bindings := [("x", IdxExpr.var "y"), ("y", IdxExpr.var "x"), ("rv_synbase", IdxExpr.lit 77)]

theorem complete_positional_projection : QecCallProjection.project signature actuals =
    some bindings := by decide +kernel

theorem syndrome_position_after_erasure : QecCallProjection.scalarPosition signature "rv_synbase" =
    some 2 := by decide +kernel

theorem no_truncated_arity :
    QecCallProjection.project signature actuals.dropLast = none ∧
    QecCallProjection.project signature (actuals ++ [.lit 0]) = none := by decide +kernel

theorem family_is_not_a_scalar : QecCallProjection.project signature
    ([.lit 0] ++ actuals.tail) = none := by decide +kernel

def caller : TranslationValidation.Environment := { vars := [("x", 9), ("y", 2)] }

theorem simultaneous_arguments :
    (CallSubstitution.bind caller bindings).eval (.add (.mul (.lit 3) (.var "x")) (.var "y")) =
      15 := by decide +kernel

/-- This holds for every caller and every index expression, including arrays and table maxima. -/
theorem arbitrary_expression_transport (env : TranslationValidation.Environment)
    (expression : IdxExpr) :
    env.eval (CallSubstitution.index bindings expression) =
      (QecCallProjection.sourceEnvironment env signature actuals).eval expression :=
  QecCallProjection.substitution_correct env expression complete_positional_projection

#verify_clean complete_positional_projection
#verify_clean syndrome_position_after_erasure
#verify_clean no_truncated_arity
#verify_clean family_is_not_a_scalar
#verify_clean simultaneous_arguments
#verify_clean arbitrary_expression_transport
end FormalRV.Examples.CallProjection.Controls
