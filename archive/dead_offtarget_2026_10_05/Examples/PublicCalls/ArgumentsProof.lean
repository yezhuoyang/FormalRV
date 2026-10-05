import FormalRV.Examples.PublicCalls.Arguments

namespace FormalRV.Examples.PublicCalls
open FormalRV.Compile FormalRV.QEC.Parametric

def offset (callee formal : String) : IdxExpr :=
  let intrinsic := callee == "surfaceRound" || callee == "surfaceRoundLogicalAncilla"
  if formal == "rv_pabase" || (intrinsic && formal == "abase") ||
      (callee == "surfaceRoundLogicalAncilla" && formal == "dbase") then .var "rv_pabase"
  else if formal == "rv_synbase" || (intrinsic && formal == "cbase") then .var "rv_synbase"
  else if formal == "rv_recbase" then .var "rv_recbase"
  else .lit 0

theorem exported_arguments (entry : String × List String × List IdxExpr × List IdxExpr)
    (member : entry ∈ arguments) :
    PublicCall.rebase (offset entry.1) entry.2.1 entry.2.2.1 =
      some (entry.2.1.zip entry.2.2.2) := by
  have all : arguments.all (fun e ↦ decide
      (PublicCall.rebase (offset e.1) e.2.1 e.2.2.1 = some (e.2.1.zip e.2.2.2))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all entry member)

/-- Actual OCaml argument exports agree for every caller valuation, including names that also
occur as callee formals. Arguments are never evaluated after partially rebinding those names. -/
theorem all_valuations (entry : String × List String × List IdxExpr × List IdxExpr)
    (member : entry ∈ arguments) (env : TranslationValidation.Environment) (name : String) :
    (CallSubstitution.bind env (entry.2.1.zip entry.2.2.2)).eval (.var name) =
      match (entry.2.1.zip entry.2.2.1).lookup name with
      | some arg => env.eval (offset entry.1 name) + env.eval arg
      | none => env.eval (.var name) :=
  PublicCall.accepted_variable env _ _ _ _ (exported_arguments entry member) name

#verify_clean exported_arguments
#verify_clean all_valuations

end FormalRV.Examples.PublicCalls
