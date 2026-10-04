import FormalRV.Compile.Target.TargetCallFrame
import FormalRV.Examples.CompilerExport.CallReturnFixture

/-! The actual retained wrapper call resolves all scalar/base arguments before rebinding.
An arbitrary enclosing frame is then added independently to its four resource namespaces.
This tests call entry, not the full body decoder or source/QEC simulation. -/
namespace FormalRV.CompilerExportTests.GeneratedCallFrames

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open CallReturnFixture (target)

set_option Elab.async false
set_option maxRecDepth 30000

def request : String × List IdxExpr :=
  (target.body.spine.findSome? fun
    | .call name args => some (name, args)
    | _ => none).getD ("", [])

theorem actual_wrapper : request.1 = "wrapper" := by decide +kernel

def context (n : Nat) : TargetExecution.Context := { environment := { vars := [("i", n)] } }

def candidate (n : Nat) := TargetExecution.called target.gadgets (context n) request.1 request.2

theorem accepted (n : Nat) : (candidate n).toOption.isSome = true := rfl

def inside (n : Nat) := (candidate n).toOption.get (accepted n)

theorem resolved (n : Nat) : candidate n = .ok (inside n) := by
  have success := accepted n
  cases result : candidate n with
  | error error => simp [result, Except.toOption] at success
  | ok value => simp [inside, result, Except.toOption]

theorem actual_bases (n : Nat) : (inside n).1.frame = ⟨3, 3, 0, 2⟩ := rfl

theorem actual_scalar (n : Nat) : (inside n).1.environment.eval (.var "a") = n + 1 := rfl

theorem enclosing_frame (n : Nat) (outer : ValidationTraversal.CallFrame) :
    TargetExecution.called target.gadgets (TargetCallFrame.reframe outer (context n))
      request.1 request.2 = .ok (TargetCallFrame.reframe outer (inside n).1, (inside n).2) :=
  TargetCallFrame.resolved _ _ _ _ _ _ (resolved n) outer

theorem wrong_arity_refused (n : Nat) :
    (TargetExecution.called target.gadgets (context n) request.1 request.2.tail).isOk = false :=
  rfl

theorem scalar_family_actual_refused (n : Nat) :
    (TargetExecution.called target.gadgets (context n) request.1
      (request.2.take 7 ++ [.lit 0, .var "LogicalAncilla"])).isOk = false := rfl

#verify_clean actual_wrapper
#verify_clean accepted
#verify_clean resolved
#verify_clean actual_bases
#verify_clean actual_scalar
#verify_clean enclosing_frame
#verify_clean wrong_arity_refused
#verify_clean scalar_family_actual_refused

end FormalRV.CompilerExportTests.GeneratedCallFrames
