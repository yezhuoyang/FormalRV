import FormalRV.Compile.Lowering.RecordCompiler.SymbolicCallBody

/-!
# Target declaration check for a constructed call entry

This module checks the actual target declaration against a constructed source entry: `generate` produces a
`Certificate`, and `generate_complete` shows it succeeds whenever a certificate exists. `Certificate.resolves`
proves that successful admission resolves the published calling convention uniformly in the caller environment
and all five bases. Body and code semantics are separate obligations; no body replay is assumed.
-/

namespace FormalRV.Compile.DeclaredCallSignature

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

structure Certificate (targets : List Gadget) (name : String) (params : List String)
    (code family : String) where
  gadget : Gadget
  found : targets.find? (fun g ↦ g.gname == name) = some gadget
  dataWidth : IdxExpr
  logicalWidth : IdxExpr
  shape : gadget.gformals = CallConvention.formals params code family "LogicalAncilla"
    dataWidth logicalWidth

def generate (targets : List Gadget) (name : String) (params : List String)
    (code family : String) : Option (Certificate targets name params code family) := do
  match found : targets.find? (fun g ↦ g.gname == name) with
  | none => none
  | some gadget =>
      match gadget.gformals.reverse with
      | .fam _ logicalWidth _ :: .fam _ dataWidth _ :: _ =>
          if shape : gadget.gformals = CallConvention.formals params code family "LogicalAncilla"
              dataWidth logicalWidth then
            return ⟨gadget, found, dataWidth, logicalWidth, shape⟩
          else none
      | _ => none

variable {code : CodeBlock}

theorem Certificate.resolves (c : Certificate targets name params code family)
    (env : Environment) (declared : env.dataFamily = family) (args : List IdxExpr)
    (bases : CallConvention.Bases) (arity : params.length = args.length) :
    TargetExecution.called targets (CheckedExecution.targetContext env) name
      (CallConvention.actuals args bases family "LogicalAncilla") =
        .ok (CallConvention.enter (CheckedExecution.targetContext env) params args bases,
          c.gadget) := by
  have resolved := CallConvention.resolved targets (CheckedExecution.targetContext env) name
    c.gadget params args bases code c.dataWidth c.logicalWidth c.found
    (by simpa only [CheckedExecution.targetContext, declared] using! c.shape) arity
  simpa only [CheckedExecution.targetContext, declared] using! resolved

theorem generate_complete (c : Certificate targets name params code family) :
    (generate targets name params code family).isSome = true := by
  unfold generate
  split
  · rename_i absent
    rw [c.found] at absent
    contradiction
  · rename_i gadget found
    have equal : gadget = c.gadget := Option.some.inj (found.symm.trans c.found)
    subst gadget
    simp [c.shape, CallConvention.formals, List.reverse_append]

#verify_clean generate
#verify_clean Certificate.resolves
#verify_clean generate_complete

end FormalRV.Compile.DeclaredCallSignature
