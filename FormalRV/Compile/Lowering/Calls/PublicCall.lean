import FormalRV.Compile.Lowering.Records.CallSubstitution

/-!
# Scalar argument rebasing for public gadget calls

This module defines checked scalar argument rebasing for public gadget calls (`bindings`, `rebase`): offsets
and original arguments are both evaluated in the caller, before any callee formal is installed.
`variable_eval`, `accepted_shape`, `expression_eval` and `accepted_variable` give the evaluation of the
rebased arguments. This local rule does not prove that a compiler traversal selected the correct offset for
every internal namespace.
-/

namespace FormalRV.Compile.PublicCall
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def bindings (offset : String → IdxExpr) (args : List (String × IdxExpr)) :
    List (String × IdxExpr) :=
  args.map fun (name, arg) ↦ (name, ArtifactSurface.foldIndex (.add (offset name) arg))

def rebase (offset : String → IdxExpr) (formals : List String) (args : List IdxExpr) :
    Option (List (String × IdxExpr)) :=
  if formals.length == args.length && decide formals.Nodup then
    some (bindings offset (formals.zip args))
  else none

theorem variable_eval (env : Environment) (offset : String → IdxExpr)
    (args : List (String × IdxExpr)) (name : String) :
    (CallSubstitution.bind env (bindings offset args)).eval (.var name) =
      match args.lookup name with
      | some arg => env.eval (offset name) + env.eval arg
      | none => env.eval (.var name) := by
  rw [CallSubstitution.variable_eval]
  induction args with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨key, arg⟩ := pair
    by_cases same : key = name
    · subst key
      simp [bindings, List.lookup, Environment.eval,
        ArtifactSurface.foldIndex_correct, nexpr_eval]
    · have different : (name == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simpa [bindings, List.lookup, different] using! ih

theorem accepted_shape (offset : String → IdxExpr) (formals : List String)
    (args : List IdxExpr) (actual : List (String × IdxExpr))
    (accepted : rebase offset formals args = some actual) :
    formals.length = args.length ∧ formals.Nodup ∧
      actual = bindings offset (formals.zip args) := by
  unfold rebase at accepted
  split at accepted
  · rename_i valid
    have pair : formals.length = args.length ∧ formals.Nodup := by simpa using! valid
    exact ⟨pair.1, pair.2, (Option.some.inj accepted).symm⟩
  · contradiction

/-- The caller may reuse this equation for every callee scalar expression, not only addresses. -/
theorem expression_eval (env : Environment) (offset : String → IdxExpr)
    (formals : List String) (args : List IdxExpr) (actual : List (String × IdxExpr))
    (accepted : rebase offset formals args = some actual) (expr : IdxExpr) :
    env.eval (CallSubstitution.index actual expr) =
      (CallSubstitution.bind env (bindings offset (formals.zip args))).eval expr := by
  rw [(accepted_shape offset formals args actual accepted).2.2]
  exact CallSubstitution.index_eval env _ expr

theorem accepted_variable (env : Environment) (offset : String → IdxExpr)
    (formals : List String) (args : List IdxExpr) (actual : List (String × IdxExpr))
    (accepted : rebase offset formals args = some actual) (name : String) :
    (CallSubstitution.bind env actual).eval (.var name) =
      match (formals.zip args).lookup name with
      | some arg => env.eval (offset name) + env.eval arg
      | none => env.eval (.var name) := by
  rw [(accepted_shape offset formals args actual accepted).2.2]
  exact variable_eval env offset _ name

#verify_clean variable_eval
#verify_clean accepted_shape
#verify_clean expression_eval
#verify_clean accepted_variable

end FormalRV.Compile.PublicCall
