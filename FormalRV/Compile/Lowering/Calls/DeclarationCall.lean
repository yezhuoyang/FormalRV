import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.System.SysProg

/-!
# Opaque call declaration transport

This module transports an opaque call declaration: the input is the callee's emitted declaration, with all
private frames already explicit, and `instantiate` substitutes the actual arguments into its totals
(`applyBindings`, `extent`). `field_eval` and `instantiated_eval` reuse the proved call-argument semantics,
`covers_local` shows that an index inside a declared extent under the argument bindings lies inside the
instantiated extent, and `arity_and_uniqueness` gives the arity and uniqueness of accepted formals. There is
no positional convention for hidden arguments and no body expansion.
-/

namespace FormalRV.Compile.DeclarationCall

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.System.SysProg (Totals)
open TranslationValidation (Environment)

inductive Field where
  | data | ancilla | record | syndrome
  deriving DecidableEq, Repr

def extent (totals : Totals) : Field → IdxExpr
  | .data => totals.data
  | .ancilla => totals.ancilla
  | .record => totals.c
  | .syndrome => totals.syndrome

def applyBindings (bindings : List (String × IdxExpr)) (totals : Totals) : Totals :=
  { data := CallSubstitution.index bindings totals.data
    ancilla := CallSubstitution.index bindings totals.ancilla
    c := CallSubstitution.index bindings totals.c
    syndrome := CallSubstitution.index bindings totals.syndrome }

def instantiate (formals : List String) (args : List IdxExpr) (totals : Totals) : Option Totals :=
  if formals.length == args.length && decide formals.Nodup then
    some (applyBindings (formals.zip args) totals)
  else none

theorem field_eval (env : Environment) (bindings : List (String × IdxExpr))
    (totals : Totals) (field : Field) :
    env.eval (extent (applyBindings bindings totals) field) =
      (CallSubstitution.bind env bindings).eval (extent totals field) := by
  cases field <;> exact CallSubstitution.index_eval env bindings _

/-- Every extent is evaluated in exactly the same argument environment as the callee body. -/
theorem instantiated_eval (env : Environment) (formals : List String) (args : List IdxExpr)
    (declared actual : Totals) (accepted : instantiate formals args declared = some actual)
    (field : Field) :
    env.eval (extent actual field) =
      (CallSubstitution.bind env (formals.zip args)).eval (extent declared field) := by
  unfold instantiate at accepted
  split at accepted
  · cases Option.some.inj accepted
    exact field_eval env _ declared field
  · contradiction

/-- The caller transports a child's local declaration proof without inspecting its instructions. -/
theorem covers_local (env : Environment) (formals : List String) (args : List IdxExpr)
    (declared actual : Totals) (accepted : instantiate formals args declared = some actual)
    (field : Field) (index : Nat)
    (child : index < (CallSubstitution.bind env (formals.zip args)).eval (extent declared field)) :
    index < env.eval (extent actual field) := by
  rwa [instantiated_eval env formals args declared actual accepted field]

theorem arity_and_uniqueness (formals : List String) (args : List IdxExpr)
    (declared actual : Totals) (accepted : instantiate formals args declared = some actual) :
    formals.length = args.length ∧ formals.Nodup := by
  unfold instantiate at accepted
  split at accepted
  · rename_i valid
    simpa using! valid
  · contradiction

#verify_clean field_eval
#verify_clean instantiated_eval
#verify_clean covers_local
#verify_clean arity_and_uniqueness

end FormalRV.Compile.DeclarationCall
