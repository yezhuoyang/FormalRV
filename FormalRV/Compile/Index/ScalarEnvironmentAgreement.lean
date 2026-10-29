import FormalRV.Compile.Validation.TranslationValidation
import FormalRV.Compile.Index.IndexScope

/-!
# Scalar environment agreement for resource-summary admission

This module proves the scalar agreement that resource-summary admission needs, without operand execution or
recursive history. `eval_agree` shows that an index free of a list of banned names evaluates equally under two
environments that agree outside those names; `Free` and the structure `Agrees` package that condition for
`TranslationValidation` environments, with `Agrees.index` and `Agrees.prepend`. Its declarations keep the
namespace `OperandEnvironmentAgreement`.
-/

namespace FormalRV.Compile.OperandEnvironmentAgreement

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

theorem eval_agree (e : IdxExpr) (banned : List String) (left right : String → Nat)
    (arrays : FormalRV.Symbolic.ArrEnv) (free : ∀ name ∈ banned, IndexScope.absent name e = true)
    (agree : ∀ name, name ∉ banned → left name = right name) :
    e.eval left arrays = e.eval right arrays := by
  induction e <;> simp_all [nexpr_eval, IndexScope.absent]
  rename_i name
  apply agree
  intro member
  have forbidden := free name member
  simp at forbidden

def Free (names : List String) (e : IdxExpr) : Prop :=
  ∀ name ∈ names, IndexScope.absent name e = true

instance (names : List String) (e : IdxExpr) : Decidable (Free names e) := by
  unfold Free
  infer_instance

structure Agrees (names : List String) (a b : Environment) : Prop where
  metadata : { a with vars := [] } = { b with vars := [] }
  lookup : ∀ name, name ∉ names → a.vars.lookup name = b.vars.lookup name

theorem Agrees.index (same : Agrees names a b) (e : IdxExpr) (free : Free names e) :
    a.eval e = b.eval e := by
  have arrays := congrArg Environment.arrays same.metadata
  change a.arrays = b.arrays at arrays
  unfold Environment.eval
  rw [arrays]
  exact eval_agree e names _ _ b.arrays free
    (fun name ordinary ↦ congrArg (fun value : Option Nat ↦ value.getD 0)
      (same.lookup name ordinary))

theorem Agrees.prepend (same : Agrees names a b) (bindings : List (String × Nat)) :
    Agrees names { a with vars := bindings ++ a.vars }
      { b with vars := bindings ++ b.vars } := by
  refine ⟨same.metadata, ?_⟩
  intro name ordinary
  simp only [List.lookup_append, same.lookup name ordinary]

#verify_clean eval_agree
#verify_clean Agrees.index
#verify_clean Agrees.prepend

end FormalRV.Compile.OperandEnvironmentAgreement
