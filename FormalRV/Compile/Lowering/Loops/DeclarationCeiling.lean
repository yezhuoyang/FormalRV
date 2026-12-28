import FormalRV.Compile.Lowering.Resources.SymbolicBoundWalk
import FormalRV.Compile.Lowering.Records.CallSubstitution

/-!
# Lexical loop declaration ceilings

This module computes lexical loop declaration ceilings with the certified symbolic interval walk: `generate`
renames the loop binder to a temporary name (`rename`, `rename_eval`), which separates body occurrences from
an equally named outer parameter in the endpoints. `sound` and `covers_local` prove that acceptance bounds the
expression at every iteration; no last-trip monotonicity assumption is used.
-/

namespace FormalRV.Compile.DeclarationCeiling

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open IndexScope

/-- The compiler's simultaneous, raw substitution at this boundary. -/
def rename (binder temporary : String) (expression : IdxExpr) : IdxExpr :=
  CallSubstitution.raw [(binder, .var temporary)] expression

theorem rename_eval (binder temporary : String) (expression : IdxExpr)
    (fresh : absent temporary expression = true) (env : String → Nat)
    (arrays : FormalRV.Core.Symbolic.ArrEnv) (i : Nat) :
    (rename binder temporary expression).eval (Symbolic.Env.update env temporary i) arrays =
      expression.eval (Symbolic.Env.update env binder i) arrays := by
  unfold rename
  induction expression with
  | var name =>
    by_cases same : name = binder
    · subst name
      simp [CallSubstitution.raw, List.lookup, nexpr_eval, Symbolic.Env.update]
    · have distinct : name ≠ temporary := by simpa [absent] using! fresh
      have different : (name == binder) = false := beq_eq_false_iff_ne.mpr same
      simp [CallSubstitution.raw, List.lookup, nexpr_eval, Symbolic.Env.update, different,
        same, distinct]
  | _ => simp_all [CallSubstitution.raw, absent, nexpr_eval]

def generate (binder temporary : String) (lo hi expression : IdxExpr) : Option IdxExpr :=
  if absent binder expression then some expression
  else if temporary != binder && absent temporary lo && absent temporary hi &&
      absent temporary expression then
    SymbolicBoundWalk.boundOver temporary lo hi (rename binder temporary expression)
  else none

/-- A successfully generated declaration bounds the body at every reached lexical iteration. -/
theorem sound (binder temporary : String) (lo hi expression upper : IdxExpr)
    (accepted : generate binder temporary lo hi expression = some upper)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i : Nat)
    (lower : lo.eval env arrays ≤ i) (higher : i < hi.eval env arrays) :
    expression.eval (Symbolic.Env.update env binder i) arrays ≤ upper.eval env arrays := by
  unfold generate at accepted
  split at accepted
  · rename_i free
    cases Option.some.inj accepted
    exact le_of_eq (independent binder expression free env arrays i)
  · split at accepted
    · rename_i fresh
      have free : absent temporary expression = true := by
        simp only [Bool.and_eq_true] at fresh
        exact fresh.2
      have bound := (SymbolicBoundWalk.sound temporary lo hi _ upper accepted).2
        env arrays i lower higher
      rwa [rename_eval binder temporary expression free env arrays i] at bound
    · contradiction

/-- A local body declaration composes into its enclosing declaration without reopening the body. -/
theorem covers_local (accepted : generate binder temporary lo hi expression = some upper)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i index : Nat)
    (lower : lo.eval env arrays ≤ i) (higher : i < hi.eval env arrays)
    (localBound : index < expression.eval (Symbolic.Env.update env binder i) arrays) :
    index < upper.eval env arrays :=
  lt_of_lt_of_le localBound (sound binder temporary lo hi expression upper accepted
    env arrays i lower higher)

#verify_clean rename_eval
#verify_clean sound
#verify_clean covers_local

end FormalRV.Compile.DeclarationCeiling
