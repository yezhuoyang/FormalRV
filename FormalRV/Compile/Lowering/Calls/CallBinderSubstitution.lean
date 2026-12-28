import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext

/-!
# Simultaneous call substitution beneath a loop binder

This module defines simultaneous call-argument substitution beneath a loop binder: `under` drops the
shadowed formal bindings from the body substitution, while bounds use the full outer substitution,
and `free` checks that retained replacement expressions are free of the inner binder, so a reader
variable cannot become the producer's iteration value. `scalar`, `commute` and `index_bound` prove
that binding the loop variable commutes with the substitution, and `bound_eval` relates the two
binding forms.
-/

namespace FormalRV.Compile.CallBinderSubstitution

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)

def under (binder : String) (args : List (String × IdxExpr)) : List (String × IdxExpr) :=
  args.filter (fun item ↦ item.1 != binder)

def free (binder : String) (args : List (String × IdxExpr)) : Bool :=
  (under binder args).all (fun item ↦ IndexScope.absent binder item.2)

theorem scalar (env : Environment) (binder : String) (value : Nat)
    (args : List (String × IdxExpr)) (checked : free binder args = true) (name : String) :
    (CallSubstitution.bind (EnvironmentTransport.bind env binder value) (under binder args)).eval
      (.var name) =
      (EnvironmentTransport.bind (CallSubstitution.bind env args) binder value).eval
        (.var name) := by
  induction args with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨key, e⟩ := item
      by_cases shadowed : key = binder
      · subst key
        have tail : free binder rest = true := by simpa [free, under] using checked
        have previous := ih tail
        by_cases here : name = binder
        · subst name
          simpa [under, CallSubstitution.bind, EnvironmentTransport.bind, Environment.eval,
            nexpr_eval, List.lookup] using previous
        · simpa [under, CallSubstitution.bind, EnvironmentTransport.bind, Environment.eval,
            nexpr_eval, List.lookup, beq_eq_false_iff_ne.mpr here] using previous
      · have parts : IndexScope.absent binder e = true ∧ free binder rest = true := by
          simpa [free, under, shadowed] using checked
        have same := LoopBinderContext.eval_free env binder value e parts.1
        have previous := ih parts.2
        by_cases here : name = binder
        · subst name
          simpa [under, shadowed, CallSubstitution.bind, EnvironmentTransport.bind,
            Environment.eval,
            nexpr_eval, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm shadowed)] using previous
        · by_cases first : name = key
          · subst name
            simpa [under, shadowed, CallSubstitution.bind, EnvironmentTransport.bind,
              Environment.eval,
              nexpr_eval, List.lookup, beq_eq_false_iff_ne.mpr shadowed] using same
          · simpa [under, shadowed, CallSubstitution.bind, EnvironmentTransport.bind,
              Environment.eval,
              nexpr_eval, List.lookup, beq_eq_false_iff_ne.mpr shadowed,
              beq_eq_false_iff_ne.mpr here, beq_eq_false_iff_ne.mpr first] using previous

theorem commute (env : Environment) (binder : String) (value : Nat)
    (args : List (String × IdxExpr)) (checked : free binder args = true) :
    EnvironmentTransport.Equivalent
      (CallSubstitution.bind (EnvironmentTransport.bind env binder value) (under binder args))
      (EnvironmentTransport.bind (CallSubstitution.bind env args) binder value) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  funext name
  exact scalar env binder value args checked name

theorem index_bound (env : Environment) (binder : String) (value : Nat)
    (args : List (String × IdxExpr)) (checked : free binder args = true) (e : IdxExpr) :
    (EnvironmentTransport.bind env binder value).eval
      (CallSubstitution.index (under binder args) e) =
      (EnvironmentTransport.bind (CallSubstitution.bind env args) binder value).eval e := by
  rw [CallSubstitution.index_eval]
  exact (commute env binder value args checked).eval e

theorem bound_eval (env : Environment) (binder : String) (value : Nat) (e : IdxExpr) :
    (EnvironmentTransport.bind env binder value).eval e =
      e.eval (Core.Symbolic.Env.update (fun name ↦ (env.vars.lookup name).getD 0) binder value)
        env.arrays := by
  change e.eval _ env.arrays = _
  congr 1
  funext name
  by_cases same : name = binder <;>
    simp [EnvironmentTransport.bind, Core.Symbolic.Env.update, List.lookup, same,
      beq_eq_false_iff_ne.mpr]

#verify_clean scalar
#verify_clean commute
#verify_clean index_bound
#verify_clean bound_eval

end FormalRV.Compile.CallBinderSubstitution
