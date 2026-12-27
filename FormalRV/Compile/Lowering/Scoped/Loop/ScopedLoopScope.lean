import FormalRV.Compile.Lowering.Records.SymbolicSelectorRange
import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext

/-!
# Lexical reader scopes from retained loop bounds

This module constructs lexical reader scopes from retained loop bounds (`bodyScope`, `enter`, `Receipt`).
Rebinding a name drops older constraints whose meaning would change (`keep`, `retained`), and self-dependent
bounds are conservatively refused, since their pre-entry values cannot be reused as body expressions after
shadowing. `Receipt.holds` and `Receipt.empty` give the scope's validity.
-/

namespace FormalRV.Compile.ScopedLoopScope

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open SymbolicSelectorRange (Bound Holds)
open EnvironmentTransport (bind)

def keep (binder : String) (bound : Bound) : Bool :=
  bound.name != binder && IndexScope.absent binder bound.lower &&
    IndexScope.absent binder bound.upper

def bodyScope (scope : List Bound) (binder : String) (lo hi : IdxExpr) : List Bound :=
  ⟨binder, lo, hi⟩ :: scope.filter (keep binder)

structure Receipt (scope : List Bound) (binder : String) (lo hi : IdxExpr) : Type where
  lowerFree : IndexScope.absent binder lo = true
  upperFree : IndexScope.absent binder hi = true

def enter (scope : List Bound) (binder : String) (lo hi : IdxExpr) :
    Option (Receipt scope binder lo hi) :=
  if lower : IndexScope.absent binder lo = true then
    if upper : IndexScope.absent binder hi = true then some ⟨lower, upper⟩ else none
  else none

theorem retained (env : Environment) (scope : List Bound) (binder : String) (value : Nat)
    (valid : Holds env scope) : Holds (bind env binder value) (scope.filter (keep binder)) := by
  intro bound member
  obtain ⟨member, checked⟩ := List.mem_filter.mp member
  obtain ⟨checked, upper⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨name, lower⟩ := Bool.and_eq_true_iff.mp checked
  have nameFree : IndexScope.absent binder (.var bound.name) = true := name
  simpa only [LoopBinderContext.eval_free env binder value bound.lower lower,
    LoopBinderContext.eval_free env binder value bound.upper upper,
    LoopBinderContext.eval_free env binder value (.var bound.name) nameFree] using!
      valid bound member

theorem Receipt.holds (receipt : Receipt scope binder lo hi) (env : Environment)
    (valid : Holds env scope) (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    Holds (bind env binder (env.eval lo + i)) (bodyScope scope binder lo hi) := by
  intro bound member
  rcases List.mem_cons.mp member with equal | member
  · subst bound
    have lower := LoopBinderContext.eval_free env binder (env.eval lo + i) lo receipt.lowerFree
    have upper := LoopBinderContext.eval_free env binder (env.eval lo + i) hi receipt.upperFree
    change _ ≤ (bind env binder (env.eval lo + i)).eval (.var binder) ∧ _ < _
    rw [lower, upper]
    have nameValue : (bind env binder (env.eval lo + i)).eval (.var binder) = env.eval lo + i := by
      simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
    rw [nameValue]
    omega
  · exact retained env scope binder (env.eval lo + i) valid bound member

theorem Receipt.empty (_receipt : Receipt scope binder lo hi) (env : Environment)
    (empty : env.eval hi ≤ env.eval lo) :
    ¬ ∃ i, i < env.eval hi - env.eval lo ∧
      Holds (bind env binder (env.eval lo + i)) (bodyScope scope binder lo hi) := by
  rintro ⟨i, inside, _⟩
  omega

#verify_clean enter
#verify_clean retained
#verify_clean Receipt.holds
#verify_clean Receipt.empty

end FormalRV.Compile.ScopedLoopScope
