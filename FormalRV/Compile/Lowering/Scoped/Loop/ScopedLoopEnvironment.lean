import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopIterations

/-!
# Loop-binder hygiene for every iteration

This module checks loop-binder hygiene once (`check`, with `namesFree` and `boundFree`) and derives
administrative-name freshness and lexical range validity at every executing iteration (`names`, `outer`,
`iteration`). Outer bounds must be independent of the binder; the new bound is established by the iteration
index itself.
-/

namespace FormalRV.Compile.ScopedLoopEnvironment

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)
open SymbolicSelectorRange (Bound Holds)

def namesFree (binder : String) : Bool :=
  binder.toList.take 4 != ['r', 'v', '_', 'g'] &&
    binder.toList.take 4 != ['r', 'v', '_', 'e']

def boundFree (binder : String) (bound : Bound) : Bool :=
  IndexScope.absent binder (.var bound.name) && IndexScope.absent binder bound.lower &&
    IndexScope.absent binder bound.upper

def check (binder : String) (hi : IdxExpr) (scope : List Bound) : Bool :=
  namesFree binder && IndexScope.absent binder hi && scope.all (boundFree binder)

theorem names (env : Environment) (binder : String) (value : Nat)
    (checked : namesFree binder = true) (fresh : ChoiceSpine.Fresh env) :
    ChoiceSpine.Fresh (bind env binder value) := by
  obtain ⟨yesFree, noFree⟩ := Bool.and_eq_true_iff.mp checked
  intro serial
  have yes : ChoiceSpine.yesName serial ≠ binder := by
    intro equal
    rw [← equal] at yesFree
    simp [ChoiceSpine.yesName, String.toList_append] at yesFree
  have no : ChoiceSpine.noName serial ≠ binder := by
    intro equal
    rw [← equal] at noFree
    simp [ChoiceSpine.noName, String.toList_append] at noFree
  simpa [EnvironmentTransport.bind, List.lookup, beq_eq_false_iff_ne.mpr yes,
    beq_eq_false_iff_ne.mpr no] using! fresh serial

theorem outer (env : Environment) (binder : String) (value : Nat) (scope : List Bound)
    (checked : scope.all (boundFree binder) = true) (held : Holds env scope) :
    Holds (bind env binder value) scope := by
  intro bound member
  obtain ⟨⟨nameFree, lowerFree⟩, upperFree⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked bound member) |>.imp_left Bool.and_eq_true_iff.mp
  simpa only [LoopBinderContext.eval_free env binder value _ nameFree,
    LoopBinderContext.eval_free env binder value _ lowerFree,
    LoopBinderContext.eval_free env binder value _ upperFree] using! held bound member

theorem iteration (env : Environment) (binder : String) (lo hi : IdxExpr) (scope : List Bound)
    (checked : check binder hi scope = true) (lowerFree : IndexScope.absent binder lo = true)
    (held : Holds env scope) (fresh : ChoiceSpine.Fresh env)
    (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    Holds (bind env binder (env.eval lo + i)) (⟨binder, lo, hi⟩ :: scope) ∧
      ChoiceSpine.Fresh (bind env binder (env.eval lo + i)) := by
  obtain ⟨⟨nameFree, upperFree⟩, scopeFree⟩ := Bool.and_eq_true_iff.mp checked
    |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨?_, names env binder _ nameFree fresh⟩
  intro bound member
  rcases List.mem_cons.mp member with equal | member
  · subst bound
    rw [LoopBinderContext.eval_free env binder _ lo lowerFree,
      LoopBinderContext.eval_free env binder _ hi upperFree]
    have index : (bind env binder (env.eval lo + i)).eval (.var binder) = env.eval lo + i := by
      simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
    rw [index]
    omega
  · exact outer env binder _ scope scopeFree held bound member

#verify_clean names
#verify_clean outer
#verify_clean iteration

end FormalRV.Compile.ScopedLoopEnvironment
