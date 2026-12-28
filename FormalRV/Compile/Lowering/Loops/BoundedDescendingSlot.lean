import FormalRV.Compile.Lowering.Loops.BoundedLoopSlot

/-!
# Checked resource slots for descending source indices

This module checks resource slots for decreasing source indices: execution step `i` uses source
index `hi - 1
- i` and resource slot `i`. `generate` produces a `Certificate` relating the cursor before and after
  the body
to the slot `index` and the separate `exit` expression; the exit is separate because natural
subtraction clamps at zero, so substituting the terminal source index cannot represent the exit
slot. `Certificate.position`, `Certificate.at_iteration`, `Certificate.demand`, `Certificate.step`
and `Certificate.finish` give the slot of every iteration, and `Certificate.moved_step` and
`Certificate.moved_finish` their translated forms.
-/

namespace FormalRV.Compile.BoundedDescendingSlot

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)

def index (binder : String) (hi initial pitch : IdxExpr) : IdxExpr :=
  .add initial (.mul (.sub (.sub hi (.lit 1)) (.var binder)) pitch)

def exit (hi initial pitch : IdxExpr) : IdxExpr := .add initial (.mul hi pitch)

structure Certificate (binder : String) (hi initial before after : IdxExpr) where
  increment : IndexIncrement.Certificate before after
  bound : BoundInterval.Certificate binder (.lit 0) hi increment.amount
  upperFree : IndexScope.absent binder hi = true
  initialFree : IndexScope.absent binder initial = true
  layout : SymbolicLoopAffine.normal before =
    SymbolicLoopAffine.normal (index binder hi initial bound.upper)

def generate (binder : String) (hi initial before after : IdxExpr) :
    Option (Certificate binder hi initial before after) := do
  let increment ← IndexIncrement.generate before after
  let bound ← (SymbolicBoundWalk.generate binder (.lit 0) hi increment.amount).map
    SymbolicBoundWalk.foldUpper
  if upperFree : IndexScope.absent binder hi = true then
    if initialFree : IndexScope.absent binder initial = true then
      if layout : SymbolicLoopAffine.normal before =
          SymbolicLoopAffine.normal (index binder hi initial bound.upper) then
        return ⟨increment, bound, upperFree, initialFree, layout⟩
      else none
    else none
  else none

theorem index_eval (env : Environment) (binder : String) (hi initial pitch : IdxExpr)
    (upperFree : IndexScope.absent binder hi = true)
    (initialFree : IndexScope.absent binder initial = true)
    (pitchFree : IndexScope.absent binder pitch = true) (i : Nat)
    (inside : i < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval (index binder hi initial pitch) =
      env.eval initial + i * env.eval pitch := by
  change (bind env binder _).eval initial +
    ((bind env binder _).eval hi - 1 - (bind env binder _).eval (.var binder)) *
      (bind env binder _).eval pitch = _
  rw [LoopBinderContext.eval_free env binder _ initial initialFree,
    LoopBinderContext.eval_free env binder _ hi upperFree,
    LoopBinderContext.eval_free env binder _ pitch pitchFree]
  have boundVar : (bind env binder (env.eval hi - 1 - i)).eval (.var binder) =
      env.eval hi - 1 - i := by
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  rw [boundVar]
  have reverse : env.eval hi - 1 - (env.eval hi - 1 - i) = i := by omega
  rw [reverse]

theorem Certificate.position (certificate : Certificate binder hi initial before after)
    (env : Environment) :
    env.eval before = env.eval (index binder hi initial certificate.bound.upper) := by
  have same := congrArg (fun e ↦ env.eval e) certificate.layout
  simpa only [Environment.eval, SymbolicLoopAffine.normal_eval] using same

theorem Certificate.at_iteration (certificate : Certificate binder hi initial before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval before =
      env.eval initial + i * env.eval certificate.bound.upper := by
  rw [certificate.position]
  exact index_eval env binder hi initial certificate.bound.upper certificate.upperFree
    certificate.initialFree certificate.bound.upper_free i inside

theorem Certificate.demand (certificate : Certificate binder hi initial before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval after ≤
      env.eval initial + (i + 1) * env.eval certificate.bound.upper := by
  have bounded := (certificate.bound.bounds (fun name ↦ (env.vars.lookup name).getD 0)
    env.arrays (env.eval hi - 1 - i) (Nat.zero_le _) (by change _ < env.eval hi; omega)).2
  have amount : (bind env binder (env.eval hi - 1 - i)).eval after =
      (bind env binder (env.eval hi - 1 - i)).eval before +
        (bind env binder (env.eval hi - 1 - i)).eval certificate.increment.amount :=
    certificate.increment.exact _ _
  rw [amount, certificate.at_iteration env i inside, CallBinderSubstitution.bound_eval]
  change _ ≤ env.eval certificate.bound.upper at bounded
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem Certificate.step (certificate : Certificate binder hi initial before after)
    (env : Environment) (i : Nat) (next : i + 1 < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval after ≤
      (bind env binder (env.eval hi - 1 - (i + 1))).eval before := by
  rw [certificate.at_iteration env (i + 1) next]
  exact certificate.demand env i (by omega)

theorem Certificate.finish (certificate : Certificate binder hi initial before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval after ≤
      env.eval (exit hi initial certificate.bound.upper) := by
  exact (certificate.demand env i inside).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i + 1 ≤ env.eval hi)) _)

theorem Certificate.initial {initial : IdxExpr}
    (certificate : Certificate binder hi initial before after)
    (env : Environment) :
    (bind env binder (env.eval hi - 1)).eval before = env.eval initial := by
  rw [certificate.position]
  change (bind env binder _).eval initial +
    ((bind env binder _).eval hi - 1 - (bind env binder _).eval (.var binder)) *
      (bind env binder _).eval certificate.bound.upper = _
  rw [LoopBinderContext.eval_free env binder _ initial certificate.initialFree,
    LoopBinderContext.eval_free env binder _ hi certificate.upperFree]
  simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]

theorem Certificate.moved_step {initial : IdxExpr}
    (certificate : Certificate binder hi initial before after)
    (env : Environment) (offset : IdxExpr) (free : IndexScope.absent binder offset = true)
    (i : Nat) (next : i + 1 < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval offset +
        (bind env binder (env.eval hi - 1 - i)).eval after ≤
      (bind env binder (env.eval hi - 1 - (i + 1))).eval offset +
        (bind env binder (env.eval hi - 1 - (i + 1))).eval before := by
  simp only [LoopBinderContext.eval_free env binder _ offset free]
  exact Nat.add_le_add_left (certificate.step env i next) _

theorem Certificate.moved_finish {initial : IdxExpr}
    (certificate : Certificate binder hi initial before after)
    (env : Environment) (offset : IdxExpr) (free : IndexScope.absent binder offset = true)
    (i : Nat) (inside : i < env.eval hi) :
    (bind env binder (env.eval hi - 1 - i)).eval offset +
        (bind env binder (env.eval hi - 1 - i)).eval after ≤
      env.eval offset + env.eval (exit hi initial certificate.bound.upper) := by
  rw [LoopBinderContext.eval_free env binder _ offset free]
  exact Nat.add_le_add_left (certificate.finish env i inside) _

theorem Certificate.moved_initial {initial : IdxExpr}
    (certificate : Certificate binder hi initial before after)
    (env : Environment) (offset : IdxExpr) (free : IndexScope.absent binder offset = true) :
    (bind env binder (env.eval hi - 1)).eval offset +
        (bind env binder (env.eval hi - 1)).eval before = env.eval offset + env.eval initial := by
  rw [LoopBinderContext.eval_free env binder _ offset free, certificate.initial]

/-- The empty loop reserves nothing, independently of the chosen pitch. -/
theorem exit_zero (env : Environment) (hi initial pitch : IdxExpr) (empty : env.eval hi = 0) :
    env.eval (exit hi initial pitch) = env.eval initial := by
  change env.eval initial + env.eval hi * env.eval pitch = _
  rw [empty, Nat.zero_mul, Nat.add_zero]

/-- A positive pitch makes the clamped terminal binder strictly short of the true exit. -/
theorem clamped_terminal (env : Environment) (binder : String) (hi initial pitch : IdxExpr)
    (upperFree : IndexScope.absent binder hi = true)
    (initialFree : IndexScope.absent binder initial = true)
    (pitchFree : IndexScope.absent binder pitch = true)
    (nonempty : 0 < env.eval hi) (positive : 0 < env.eval pitch) :
    (bind env binder (env.eval hi - 1 - env.eval hi)).eval (index binder hi initial pitch) <
      env.eval (exit hi initial pitch) := by
  have atLast := index_eval env binder hi initial pitch upperFree initialFree pitchFree
    (env.eval hi - 1) (by omega)
  have zero : env.eval hi - 1 - env.eval hi = env.eval hi - 1 - (env.eval hi - 1) := by omega
  rw [zero, atLast]
  change env.eval initial + (env.eval hi - 1) * env.eval pitch <
    env.eval initial + env.eval hi * env.eval pitch
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_right (by omega : env.eval hi - 1 < env.eval hi) positive) _

#verify_clean generate
#verify_clean index_eval
#verify_clean Certificate.position
#verify_clean Certificate.at_iteration
#verify_clean Certificate.demand
#verify_clean Certificate.step
#verify_clean Certificate.finish
#verify_clean Certificate.initial
#verify_clean Certificate.moved_step
#verify_clean Certificate.moved_finish
#verify_clean Certificate.moved_initial
#verify_clean exit_zero
#verify_clean clamped_terminal

end FormalRV.Compile.BoundedDescendingSlot
