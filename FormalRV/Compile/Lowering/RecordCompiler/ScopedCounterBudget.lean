import FormalRV.Compile.Lowering.RecordCompiler.Counter.CounterResourceSubstitution

/-!
# Resource bounds for emitted counter positions

This module generates bounds for emitted counter positions by checking a source-index substitution:
`generate` produces a `Certificate`, and `Certificate.ordered`, `Certificate.initial`,
`Certificate.finish`, `Certificate.logical_initial`, `Certificate.logical_iteration`,
`Certificate.empty` and `Certificate.growth` give the positions of every iteration and the exit
(`Certificate.exit`). The descending bound walk supplies every numeric inequality, including
symbolic table maxima, and the target program itself is never rewritten by this resource-only check.
-/

namespace FormalRV.Compile.ScopedCounterBudget

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedSequenceRecords (State)
open ScopedResourceWindows (bases position)
open CounterResourceSubstitution (positions)
open EnvironmentTransport (bind)
open LoopPairContext (environment)

structure Certificate (counter binder : String) (hi : IdxExpr)
    (offset : ProgramRelocation.Offsets) (caller before after : State) where
  bound : ScopedDescendingBudget.Certificate binder hi offset caller
    (positions counter binder hi before) (positions counter binder hi after)
  callerFree : CounterResourceSubstitution.free counter caller = true
  different : counter ≠ binder
  upperFree : IndexScope.absent counter hi = true
  offsetFree : ScopedLoopExitState.offsetFree counter offset = true

def generate (counter binder : String) (hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (caller before after : State) :
    Option (Certificate counter binder hi offset caller before after) := do
  let bound ← ScopedDescendingBudget.generate binder hi offset caller
    (positions counter binder hi before) (positions counter binder hi after)
  if callerFree : CounterResourceSubstitution.free counter caller = true then
    if different : counter ≠ binder then
      if upperFree : IndexScope.absent counter hi = true then
        if offsetFree : ScopedLoopExitState.offsetFree counter offset = true then
          return ⟨bound, callerFree, different, upperFree, offsetFree⟩
        else none
      else none
    else none
  else none


def Certificate.exit (c : Certificate counter binder hi offset caller before after) := c.bound.exit

theorem Certificate.ordered (c : Certificate counter binder hi offset caller before after)
    (env : Environment) (i : Nat) (next : i + 1 < env.eval hi) :
    ReservationTraversal.Ordered
      (bases (environment env counter binder i (env.eval hi - 1 - i)) offset (position after))
      (bases (environment env counter binder (i + 1) (env.eval hi - 1 - (i + 1))) offset
        (position before)) := by
  rw [← CounterResourceSubstitution.at_iteration env counter binder hi offset after i
    (by omega) c.bound.physical.upperFree c.different c.offsetFree,
    ← CounterResourceSubstitution.at_iteration env counter binder hi offset before (i + 1)
      next c.bound.physical.upperFree c.different c.offsetFree]
  exact c.bound.ordered env i next

theorem Certificate.initial (c : Certificate counter binder hi offset caller before after)
    (env : Environment) :
    bases (environment env counter binder 0 (env.eval hi - 1)) offset (position before) =
      bases env offset (position caller) := by
  rw [← CounterResourceSubstitution.initial env counter binder hi offset before
    c.bound.physical.upperFree c.different c.offsetFree]
  exact c.bound.initial env

theorem Certificate.finish (c : Certificate counter binder hi offset caller before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi) :
    ReservationTraversal.Ordered
      (bases (environment env counter binder i (env.eval hi - 1 - i)) offset (position after))
      (bases env offset c.exit) := by
  rw [← CounterResourceSubstitution.at_iteration env counter binder hi offset after i
    inside c.bound.physical.upperFree c.different c.offsetFree]
  exact c.bound.finish env i inside

theorem Certificate.logical_initial
    (c : Certificate counter binder hi offset caller before after) (env : Environment) :
    (environment env counter binder 0 (env.eval hi - 1)).eval before.position.bindings.next =
      env.eval caller.position.bindings.next := by
  have same := CounterResourceSubstitution.index env counter binder hi before.position.bindings.next
    (env.eval hi - 1) c.bound.logical.upperFree c.different
  rw [Nat.sub_self] at same
  exact same.symm.trans (c.bound.logical.initial env)

theorem Certificate.logical_iteration
    (c : Certificate counter binder hi offset caller before after) (env : Environment)
    (i : Nat) (inside : i < env.eval hi) :
    (environment env counter binder i (env.eval hi - 1 - i)).eval before.position.bindings.next =
      env.eval caller.position.bindings.next + i * env.eval c.bound.logical.bound.upper := by
  have same := CounterResourceSubstitution.index env counter binder hi before.position.bindings.next
    (env.eval hi - 1 - i) c.bound.logical.upperFree c.different
  have reversed : env.eval hi - 1 - (env.eval hi - 1 - i) = i := by omega
  rw [reversed] at same
  exact same.symm.trans (c.bound.logical.at_iteration env i inside)

theorem Certificate.empty (c : Certificate counter binder hi offset caller before after)
    (env : Environment) (empty : env.eval hi = 0) :
    bases env offset c.exit = bases env offset (position caller) := c.bound.empty env empty

theorem Certificate.growth (c : Certificate counter binder hi offset caller before after)
    (env : Environment) :
    ReservationTraversal.Ordered (bases env offset (position caller)) (bases env offset c.exit) :=
  c.bound.growth env

#verify_clean generate
#verify_clean Certificate.ordered
#verify_clean Certificate.initial
#verify_clean Certificate.finish
#verify_clean Certificate.logical_initial
#verify_clean Certificate.logical_iteration
#verify_clean Certificate.empty
#verify_clean Certificate.growth

end FormalRV.Compile.ScopedCounterBudget
