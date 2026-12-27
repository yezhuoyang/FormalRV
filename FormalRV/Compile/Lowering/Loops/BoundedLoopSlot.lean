import FormalRV.Compile.Lowering.Loops.IndexIncrement
import FormalRV.Compile.Lowering.Loops.LoopBodySlots

/-!
# Bounded resource slots for ascending loop bodies

This module extracts a loop body's resource demand, bounds it with the certified symbolic walk, and checks
that the emitted cursor uses exactly that pitch: `generate` produces a `Certificate`. A successful generation
supplies iteration ordering for every environment and every in-range iteration (`Certificate.position`,
`Certificate.step`, `Certificate.initial`), with translated forms `Certificate.moved_step` and
`Certificate.moved_initial`.
-/

namespace FormalRV.Compile.BoundedLoopSlot

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)

structure Certificate (binder : String) (lo hi initial before after : IdxExpr) where
  increment : IndexIncrement.Certificate before after
  bound : BoundInterval.Certificate binder lo hi increment.amount
  lowerFree : IndexScope.absent binder lo = true
  initialFree : IndexScope.absent binder initial = true
  layout : SymbolicLoopAffine.normal before =
    SymbolicLoopAffine.normal (LoopBodySlots.index binder lo initial bound.upper)

def generate (binder : String) (lo hi initial before after : IdxExpr) :
    Option (Certificate binder lo hi initial before after) := do
  let increment ← IndexIncrement.generate before after
  let bound ← (SymbolicBoundWalk.generate binder lo hi increment.amount).map
    SymbolicBoundWalk.foldUpper
  if lowerFree : IndexScope.absent binder lo = true then
    if initialFree : IndexScope.absent binder initial = true then
      if layout : SymbolicLoopAffine.normal before =
          SymbolicLoopAffine.normal (LoopBodySlots.index binder lo initial bound.upper) then
        return ⟨increment, bound, lowerFree, initialFree, layout⟩
      else none
    else none
  else none

theorem Certificate.position (certificate : Certificate binder lo hi initial before after)
    (env : Environment) :
    env.eval before = env.eval (LoopBodySlots.index binder lo initial certificate.bound.upper) := by
  have same := congrArg (fun e ↦ env.eval e) certificate.layout
  simpa only [Environment.eval, SymbolicLoopAffine.normal_eval] using! same

theorem Certificate.step (certificate : Certificate binder lo hi initial before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    (bind env binder (env.eval lo + i)).eval after ≤
      (bind env binder (env.eval lo + (i + 1))).eval before := by
  have amount : (bind env binder (env.eval lo + i)).eval after =
      (bind env binder (env.eval lo + i)).eval before +
        (bind env binder (env.eval lo + i)).eval certificate.increment.amount :=
    certificate.increment.exact _ _
  rw [amount, certificate.position, certificate.position]
  exact LoopBodySlots.step certificate.bound env initial certificate.lowerFree
    certificate.initialFree i inside

theorem Certificate.moved_step (certificate : Certificate binder lo hi initial before after)
    (env : Environment) (offset : IdxExpr) (free : IndexScope.absent binder offset = true)
    (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    (bind env binder (env.eval lo + i)).eval offset +
        (bind env binder (env.eval lo + i)).eval after ≤
      (bind env binder (env.eval lo + (i + 1))).eval offset +
        (bind env binder (env.eval lo + (i + 1))).eval before := by
  simp only [LoopBinderContext.eval_free env binder _ offset free]
  exact Nat.add_le_add_left (certificate.step env i inside) _

theorem Certificate.initial {initial : IdxExpr}
    (certificate : Certificate binder lo hi initial before after)
    (env : Environment) : (bind env binder (env.eval lo)).eval before = env.eval initial := by
  rw [certificate.position]
  simpa only [Nat.add_zero, Nat.zero_mul] using! LoopBodySlots.index_eval env binder lo initial
    certificate.bound.upper certificate.lowerFree certificate.initialFree
    certificate.bound.upper_free 0

theorem Certificate.moved_initial {initial : IdxExpr}
    (certificate : Certificate binder lo hi initial before after)
    (env : Environment) (offset : IdxExpr) (free : IndexScope.absent binder offset = true) :
    (bind env binder (env.eval lo)).eval offset + (bind env binder (env.eval lo)).eval before =
      env.eval offset + env.eval initial := by
  rw [LoopBinderContext.eval_free env binder _ offset free, certificate.initial]

#verify_clean generate
#verify_clean Certificate.position
#verify_clean Certificate.step
#verify_clean Certificate.moved_step
#verify_clean Certificate.initial
#verify_clean Certificate.moved_initial

end FormalRV.Compile.BoundedLoopSlot
