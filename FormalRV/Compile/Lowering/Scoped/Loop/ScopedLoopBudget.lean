import FormalRV.Compile.Lowering.Loops.BoundedLoopSlot
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopExitState

/-!
# Resource pitches of a scoped loop body

This module extracts all four resource pitches from the accepted body's emitted cursors: `generate` produces a
`Certificate` that checks relocation freedom and the caller's logical return layout. `Certificate.ordered` and
`Certificate.initial` give the iteration ordering with no supplied numeric bounds or per-iteration ordering
premises.
-/

namespace FormalRV.Compile.ScopedLoopBudget

open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State)
open ScopedResourceWindows (bases position)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)

structure Certificate (binder : String) (lo hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (caller before after : State) where
  physical : BoundedLoopSlot.Certificate binder lo hi (position caller).physical
    (position before).physical (position after).physical
  record : BoundedLoopSlot.Certificate binder lo hi (position caller).record
    (position before).record (position after).record
  syndrome : BoundedLoopSlot.Certificate binder lo hi (position caller).syndrome
    (position before).syndrome (position after).syndrome
  logical : BoundedLoopSlot.Certificate binder lo hi caller.position.bindings.next
    before.position.bindings.next after.position.bindings.next
  offsetFree : ScopedLoopExitState.offsetFree binder offset = true
  returnLayout : ScopedLoopExitState.layout binder lo logical.bound.upper caller before = true

def generate (binder : String) (lo hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (caller before after : State) :
    Option (Certificate binder lo hi offset caller before after) := do
  let physical ← BoundedLoopSlot.generate binder lo hi (position caller).physical
    (position before).physical (position after).physical
  let record ← BoundedLoopSlot.generate binder lo hi (position caller).record
    (position before).record (position after).record
  let syndrome ← BoundedLoopSlot.generate binder lo hi (position caller).syndrome
    (position before).syndrome (position after).syndrome
  let logical ← BoundedLoopSlot.generate binder lo hi caller.position.bindings.next
    before.position.bindings.next after.position.bindings.next
  if offsetFree : ScopedLoopExitState.offsetFree binder offset = true then
    if returnLayout : ScopedLoopExitState.layout binder lo logical.bound.upper caller before = true
    then return ⟨physical, record, syndrome, logical, offsetFree, returnLayout⟩
    else none
  else none

theorem Certificate.ordered
    (certificate : Certificate binder lo hi offset caller before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi - env.eval lo) :
    ReservationTraversal.Ordered
      (bases (bind env binder (env.eval lo + i)) offset (position after))
      (bases (bind env binder (env.eval lo + (i + 1))) offset (position before)) := by
  obtain ⟨first, logical⟩ := Bool.and_eq_true_iff.mp certificate.offsetFree
  obtain ⟨first, syndrome⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨certificate.physical.moved_step env offset.physical physical i inside,
    certificate.record.moved_step env offset.record record i inside,
    certificate.syndrome.moved_step env offset.syndrome syndrome i inside,
    certificate.logical.moved_step env offset.logical logical i inside⟩

theorem Certificate.initial
    (certificate : Certificate binder lo hi offset caller before after) (env : Environment) :
    bases (bind env binder (env.eval lo)) offset (position before) =
      bases env offset (position caller) := by
  obtain ⟨first, logical⟩ := Bool.and_eq_true_iff.mp certificate.offsetFree
  obtain ⟨first, syndrome⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp first
  unfold bases
  congr 1
  · exact certificate.physical.moved_initial env offset.physical physical
  · exact certificate.record.moved_initial env offset.record record
  · exact certificate.syndrome.moved_initial env offset.syndrome syndrome
  · exact certificate.logical.moved_initial env offset.logical logical

#verify_clean generate
#verify_clean Certificate.ordered
#verify_clean Certificate.initial

end FormalRV.Compile.ScopedLoopBudget
