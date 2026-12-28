import FormalRV.Compile.Lowering.Loops.BoundedDescendingSlot
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopExitState

/-!
# Resource bounds for descending loop bodies

This module bounds the resources of descending bodies in all four namespaces: the source binder
decreases while resource positions increase. `generate` produces a `Certificate`, with
`Certificate.ordered`, `Certificate.initial`, `Certificate.finish`, `Certificate.empty` and
`Certificate.growth`, and the separate `Certificate.exit` handles the last trip and zero trips.
These certificates alone do not establish returned record or active-port histories.
-/

namespace FormalRV.Compile.ScopedDescendingBudget

open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State)
open ScopedResourceWindows (bases position)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)

structure Certificate (binder : String) (hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (caller before after : State) where
  physical : BoundedDescendingSlot.Certificate binder hi (position caller).physical
    (position before).physical (position after).physical
  record : BoundedDescendingSlot.Certificate binder hi (position caller).record
    (position before).record (position after).record
  syndrome : BoundedDescendingSlot.Certificate binder hi (position caller).syndrome
    (position before).syndrome (position after).syndrome
  logical : BoundedDescendingSlot.Certificate binder hi caller.position.bindings.next
    before.position.bindings.next after.position.bindings.next
  offsetFree : ScopedLoopExitState.offsetFree binder offset = true

def generate (binder : String) (hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (caller before after : State) :
    Option (Certificate binder hi offset caller before after) := do
  let physical ← BoundedDescendingSlot.generate binder hi (position caller).physical
    (position before).physical (position after).physical
  let record ← BoundedDescendingSlot.generate binder hi (position caller).record
    (position before).record (position after).record
  let syndrome ← BoundedDescendingSlot.generate binder hi (position caller).syndrome
    (position before).syndrome (position after).syndrome
  let logical ← BoundedDescendingSlot.generate binder hi caller.position.bindings.next
    before.position.bindings.next after.position.bindings.next
  if offsetFree : ScopedLoopExitState.offsetFree binder offset = true then
    return ⟨physical, record, syndrome, logical, offsetFree⟩
  else none

def Certificate.exit (certificate : Certificate binder hi offset caller before after) :
    LocalLowering.State :=
  { position caller with
    physical := BoundedDescendingSlot.exit hi (position caller).physical
      certificate.physical.bound.upper
    record := BoundedDescendingSlot.exit hi (position caller).record certificate.record.bound.upper
    syndrome := BoundedDescendingSlot.exit hi (position caller).syndrome
      certificate.syndrome.bound.upper
    bindings := { (position caller).bindings with
      next := BoundedDescendingSlot.exit hi caller.position.bindings.next
        certificate.logical.bound.upper } }

theorem Certificate.ordered
    (certificate : Certificate binder hi offset caller before after)
    (env : Environment) (i : Nat) (next : i + 1 < env.eval hi) :
    ReservationTraversal.Ordered
      (bases (bind env binder (env.eval hi - 1 - i)) offset (position after))
      (bases (bind env binder (env.eval hi - 1 - (i + 1))) offset (position before)) := by
  obtain ⟨first, logical⟩ := Bool.and_eq_true_iff.mp certificate.offsetFree
  obtain ⟨first, syndrome⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨certificate.physical.moved_step env offset.physical physical i next,
    certificate.record.moved_step env offset.record record i next,
    certificate.syndrome.moved_step env offset.syndrome syndrome i next,
    certificate.logical.moved_step env offset.logical logical i next⟩

theorem Certificate.initial
    (certificate : Certificate binder hi offset caller before after) (env : Environment) :
    bases (bind env binder (env.eval hi - 1)) offset (position before) =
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

theorem Certificate.finish
    (certificate : Certificate binder hi offset caller before after)
    (env : Environment) (i : Nat) (inside : i < env.eval hi) :
    ReservationTraversal.Ordered
      (bases (bind env binder (env.eval hi - 1 - i)) offset (position after))
      (bases env offset certificate.exit) := by
  obtain ⟨first, logical⟩ := Bool.and_eq_true_iff.mp certificate.offsetFree
  obtain ⟨first, syndrome⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨physical, record⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨certificate.physical.moved_finish env offset.physical physical i inside,
    certificate.record.moved_finish env offset.record record i inside,
    certificate.syndrome.moved_finish env offset.syndrome syndrome i inside,
    certificate.logical.moved_finish env offset.logical logical i inside⟩

theorem Certificate.empty
    (certificate : Certificate binder hi offset caller before after)
    (env : Environment) (empty : env.eval hi = 0) :
    bases env offset certificate.exit = bases env offset (position caller) := by
  unfold bases Certificate.exit
  simp only [BoundedDescendingSlot.exit_zero env hi _ _ empty]
  rfl

theorem Certificate.growth
    (certificate : Certificate binder hi offset caller before after) (env : Environment) :
    ReservationTraversal.Ordered (bases env offset (position caller))
      (bases env offset certificate.exit) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [bases, Certificate.exit, BoundedDescendingSlot.exit,
      Environment.eval, nexpr_eval, position, ScopedRecursiveContext.entry] <;> omega

#verify_clean generate
#verify_clean Certificate.ordered
#verify_clean Certificate.initial
#verify_clean Certificate.finish
#verify_clean Certificate.empty
#verify_clean Certificate.growth

end FormalRV.Compile.ScopedDescendingBudget
