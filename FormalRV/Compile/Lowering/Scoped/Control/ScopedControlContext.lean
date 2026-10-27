import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlLowering
import FormalRV.Compile.Lowering.Scoped.ScopedEmbeddingContext

/-!
# Branch contexts of accepted nested guards

This module proves that accepted nested guards generate both branch contexts and reserve the same total band
on taken and skipped outcomes (`reservations_attach`, `sequence_reserved`, `Lowered.reserved`,
`Lowered.windows`, `Lowered.empty`). `Lowered.origin`, `Lowered.contexts` and `Lowered.resources` derive the
resource and allocation histories as induction conclusions.
-/

namespace FormalRV.Compile.ScopedControlLowering

open TranslationValidation (Environment)
open ScopedResourceWindows (bases position)
open ReservationTraversal (Windows)
open GuardedExecutionSimulation (reservations)
open GuardedTargetExecution (Action atoms)
open GuardedPreparationCursor (Cursor)

theorem reservations_attach (first second : Action) :
    reservations (TargetContinuation.attach first second) =
      reservations first + reservations second := by
  induction first with
  | skip => simp [TargetContinuation.attach, reservations]
  | atom | guard => rfl
  | seq a b ia ib => simp [TargetContinuation.attach, reservations, ib, Nat.add_assoc]

theorem sequence_reserved (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) :
    env.eval output.after.position.bindings.next = env.eval before.position.bindings.next +
      reservations (d.tree offset above env) := by
  induction d with
  | nop => simp [ScopedSequenceRecords.Lowered.tree, reservations]
  | conditional => simp [ScopedSequenceRecords.Lowered.tree, ScopedConditional.Result.action,
      reservations]
  | familyConditional => simp [ScopedSequenceRecords.Lowered.tree,
      ScopedFamilyConditional.Result.action, reservations]
  | leaf result plain =>
      cases shape : result.op <;>
        simp [ScopedSequenceRecords.returned, ScopedLeafEmission.Result.bindings,
          ScopedRecursiveContext.finish, ScopedLeafEmission.Result.after,
          ScopedLeafEmission.next_bindings, shape, LocalLowering.next,
          CompilerContext.State.prepare, CompilerContext.State.write, ScopedRecursiveContext.entry,
          ScopedSequenceRecords.Lowered.tree, ScopedLeafSyntax.action, reservations,
          Environment.eval, nexpr_eval]
  | seq a b ia ib =>
      simp only [ScopedSequenceRecords.Lowered.tree, reservations_attach, ib, ia, Nat.add_assoc]

theorem Lowered.reserved (d : Lowered cfg depth before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) :
    env.eval output.after.position.bindings.next = env.eval before.position.bindings.next +
      reservations (d.tree offset above env) := by
  induction d with
  | sequence body => exact sequence_reserved body env offset above
  | embed indexed body ih => exact ih
  | guard indexed selected body ih => simpa only [tree, reservations, Nat.add_zero] using ih
  | seq a b ia ib => simp only [tree, reservations_attach, ib, ia, Nat.add_assoc]

theorem Lowered.windows (d : Lowered cfg depth before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) :
    Windows (bases env offset (position before)) (bases env offset (position output.after))
      (DynamicFileScope.collect (atoms (d.tree offset above env))) := by
  induction d with
  | sequence body => exact ScopedResourceWindows.generated body env offset above
  | embed indexed body ih => exact ih
  | guard indexed selected body ih => simpa only [tree, atoms, List.append_nil] using ih
  | seq a b ia ib =>
      simpa only [tree, TargetContinuation.atoms_attach, ReservationTraversal.collect_append]
        using ia.append ib

theorem Lowered.empty (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    d.execute offset above env [] = [] := by
  induction d with
  | sequence body => rfl
  | embed indexed body ih => exact ih
  | seq a b ia ib => simp only [execute, ia, ib]
  | guard indexed selected body ih => simp only [execute, ih, List.map_nil, List.append_nil]

theorem Lowered.origin (d : Lowered cfg depth before source output)
    (member : c ∈ d.execute offset above env cursors) : ∃ initial, initial ∈ cursors := by
  cases cursors with
  | nil => simp [d.empty] at member
  | cons initial rest => exact ⟨initial, List.mem_cons_self⟩

theorem Lowered.contexts (d : Lowered cfg depth before source output)
    (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    ∀ c ∈ d.execute offset above env cursors,
      ScopedCursorContext.Invariant cfg offset above env ctx output.after c := by
  induction d generalizing cursors ctx with
  | sequence body => exact body.contexts cursors valid fresh rounds
  | embed indexed body ih =>
      intro c member
      have inside := ih (cursors := cursors) (ctx := ctx.embedded _)
        (fun c member ↦ ScopedEmbeddingContext.enter (valid c member) indexed) fresh rounds
      obtain ⟨initial, initialMember⟩ := body.origin member
      exact ScopedEmbeddingContext.leave (inside c member)
        (valid initial initialMember).scope.placement
  | seq a b ia ib => exact ib _ (ia cursors valid fresh rounds) fresh rounds
  | guard indexed selected body ih =>
      intro c member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨_, portShape⟩ := body.ports
        obtain ⟨_, recordShape⟩ := body.records
        exact ScopedGuardReturn.taken (ih cursors valid fresh rounds c member) portShape recordShape
      · obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
        exact ScopedGuardReturn.skipped (valid initial initialMember) _
          (body.reserved env offset above)

theorem Lowered.resources (d : Lowered cfg depth before source output)
    (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (above : Nat) :
    ∀ c ∈ d.execute offset above env cursors,
      ScopedResourceContext.Invariant cfg env offset output.after c := by
  induction d generalizing cursors with
  | sequence body =>
      intro c member
      obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
      exact ScopedResourceContext.sequence body (valid initial initialMember) above
  | embed indexed body ih =>
      intro c member
      exact ScopedEmbeddingContext.resources_leave
        (ih cursors (fun c member ↦ ScopedEmbeddingContext.resources_enter (valid c member) _)
          c member)
  | seq a b ia ib => exact ib _ (ia cursors valid)
  | guard indexed selected body ih =>
      intro c member
      rcases List.mem_append.mp member with member | member
      · have active := ih cursors valid c member
        exact ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
          active.syndromeFloor, active.names⟩
      · obtain ⟨initial, initialMember, rfl⟩ := List.mem_map.mp member
        have old := valid initial initialMember
        have growth := (body.windows env offset above).ordered
        exact ⟨fun pair member ↦ (old.recordCeiling pair member).trans growth.2.1,
          fun pair member ↦ (old.physicalFloor pair member).trans growth.1,
          fun pair member ↦ (old.recordFloor pair member).trans growth.2.1,
          fun pair member ↦ (old.syndromeFloor pair member).trans growth.2.2.1, old.names⟩

#verify_clean reservations_attach
#verify_clean sequence_reserved
#verify_clean Lowered.reserved
#verify_clean Lowered.windows
#verify_clean Lowered.empty
#verify_clean Lowered.origin
#verify_clean Lowered.contexts
#verify_clean Lowered.resources

end FormalRV.Compile.ScopedControlLowering
