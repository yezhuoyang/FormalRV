import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopContextReturn
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopReservation
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopFamilyOrigins
import FormalRV.Examples.CompilerExport.ScopedLoopRecordExports

/-! The actual guarded preparation loop returns both contexts and its complete reservation.
Uncertain overwrites block stale reads, unaffected caller slots remain available, and the two
reserved logical slots per trip survive every branch and allow sibling-loop reentry. -/
namespace FormalRV.CompilerExportTests.ScopedLoopContextExports

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset positioned start compiled current conditions names_current
  iteration_room)
open ScopedLoopRecordExports (family)

def returnedPorts (older : List ScopedPortRelocation.Export) :=
  ScopedLoopPortReturn.ports 0 (.lit 0) (.var "n") start compiled.1.after older

theorem loop_context_export (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) start c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg (current env 0) offset start c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat)
    (older : List ScopedPortRelocation.Export)
    (portsTracked : ∀ c ∈ inputs, SymbolicPorts.Tracks env c.family
      (ScopedPortRelocation.erase (older.map (ScopedPortRelocation.move offset.logical 0)))
      c.addressing.ancilla) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls inputs
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
          (GuardComposition.Loop.source.progBody.getD .nop))
        (ScopedLoopSyntax.tree compiled.2 env offset 0 "i" (.lit 0) (.var "n")) =
          some certificate ∧
      ∀ c ∈ certificate.after, RecordFamilies.Tracks env [.loop family] c.records ∧
        SymbolicPorts.Tracks env c.family
          (ScopedPortRelocation.erase ((returnedPorts older).map
            (ScopedPortRelocation.move offset.logical 0))) c.addressing.ancilla := by
  have allocation (i : Nat) : ScopedAllocationContext.Allocated (current env i) 0 1
      start.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [start, ScopedEffectLoopIterations.start, ScopedEffectLoopEntry.entry, positioned,
        empty, OriginAllocationLedger.Covers, OriginAllocationLedger.Separated]
  have imports (i : Nat) : OriginAllocationLedger.Imports (current env i) 0 offset.logical
      start.position.bindings.ledger := by
    simp [OriginAllocationLedger.Imports, start, ScopedEffectLoopIterations.start,
      ScopedEffectLoopEntry.entry, positioned]
  obtain ⟨cursors, initial, invariants, steps, exported, escaped⟩ :=
    ScopedEffectLoopIterations.context_exports compiled.2
    env "i" (.lit 0) (.var "n") offset 0 (by decide +kernel) (by decide)
    (fun i _ ↦ allocation i) (fun i _ ↦ imports i) (by decide) (by decide) (by decide)
    (by decide) (fun i _ ↦ conditions (current env i)) (fun i _ ↦ names_current env names i)
    (fun i _ ↦ iteration_room env i) inputs nonempty valid floors []
    (fun c _ ↦ RecordFamilies.Tracks.empty env c.records) 0 older portsTracked
    (fuel := fuel)
  have replay := ScopedLoopSyntax.source_range compiled.2 env offset 0 "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] fuel GuardComposition.Loop.target.mergedDecls cursors
    (fun i inside ↦ (steps i inside).1)
  rw [initial] at replay
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, ?_⟩
  intro c member
  rw [ending] at member
  exact ⟨exported c member, escaped c member⟩

def imported : List ScopedPortRelocation.Export := [⟨.prepared (.lit 1) (.lit 9), 0⟩]

theorem overwritten_refused :
    ScopedPortRelocation.resolve (.lit 0) (returnedPorts imported) = .error () := by
  decide +kernel

theorem other_slot_retained :
    ScopedPortRelocation.resolve (.lit 1) (returnedPorts imported) = .ok (.lit 9, 0) := by
  decide +kernel

theorem parent_origin_retained :
    ScopedPortRelocation.resolve (.lit 1)
      ((returnedPorts imported).map (ScopedPortRelocation.move (.lit 100) 0)) =
        .ok (.lit 9, 0) := by decide +kernel

theorem static_empty_preserves :
    ScopedLoopPortReturn.ports 0 (.lit 2) (.lit 2) start compiled.1.after imported = imported := by
  rfl

def allocation := ScopedLoopReservation.close empty.position.bindings 0 (.lit 0) (.var "n")
  (.lit 2) start compiled.1.after

theorem reserved_count (env : Environment) : env.eval allocation.next = env.eval (.var "n") * 2 :=
  by simp [allocation, ScopedLoopReservation.close, ScopedLoopReservation.next, empty,
    Environment.eval, nexpr_eval]

theorem one_parent_reservation : allocation.ledger.length = 1 := rfl

theorem allocated (env : Environment) : ScopedAllocationContext.Allocated env 0 0 allocation :=
  ScopedLoopReservation.allocated (ScopedAllocationContext.allocated_empty env 0 0) _ _ _ _ _

theorem sibling_reentry (env : Environment) :
    ScopedAllocationContext.Allocated env 0 1 allocation.enter :=
  ScopedLoopReservation.reenter (ScopedAllocationContext.allocated_empty env 0 0) _ _ _ _ _
    (by simp)

theorem every_reserved_slot (env : Environment) (i slot : Nat)
    (inside : i < env.eval (.var "n")) (lower : i * 2 ≤ slot) (upper : slot < (i + 1) * 2) :
    ∃ r ∈ allocation.ledger, r.depth = 0 ∧ env.eval r.band.lo ≤ slot ∧ slot < env.eval r.band.hi :=
  ScopedLoopReservation.envelope env empty.position.bindings 0 (.lit 0) (.var "n") (.lit 2)
    start compiled.1.after i slot (by simpa using! inside)
      (by simpa [empty, Environment.eval, nexpr_eval] using! lower)
      (by simpa [empty, Environment.eval, nexpr_eval] using! upper)

def shifted : ProgramRelocation.Offsets := { offset with record := .lit 100 }

def placedFamily (returnDepth : Nat) :=
  (ScopedRecordOrigins.move shifted.record 0
    (ScopedLoopFamilyOrigins.origin "i" (.lit 0) (.var "n") shifted 0 1 returnDepth
      start compiled.1.after)).entry

theorem family_origin_sound (env : Environment) (returnDepth : Nat) (ordered : returnDepth ≤ 1)
    (actual : List RecordLedger.Write) :
    RecordFamilies.Represents env
      (.loop (ScopedLoopRecordReturn.family "i" (.lit 0) (.var "n") shifted 0 1
        start compiled.1.after)) actual ↔
      RecordFamilies.Represents env (placedFamily returnDepth) actual :=
  ScopedLoopFamilyOrigins.relocation env "i" (.lit 0) (.var "n") shifted 0 1 returnDepth
    start compiled.1.after ordered (by decide) actual

theorem moved_caller_pair :
    RecordFamilies.readOne { vars := [("n", 3)] } .c (.lit 1) (placedFamily 1) =
      .ok (some (102, 104)) := by decide +kernel

theorem fixed_caller_pair :
    RecordFamilies.readOne { vars := [("n", 3)] } .c (.lit 1) (placedFamily 0) =
      .ok (some (102, 104)) := by decide +kernel

theorem bound_offset_changes_writes :
    RecordFamilies.writes { vars := [("n", 3), ("i", 100)] }
      (.loop (RecordFamilyRebase.body (.var "i") family)) (fun _ _ ↦ true) ≠
    RecordFamilies.writes { vars := [("n", 3), ("i", 100)] }
      (.loop (RecordFamilyRebase.base (.var "i") family)) (fun _ _ ↦ true) := by
  apply ne_of_apply_ne (List.map RecordLedger.Write.pair)
  decide +kernel

#verify_clean loop_context_export
#verify_clean overwritten_refused
#verify_clean other_slot_retained
#verify_clean parent_origin_retained
#verify_clean static_empty_preserves
#verify_clean reserved_count
#verify_clean one_parent_reservation
#verify_clean allocated
#verify_clean sibling_reentry
#verify_clean every_reserved_slot
#verify_clean family_origin_sound
#verify_clean moved_caller_pair
#verify_clean fixed_caller_pair
#verify_clean bound_offset_changes_writes

end FormalRV.CompilerExportTests.ScopedLoopContextExports
