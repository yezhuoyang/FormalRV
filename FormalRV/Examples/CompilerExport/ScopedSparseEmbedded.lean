import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay
import FormalRV.Examples.CompilerExport.ScopedEmbeddedCorrect

/-! The exported embedding source also checks when its logical allocations start after an
unused prefix. Replay is uniform in the prefix and source offsets, including nested guards. -/
namespace FormalRV.CompilerExportTests.ScopedSparseEmbedded

open FormalRV.Compile
open TranslationValidation (Environment)
open ScopedEmbeddedCorrect (cfg source compiled)
open ScopedCursorSequence (before context)
open ScopedSequenceCorrect (environment)

def start (env : Environment) : GuardedPreparationCursor.Cursor :=
  { addressing := { ancilla := env.ancilla } }

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedSparseReplay.Invariant cfg offset 0 env (context env) before (start env) :=
  ⟨Nat.zero_le _, ScopedEmbeddedCorrect.initial env offset⟩

theorem floors (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedResourceContext.Invariant cfg (environment env) offset before
      (start (environment env)) := by
  have valid := ScopedEmbeddedCorrect.resources env offset
  exact ⟨valid.recordCeiling, valid.physicalFloor, valid.recordFloor, valid.syndromeFloor,
    valid.names⟩

def candidate (env : Environment) (offset : ProgramRelocation.Offsets) :=
  SparseReplay.certifyAll cfg.code EmbeddedScopeFixture.target.mergedDecls
    [start (environment env)]
    (SourceExecution.expand EmbeddedScopeFixture.source.gadgets 0
      (context (environment env)) source)
    (compiled.2.tree offset 0 (environment env))

theorem accepted (env : Environment) (offset : ProgramRelocation.Offsets) :
    (candidate env offset).isSome = true := by
  obtain ⟨after, replay, _, _⟩ := ScopedSparseReplay.correct compiled.2
    [start (environment env)] (by simp)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact initial _ _)
    (by
      intro c member
      rcases List.mem_singleton.mp member with rfl
      exact floors _ _)
    (ScopedAllocationContext.allocated_empty _ _ _)
    (by intro reservation member; simp [before] at member)
    (by decide) (by decide) (by decide) (by decide)
    (ScopedEmbeddedCorrect.conditions (environment env) offset)
    (gadgets := EmbeddedScopeFixture.source.gadgets) (fuel := 0)
  exact replay.accepted (by simp)

def certificate (env : Environment) (offset : ProgramRelocation.Offsets) :=
  (candidate env offset).get (accepted env offset)

def gap : ProgramRelocation.Offsets :=
  { physical := .lit 0, logical := .lit 5, syndrome := .lit 0, record := .lit 0 }

theorem reserved_after_gap :
    ((certificate {} gap).after.map (fun c ↦ c.reserved)) = [7, 7] := rfl

theorem ports_after_gap :
    ((certificate {} gap).after.map (fun c ↦ (c.addressing.ancilla 0, c.addressing.ancilla 1))) =
      [(some ("LogicalAncilla", 5, 0), some ("LogicalAncilla", 6, 0)),
        (some ("LogicalAncilla", 5, 0), none)] := rfl

theorem dense_gap_refused :
    (DynamicReplayProducer.certifyAll cfg.code EmbeddedScopeFixture.target.mergedDecls
      [start {}]
      (SourceExecution.expand EmbeddedScopeFixture.source.gadgets 0 (context {}) source)
      (compiled.2.tree gap 0 {})).isSome = false := by decide +kernel

#verify_clean initial
#verify_clean floors
#verify_clean accepted
#verify_clean certificate
#verify_clean reserved_after_gap
#verify_clean ports_after_gap
#verify_clean dense_gap_refused

end FormalRV.CompilerExportTests.ScopedSparseEmbedded
