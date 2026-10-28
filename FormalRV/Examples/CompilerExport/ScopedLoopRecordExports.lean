import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopReturn
import FormalRV.Examples.CompilerExport.ScopedEffectIterations

/-! The actual guarded-loop source now returns its generated record family for every trip
count. Intermediate cursors, branch histories, row outcomes and the family tracking proof all
come from accepted lowering. Later reads are checked against that generated family. -/
namespace FormalRV.CompilerExportTests.ScopedLoopRecordExports

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty)
open ScopedEffectIterations (offset positioned start compiled current conditions names_current
  iteration_room)

def family : RecordFamilies.Family :=
  ScopedLoopRecordReturn.family "i" (.lit 0) (.var "n") offset 0 1 start compiled.1.after

theorem loop_record_export (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) start c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg (current env 0) offset start c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls inputs
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
          (GuardComposition.Loop.source.progBody.getD .nop))
        (ScopedLoopSyntax.tree compiled.2 env offset 0 "i" (.lit 0) (.var "n")) =
          some certificate ∧
      ∀ c ∈ certificate.after, RecordFamilies.Tracks env [.loop family] c.records := by
  have allocation (i : Nat) : ScopedAllocationContext.Allocated (current env i) 0 1
      start.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [start, ScopedEffectLoopIterations.start, ScopedEffectLoopEntry.entry, positioned,
        empty, OriginAllocationLedger.Covers, OriginAllocationLedger.Separated]
  have imports (i : Nat) : OriginAllocationLedger.Imports (current env i) 0 offset.logical
      start.position.bindings.ledger := by
    simp [OriginAllocationLedger.Imports, start, ScopedEffectLoopIterations.start,
      ScopedEffectLoopEntry.entry, positioned]
  obtain ⟨cursors, initial, invariants, steps, exported⟩ :=
    ScopedEffectLoopIterations.record_exports compiled.2
    env "i" (.lit 0) (.var "n") offset 0 (by decide +kernel) (by decide)
    (fun i _ ↦ allocation i) (fun i _ ↦ imports i) (by decide) (by decide) (by decide)
    (by decide) (fun i _ ↦ conditions (current env i)) (fun i _ ↦ names_current env names i)
    (fun i _ ↦ iteration_room env i) inputs nonempty valid floors []
    (fun c _ ↦ RecordFamilies.Tracks.empty env c.records)
    (fuel := fuel)
  have replay := ScopedLoopSyntax.source_range compiled.2 env offset 0 "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] fuel GuardComposition.Loop.target.mergedDecls cursors
    (fun i inside ↦ (steps i inside).1)
  rw [initial] at replay
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  exact ⟨certificate, accepted, ending.symm ▸ exported⟩

def scope : List SymbolicSelectorRange.Bound := [⟨"j", .lit 0, .var "n"⟩]

def reader := SymbolicFamilySelector.resolve scope .c (.var "j") [⟨.loop family, 0⟩]

theorem reader_accepted : reader.toOption.isSome = true := by decide +kernel

def selected := reader.toOption.get reader_accepted

theorem reader_present : selected.1.isSome = true := by decide +kernel

def pair := selected.1.get reader_present

theorem middle_pair : pair.1.at { vars := [("n", 3), ("j", 1)] } = (2, 4) := by
  decide +kernel

theorem reader_sound (env : Environment) (inside : SymbolicSelectorRange.Holds env scope)
    (records : ExecutionSimulation.Records) (tracked : RecordFamilies.Tracks env [.loop family]
      records) : records.lookup .c (env.eval (.var "j")) = some (pair.1.at env) := by
  have present : selected.1 = some pair := (Option.some_get reader_present).symm
  have read : SymbolicFamilySelector.Read scope .c (.var "j") [⟨.loop family, 0⟩]
      (some pair) := present ▸ selected.2
  exact read.lookup env inside records tracked

theorem loop_reader (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) start c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg (current env 0) offset start c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) (inside : SymbolicSelectorRange.Holds env scope) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls inputs
        (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
          (GuardComposition.Loop.source.progBody.getD .nop))
        (ScopedLoopSyntax.tree compiled.2 env offset 0 "i" (.lit 0) (.var "n")) =
          some certificate ∧
      ∀ c ∈ certificate.after,
        c.records.lookup .c (env.eval (.var "j")) = some (pair.1.at env) := by
  obtain ⟨certificate, accepted, exported⟩ :=
    loop_record_export env inputs nonempty valid floors names fuel
  exact ⟨certificate, accepted,
    fun c member ↦ reader_sound env inside c.records (exported c member)⟩

theorem out_of_range_scope_refused :
    (SymbolicFamilySelector.resolve [⟨"j", .lit 0, .add (.var "n") (.lit 1)⟩]
      .c (.var "j") [⟨.loop family, 0⟩]).toOption.isSome = false := by decide +kernel

#verify_clean loop_record_export
#verify_clean reader_accepted
#verify_clean reader_present
#verify_clean middle_pair
#verify_clean reader_sound
#verify_clean loop_reader
#verify_clean out_of_range_scope_refused

end FormalRV.CompilerExportTests.ScopedLoopRecordExports
