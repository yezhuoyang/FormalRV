import FormalRV.Compile.Lowering.Scoped.EffectLoop.ScopedEffectLoopIterations
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopSyntax
import FormalRV.Examples.CompilerExport.ScopedEffectReentry

/-! The actual guarded preparation loop is lowered once at symbolic iteration positions.
Its accepted body and inferred effects generate successive branch contexts; the arithmetic
checks use the actual two-logical, two-record and three-physical resource pitches. -/
namespace FormalRV.CompilerExportTests.ScopedEffectIterations

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg body empty)

def offset : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

def positioned : ScopedSequenceRecords.State :=
  ⟨{ bindings := { next := .mul (.var "i") (.lit 2) }
     position := { physical := .mul (.var "i") (.lit 3), record := .mul (.var "i") (.lit 2) } },
    ScopedRecordContext.empty⟩

def start := ScopedEffectLoopIterations.start [] body empty positioned

def candidate := ScopedLoopBodyReentry.lower cfg [] 1 0 [] empty positioned body

theorem accepted : candidate.toOption.isSome = true := by decide +kernel

def compiled := candidate.toOption.get accepted

def normalized (state : ScopedSequenceRecords.State) :=
  (SymbolicLoopAffine.normal state.position.position.physical,
    SymbolicLoopAffine.normal state.position.position.record,
    SymbolicLoopAffine.normal state.position.position.syndrome,
    SymbolicLoopAffine.normal state.position.bindings.next)

theorem generated_positions : normalized compiled.1.after =
    (SymbolicLoopAffine.normal (.add (.mul (.var "i") (.lit 3)) (.lit 3)),
      SymbolicLoopAffine.normal (.add (.mul (.var "i") (.lit 2)) (.lit 2)),
      .lit 0, SymbolicLoopAffine.normal (.add (.mul (.var "i") (.lit 2)) (.lit 2))) := by
  decide +kernel

theorem after_bases (env : Environment) :
    ScopedResourceWindows.bases env offset (ScopedResourceWindows.position compiled.1.after) =
      ⟨env.eval (.var "i") * 3 + 3, env.eval (.var "i") * 2 + 2, 0,
        env.eval (.var "i") * 2 + 2⟩ := by
  have physical := congrArg (fun p ↦ env.eval p.1) generated_positions
  have record := congrArg (fun p ↦ env.eval p.2.1) generated_positions
  have syndrome := congrArg (fun p ↦ env.eval p.2.2.1) generated_positions
  have logical := congrArg (fun p ↦ env.eval p.2.2.2) generated_positions
  simp only [normalized, Environment.eval, SymbolicLoopAffine.normal_eval, nexpr_eval]
    at physical record syndrome logical
  simp only [ScopedResourceWindows.bases, ScopedResourceWindows.position,
    ScopedRecursiveContext.entry, offset, Environment.eval, nexpr_eval, Nat.zero_add,
    physical, record, syndrome, logical]

theorem before_bases (env : Environment) :
    ScopedResourceWindows.bases env offset (ScopedResourceWindows.position start) =
      ⟨env.eval (.var "i") * 3, env.eval (.var "i") * 2, 0, env.eval (.var "i") * 2⟩ := by
  simp [ScopedResourceWindows.bases, ScopedResourceWindows.position, start,
    ScopedEffectLoopIterations.start, ScopedEffectLoopEntry.entry, positioned,
    ScopedRecursiveContext.entry, offset, Environment.eval, nexpr_eval]

def current (env : Environment) (iteration : Nat) :=
  ScopedLoopIterations.environment env "i" 0 iteration

theorem current_index (env : Environment) (iteration : Nat) :
    (current env iteration).eval (.var "i") = iteration := by
  simp [current, ScopedLoopIterations.environment, EnvironmentTransport.bind,
    Environment.eval, nexpr_eval]

theorem iteration_room (env : Environment) (i : Nat) :
    ReservationTraversal.Ordered
      (ScopedResourceWindows.bases (current env i) offset
        (ScopedResourceWindows.position compiled.1.after))
      (ScopedResourceWindows.bases (current env (i + 1)) offset
        (ScopedResourceWindows.position start)) := by
  rw [after_bases, before_bases, current_index, current_index]
  simp [ReservationTraversal.Ordered]
  omega

theorem conditions (env : Environment) :
    compiled.2.Conditions env offset 0 GuardComposition.Loop.target.mergedDecls := by
  change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
    SymbolicSelectorRange.Holds env [] ∧ True
  refine ⟨trivial, ⟨by decide, by decide, ?_⟩, ?_, trivial⟩
  · simp [TranslationValidation.groundTarget, LogicalRelocation.target]
  · simp [SymbolicSelectorRange.Holds]

theorem names_current (env : Environment) (fresh : ChoiceSpine.Fresh env) (iteration : Nat) :
    ChoiceSpine.Fresh (current env iteration) := by
  intro serial
  have yes : ChoiceSpine.yesName serial ≠ "i" := by
    intro equal
    have size := congrArg String.length equal
    simp [ChoiceSpine.yesName] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have no : ChoiceSpine.noName serial ≠ "i" := by
    intro equal
    have size := congrArg String.length equal
    simp [ChoiceSpine.noName] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simpa [current, ScopedLoopIterations.environment, EnvironmentTransport.bind, List.lookup,
    beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr no] using fresh serial

theorem loop_certified (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) start c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg (current env 0) offset start c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    (SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls inputs
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
        (GuardComposition.Loop.source.progBody.getD .nop))
      (ScopedLoopSyntax.tree compiled.2 env offset 0 "i" (.lit 0) (.var "n"))).isSome = true := by
  have allocation (i : Nat) : ScopedAllocationContext.Allocated (current env i) 0 1
      start.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [start, ScopedEffectLoopIterations.start, ScopedEffectLoopEntry.entry, positioned,
        empty, OriginAllocationLedger.Covers, OriginAllocationLedger.Separated]
  have imports (i : Nat) : OriginAllocationLedger.Imports (current env i) 0 offset.logical
      start.position.bindings.ledger := by
    simp [OriginAllocationLedger.Imports, start, ScopedEffectLoopIterations.start,
      ScopedEffectLoopEntry.entry, positioned]
  obtain ⟨cursors, initial, invariants, steps⟩ := ScopedEffectLoopIterations.histories compiled.2
    env "i" 0 (env.eval (.var "n")) offset 0 (by decide +kernel) (by decide)
    (fun i _ ↦ allocation i) (fun i _ ↦ imports i) (by decide) (by decide) (by decide)
    (by decide) (fun i _ ↦ conditions (current env i)) (fun i _ ↦ names_current env names i)
    (fun i _ ↦ iteration_room env i) inputs nonempty valid floors (fuel := fuel)
  have replay := ScopedLoopSyntax.source_range compiled.2 env offset 0 "i" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl [] fuel GuardComposition.Loop.target.mergedDecls cursors
    (by simpa only [show env.eval (.lit 0) = 0 from rfl, Nat.sub_zero] using steps)
  rw [initial] at replay
  exact replay.accepted nonempty

#verify_clean accepted
#verify_clean generated_positions
#verify_clean after_bases
#verify_clean before_bases
#verify_clean current_index
#verify_clean iteration_room
#verify_clean conditions
#verify_clean names_current
#verify_clean loop_certified

end FormalRV.CompilerExportTests.ScopedEffectIterations
