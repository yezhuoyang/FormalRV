import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopBodyReentry
import FormalRV.Examples.CompilerExport.GuardCompositionFixtures
import FormalRV.Examples.CompilerExport.MixedLoopRecordsFixture

/-! The actual guarded preparation loop supplies a body that both allocates and writes.
The common lowering receipt generates its safe reentry context on both outcomes. Actual mixed
record imports check that a c-register effect masks c while preserving the m-register writer. -/
namespace FormalRV.CompilerExportTests.ScopedEffectReentry

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

def cfg : LocalLowering.Config := { code := GuardComposition.Loop.target.codes[0] }

def body : QParamPPMAST := match GuardComposition.Loop.source.progBody with
  | some (.forRange _ _ _ body) => body
  | _ => .nop

def empty : ScopedSequenceRecords.State := ⟨{}, ScopedRecordContext.empty⟩

def candidate := ScopedLoopBodyReentry.lower cfg [] 1 0 [] empty empty body

theorem accepted : candidate.toOption.isSome = true := by decide +kernel

def compiled := candidate.toOption.get accepted

def returned := ScopedEffectLoopEntry.entry (ScopedLoopBodyReentry.effects [] body)
  empty compiled.1.after

theorem inferred_effects : ScopedLoopBodyReentry.effects [] body = ⟨true, true, false⟩ := rfl

theorem reservations_retained : returned.position.bindings.ledger =
    compiled.1.after.position.bindings.ledger := rfl

theorem reserved_slots (env : Environment) : env.eval returned.position.bindings.next = 2 := rfl

theorem imports_restored : returned.position.bindings.ports = [] ∧
    returned.records.exports = [] := ⟨rfl, rfl⟩

theorem conditions (env : Environment) (offset : ProgramRelocation.Offsets) :
    compiled.2.Conditions env offset 0 GuardComposition.Loop.target.mergedDecls := by
  change True ∧ ScopedMeasurementReplay.Conditions cfg env offset 0 _ _ ∧
    SymbolicSelectorRange.Holds env [] ∧ True
  refine ⟨trivial, ⟨by decide, by decide, ?_⟩, ?_, trivial⟩
  · simp [TranslationValidation.groundTarget, LogicalRelocation.target]
  · simp [SymbolicSelectorRange.Holds]

theorem generated_reentry (env : Environment) (ctx : Instrument.Context)
    (offset : ProgramRelocation.Offsets) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env ctx empty c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset empty c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code GuardComposition.Loop.target.mergedDecls inputs
      (SourceExecution.expand [] fuel ctx body)
      (DynamicPreparationMatch.spine (compiled.2.tree offset 0 env)) after ∧
      ScopedAllocationContext.Allocated env 0 1 returned.position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset 0 env ctx returned c ∧
        ScopedResourceContext.Invariant cfg env offset returned c := by
  have allocation : ScopedAllocationContext.Allocated env 0 1 empty.position.bindings :=
    ScopedAllocationContext.allocated_empty env 0 1
  have imports : OriginAllocationLedger.Imports env 0 offset.logical
      empty.position.bindings.ledger := by simp [OriginAllocationLedger.Imports, empty]
  obtain ⟨after, replay, allocated, _, reentered⟩ := ScopedLoopBodyReentry.correct compiled.2
    env ctx [] fuel offset 0 inputs nonempty valid floors allocation imports (by decide)
    (by decide) (by decide) (by decide) (conditions env offset) names
  refine ⟨after, replay, allocated, ?_⟩
  intro c member
  exact (reentered c member).2.2

def mixedPrefix : QParamPPMAST := match MixedLoopRecordsFixture.source.progBody with
  | some (.app first (.app second _)) => .app first second
  | _ => .nop

def mixedCandidate := ScopedSequenceRecords.lower cfg 1 empty mixedPrefix

theorem mixed_accepted : mixedCandidate.toOption.isSome = true := by decide +kernel

def mixed := (mixedCandidate.toOption.get mixed_accepted).1.after

def masked := ScopedEffectLoopEntry.entry (ScopedLoopBodyReentry.effects [] body) mixed mixed

theorem overwritten_c_refused :
    (SymbolicFamilySelector.resolve [] .c (.lit 3)
      masked.records.exports).toOption.isSome = false := by
  decide +kernel

theorem untouched_m_retained :
    ((SymbolicFamilySelector.resolve [] .m (.lit 0) masked.records.exports).toOption.map
      (fun result ↦ result.1.isSome)) = some true := by decide +kernel

theorem masking_idempotent : ScopedEffectLoopEntry.entry (ScopedLoopBodyReentry.effects [] body)
    masked mixed = masked := ScopedEffectLoopEntry.entry_idempotent _ _ _ _

#verify_clean accepted
#verify_clean inferred_effects
#verify_clean reservations_retained
#verify_clean reserved_slots
#verify_clean imports_restored
#verify_clean conditions
#verify_clean generated_reentry
#verify_clean mixed_accepted
#verify_clean overwritten_c_refused
#verify_clean untouched_m_retained
#verify_clean masking_idempotent

end FormalRV.CompilerExportTests.ScopedEffectReentry
