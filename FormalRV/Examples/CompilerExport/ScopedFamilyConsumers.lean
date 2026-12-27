import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceReplay
import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveCorrect
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopScope
import FormalRV.Examples.CompilerExport.OrderedFamilySelectors

/-! The actual multiple-writer consumer body is lowered through the common scoped sequence
receipt. Its lexical range enables family selection; contexts, emitted decoding and replay use
that same receipt. Initial caller invariants are explicit until enclosing loop integration. -/
namespace FormalRV.CompilerExportTests.ScopedFamilyConsumers

open FormalRV.Compile
open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open OrderedFamilySelectors (actualFamily actualScope)

def cfg : LocalLowering.Config := { code := MultipleWriterRecordsFixture.target.codes[0] }

def source := match MultipleWriterRecordsFixture.source.progBody with
  | some (.app _ (.forRange _ _ _ body)) => body
  | _ => FormalRV.QParamPPM.QParamPPMAST.nop

def entry (family : RecordFamilies.Family) (origin : Nat) : ScopedSequenceRecords.State :=
  ⟨{ bindings := { records := [.loop family] }
     position := { record := .mul (.var "n") (.lit 4), physical := .mul (.var "n") (.lit 6) } },
    ⟨[⟨.loop family, origin⟩], rfl⟩⟩

def before := entry actualFamily 0

def reader := actualScope.headD ⟨"", .lit 0, .lit 0⟩

def scopeCandidate := ScopedLoopScope.enter [] reader.name reader.lower reader.upper

theorem scope_accepted : scopeCandidate.isSome = true := by decide +kernel

def scopeReceipt := scopeCandidate.get scope_accepted

def generatedScope := ScopedLoopScope.bodyScope [] reader.name reader.lower reader.upper

theorem scope_generated : generatedScope = actualScope := rfl

theorem iteration_scope (env : Environment) (i : Nat) (inside : i < env.eval (.var "n")) :
    SymbolicSelectorRange.Holds (EnvironmentTransport.bind env "j" i) generatedScope := by
  simpa only [show reader.name = "j" from rfl, show env.eval reader.lower = 0 from rfl,
    Nat.zero_add] using! scopeReceipt.holds env (by simp [SymbolicSelectorRange.Holds]) i
    (by simpa [reader, actualScope, OrderedFamilySelectors.actualParts,
      MultipleWriterRecordsFixture.source, Environment.eval, nexpr_eval] using! inside)

def candidate := ScopedSequenceRecords.lowerWithScope cfg generatedScope 1 before source

theorem accepted : candidate.toOption.isSome = true := by decide +kernel

def compiled := candidate.toOption.get accepted

theorem state_unchanged : compiled.1.after = before := rfl

theorem cursor_unchanged (env : Environment) (offset : ProgramRelocation.Offsets)
    (above : Nat) (cursor : Cursor) : compiled.2.execute offset above env cursor = cursor := rfl

theorem conditions (env : Environment) (offset : ProgramRelocation.Offsets)
    (valid : SymbolicSelectorRange.Holds env actualScope) :
    compiled.2.Conditions env offset 0 MultipleWriterRecordsFixture.target.mergedDecls := valid

theorem emitted (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel budget : Nat) (enough : 2 ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      (compiled.1.instructions.map (ProgramRelocation.program offset above)) =
        .ok (compiled.2.tree offset above env) :=
  compiled.2.sufficient offset above env gadgets budget fuel enough

theorem actual_band (env : Environment) :
    ((AffineLoopRecords.selectors (compiled.1.instructions.foldr .seq .skip)).headD
      ⟨.lit 0, .lit 0⟩).at env =
        ((AffineLoopRecords.selectors MultipleWriterRecordsFixture.target.body).headD
          ⟨.lit 0, .lit 0⟩).at env := OrderedFamilySelectors.actual_emitted env

theorem replay_accepted (env : Environment) (offset : ProgramRelocation.Offsets)
    (ctx : Instrument.Context) (cursors : List Cursor) (nonempty : cursors ≠ [])
    (within : SymbolicSelectorRange.Holds env actualScope)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset 0 env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (gadgets : FormalRV.QParamPPM.PPMGadgetEnv) (fuel : Nat) :
    (DynamicReplayProducer.certifyAll cfg.code MultipleWriterRecordsFixture.target.mergedDecls
      cursors (SourceExecution.expand gadgets fuel ctx source)
      (compiled.2.tree offset 0 env)).isSome = true := by
  apply compiled.2.replay_accepted cursors nonempty valid resources
  · have empty := ScopedAllocationContext.allocated_empty env 0 1
    exact ⟨empty.covered, empty.separated, empty.room⟩
  · simp [OriginAllocationLedger.Imports, before, entry]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact conditions env offset within

theorem old_scalar_path_refused :
    (ScopedSequenceRecords.lower cfg 1 before source).toOption.isSome = false := by decide +kernel

theorem missing_scope_refused :
    (ScopedSequenceRecords.lowerWithScope cfg [] 1 before source).toOption.isSome = false := by
  decide +kernel

theorem guarded_family_refused :
    let guarded := { actualFamily with
      body := actualFamily.body.map (fun e ↦ { e with certain := false }) }
    (ScopedSequenceRecords.lowerWithScope cfg actualScope 1
      (entry guarded 0) source).toOption.isSome = false := by decide +kernel

def recursiveSource : FormalRV.QParamPPM.QParamPPMAST :=
  .app source (match source with
    | .cond site body => .cond site (.embed (.lit 1)
        (.app body (.frameP [{ qubit := .lit 0, kind := .z, reg := .q }])))
    | _ => .nop)

def recursiveCandidate :=
  ScopedRecursiveLowering.lowerWithScope cfg generatedScope 1 0 before recursiveSource

theorem recursive_accepted : recursiveCandidate.toOption.isSome = true := by decide +kernel

def recursiveReceipt := recursiveCandidate.toOption.get recursive_accepted

theorem recursive_records_unchanged :
    recursiveReceipt.1.after.records.exports = before.records.exports := rfl

theorem recursive_resources_unchanged (env : Environment)
    (offset : ProgramRelocation.Offsets) :
    ScopedResourceWindows.bases env offset
      (ScopedResourceWindows.position recursiveReceipt.1.after) =
        ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before) := by
  rfl

theorem recursive_certified (env : Environment) (offset : ProgramRelocation.Offsets)
    (ctx : Instrument.Context) (cursors : List Cursor) (nonempty : cursors ≠ [])
    (within : SymbolicSelectorRange.Holds env actualScope)
    (valid : ∀ c ∈ cursors, ScopedSparseReplay.Invariant cfg offset 0 env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (names : ChoiceSpine.Fresh env) (gadgets : FormalRV.QParamPPM.PPMGadgetEnv) (fuel : Nat) :
    (SparseReplay.certifyAll cfg.code MultipleWriterRecordsFixture.target.mergedDecls cursors
      (SourceExecution.expand gadgets fuel ctx recursiveSource)
      (recursiveReceipt.2.tree offset 0 env)).isSome = true := by
  have allocated : ScopedAllocationContext.Allocated env 0 1 before.position.bindings := by
    have empty := ScopedAllocationContext.allocated_empty env 0 1
    exact ⟨empty.covered, empty.separated, empty.room⟩
  have imports : OriginAllocationLedger.Imports env 0 offset.logical
      before.position.bindings.ledger := by simp [OriginAllocationLedger.Imports, before, entry]
  have conditions : recursiveReceipt.2.Conditions env offset 0
      MultipleWriterRecordsFixture.target.mergedDecls := ⟨within, within, trivial, trivial⟩
  obtain ⟨certificate, accepted, _⟩ := recursiveReceipt.2.certifies env ctx cursors nonempty
    valid resources allocated imports (by decide) (by decide) (by decide) (by decide)
    conditions names (gadgets := gadgets) (fuel := fuel)
  rw [accepted]
  rfl

theorem recursive_iteration_certified (env : Environment) (i : Nat)
    (inside : i < env.eval (.var "n")) (offset : ProgramRelocation.Offsets)
    (ctx : Instrument.Context) (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, ScopedSparseReplay.Invariant cfg offset 0
      (EnvironmentTransport.bind env "j" i) ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg
      (EnvironmentTransport.bind env "j" i) offset before c)
    (names : ChoiceSpine.Fresh (EnvironmentTransport.bind env "j" i))
    (gadgets : PPMGadgetEnv) (fuel : Nat) :
    (SparseReplay.certifyAll cfg.code MultipleWriterRecordsFixture.target.mergedDecls cursors
      (SourceExecution.expand gadgets fuel ctx recursiveSource)
      (recursiveReceipt.2.tree offset 0 (EnvironmentTransport.bind env "j" i))).isSome = true :=
  recursive_certified _ offset ctx cursors nonempty (iteration_scope env i inside)
    valid resources names gadgets fuel

#verify_clean scope_accepted
#verify_clean scope_generated
#verify_clean iteration_scope
#verify_clean accepted
#verify_clean state_unchanged
#verify_clean cursor_unchanged
#verify_clean conditions
#verify_clean emitted
#verify_clean actual_band
#verify_clean replay_accepted
#verify_clean old_scalar_path_refused
#verify_clean missing_scope_refused
#verify_clean guarded_family_refused
#verify_clean recursive_accepted
#verify_clean recursive_records_unchanged
#verify_clean recursive_resources_unchanged
#verify_clean recursive_certified
#verify_clean recursive_iteration_certified

end FormalRV.CompilerExportTests.ScopedFamilyConsumers
