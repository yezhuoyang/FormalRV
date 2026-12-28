import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveHistoryCorrect
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseRecordHistory

/-!
# Exact record extensions of recursive scoped lowering

The common recursive correctness induction `Lowered.correct_records` additionally constructs exact
record extensions. The incoming store remains fixed through sequences, embeddings, both kinds of
runtime guards, and parameter choices. No body write history is an input to this theorem.
`Lowered.records_of_replay` and `Lowered.certifies_records` restate it for a given replay and as a
certificate.
-/

namespace FormalRV.Compile.ScopedRecursiveLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant boundary)
open ChoiceSpine (Fresh yesName noName)

theorem Lowered.correct_records (d : Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : Fresh env) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedRecordHistory.Branches env offset.record above before.records.exports
        output.after.records.exports cursors after := by
  obtain ⟨after, replay, validAfter, floorsAfter, records, _⟩ := d.correct_histories env ctx cursors
    nonempty valid floors allocated imports fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  exact ⟨after, replay, validAfter, floorsAfter, records⟩

theorem Lowered.records_of_replay (d : Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : Fresh env)
    (replay : SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after) :
    ScopedRecordHistory.Branches env offset.record above before.records.exports
      output.after.records.exports cursors after := by
  obtain ⟨generated, canonical, _, _, histories⟩ := d.correct_records env ctx cursors nonempty
    valid floors allocated imports fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  have same : after = generated := Option.some.inj
    ((ScopedSparseReplay.producer_after replay nonempty).symm.trans
      (ScopedSparseReplay.producer_after canonical nonempty))
  exact same.symm ▸ histories

theorem Lowered.certifies_records (d : Lowered cfg depth serial before source output)
    (env : Environment) (ctx : Instrument.Context) (cursors : List Cursor)
    (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : Fresh env) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls cursors
        (SourceExecution.expand gadgets fuel ctx source) (d.tree offset above env) =
          some certificate ∧
      (∀ c ∈ certificate.after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedRecordHistory.Branches env offset.record above before.records.exports
        output.after.records.exports cursors certificate.after ∧
      (∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env)
          (output.instructions.map (ProgramRelocation.program offset above)) =
            .ok (d.tree offset above env)) := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories⟩ := d.correct_records env ctx cursors
    nonempty valid floors allocated imports fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  exact ⟨certificate, accepted, ending.symm ▸ validAfter, ending.symm ▸ floorsAfter,
    ending.symm ▸ histories, fun targetGadgets budget targetFuel enough ↦
      d.expands offset above env targetGadgets budget targetFuel enough⟩

#verify_clean Lowered.correct_records
#verify_clean Lowered.records_of_replay
#verify_clean Lowered.certifies_records

end FormalRV.Compile.ScopedRecursiveLowering
