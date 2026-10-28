import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveRecordCorrect

/-!
# Correctness of recursive scoped lowering

This module proves `Lowered.correct`: accepted recursive scoped lowering constructs canonical sparse replay
and all returned contexts through nested choices, guards and embeddings. Intermediate histories are
conclusions. `Lowered.certifies` packages the result as replay acceptance.
-/

namespace FormalRV.Compile.ScopedRecursiveLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant boundary)
open ChoiceSpine (Fresh yesName noName)

theorem Lowered.correct (d : Lowered cfg depth serial before source output)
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
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) := by
  obtain ⟨after, replay, validAfter, floorsAfter, _⟩ := d.correct_records env ctx cursors
    nonempty valid floors allocated imports fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  exact ⟨after, replay, validAfter, floorsAfter⟩

theorem Lowered.certifies (d : Lowered cfg depth serial before source output)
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
      (∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (RelocatedSurgerySyntax.context env)
          (output.instructions.map (ProgramRelocation.program offset above)) =
            .ok (d.tree offset above env)) := by
  obtain ⟨after, replay, validAfter, floorsAfter⟩ := d.correct env ctx cursors nonempty valid floors
    allocated imports fresh data positive rounds conditions names
    (gadgets := gadgets) (fuel := fuel)
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  exact ⟨certificate, accepted, ending.symm ▸ validAfter, ending.symm ▸ floorsAfter,
    fun targetGadgets budget targetFuel enough ↦
      d.expands offset above env targetGadgets budget targetFuel enough⟩

#verify_clean Lowered.correct
#verify_clean Lowered.certifies

end FormalRV.Compile.ScopedRecursiveLowering
