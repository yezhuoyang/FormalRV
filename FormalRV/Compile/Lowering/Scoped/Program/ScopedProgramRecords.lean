import FormalRV.Compile.Lowering.Scoped.Program.ScopedProgramLowering
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopRecursiveRecords

/-!
# Recursive record summaries of the program dispatcher

Recursive record summaries accompany the checked program dispatcher. `summary` reads the summary off a
lowering derivation, and `correct_context` and `correct` derive its history constructor by constructor from
accepted lowering; sequences compose the actual predecessor stores. The same producer supplies replay,
returned contexts and the final record execution, packaged as `certifies`.
-/

namespace FormalRV.Compile.ScopedProgramRecords

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedProgramLowering (Lowered)
open RecursiveRecordHistory (Execution)

def summary (d : Lowered cfg scope offset above depth gadgets decls serial before source output) :
    RecursiveRecordSummary.Summary :=
  match d with
  | .block _ _ => ScopedRecursiveRecordSummary.summary offset above before output.after
  | .range result _ _ _ _ _ => ScopedLoopRecursiveRecords.summary result
  | .seq left right => .seq (summary left) (summary right)

theorem correct_context (d : Lowered cfg scope offset above depth gadgets decls serial before source
    output)
    (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (inputs : List Cursor)
      (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        Execution env (summary d) initial.records final.records := by
  induction d generalizing inputs with
  | block body checked =>
      exact ScopedRecursiveRecordSummary.correct body env ctx
        inputs nonempty valid floors ready fresh data positive rounds
        (ScopedConditionAdmission.recursive_conditions body checked held) names
        (gadgets := gadgets) (fuel := fuel)
  | range result accepted indexedLo indexedHi checked hygiene =>
      obtain ⟨after, replay, _, returned⟩ := ScopedLoopLowering.correct_scoped_context result
        accepted
        env ctx _ _ indexedLo indexedHi ready data positive rounds checked hygiene held names inputs
        nonempty depth (by omega) valid floors (ready.allocated fresh) (fuel := fuel)
      obtain ⟨generated, canonical, histories⟩ := ScopedLoopRecursiveRecords.execution_context
        result
        accepted env ctx _ _ indexedLo indexedHi ready data positive rounds checked hygiene held
        names inputs nonempty valid floors (fuel := fuel)
      have same : after = generated := Option.some.inj
        ((ScopedSparseReplay.producer_after replay nonempty).symm.trans
          (ScopedSparseReplay.producer_after canonical nonempty))
      exact ⟨after, replay, fun c member ↦ (returned c member).1,
        (fun c member ↦ (returned c member).2), same.symm ▸ histories⟩
  | seq left right ia ib =>
      obtain ⟨middle, leftReplay, leftValid, leftFloors, leftHistory⟩ :=
        ia inputs nonempty valid floors ready
      obtain ⟨after, rightReplay, rightValid, rightFloors, rightHistory⟩ :=
        ib middle (leftReplay.nonempty nonempty) leftValid leftFloors (left.ready env ready fresh)
      refine ⟨after, ?_, rightValid, rightFloors, ?_⟩
      · simpa only [Lowered.tree, TargetContinuation.spine_attach, SourceComposition.expansion,
          SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
      · intro final member
        obtain ⟨previous, present, second⟩ := rightHistory final member
        obtain ⟨initial, earlier, first⟩ := leftHistory previous present
        exact ⟨initial, earlier, first.seq second⟩

theorem correct (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env) source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        Execution env (summary d) initial.records final.records := by
  exact correct_context d env (CheckedExecution.sourceContext env) inputs nonempty valid floors
    ready fresh data positive rounds held names fuel

theorem certifies
    (d : Lowered cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env
      (CheckedExecution.sourceContext env) before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs
        (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env) source)
        (d.tree env) = some certificate ∧
      PlacedAllocation.Ready env offset.logical above output.after.position.bindings ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env
        (CheckedExecution.sourceContext env) output.after c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      (∀ final ∈ certificate.after, ∃ initial ∈ inputs,
        Execution env (summary d) initial.records final.records) ∧
      ∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) output.instructions = .ok (d.tree env) := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories⟩ := correct d env inputs nonempty
    valid floors ready fresh data positive rounds held names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, d.ready env ready fresh, ending.symm ▸ validAfter,
    ending.symm ▸ floorsAfter, ending.symm ▸ histories, ?_⟩
  intro targetGadgets budget targetFuel enough
  exact TargetFuel.expand_le targetGadgets _ _ enough (Nat.zero_le targetFuel)
    (d.decoding env targetGadgets 0).expands

#verify_clean correct_context
#verify_clean correct
#verify_clean certifies

end FormalRV.Compile.ScopedProgramRecords
