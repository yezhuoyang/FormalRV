import FormalRV.Compile.Lowering.Loops.LoopBodyLowering
import FormalRV.Compile.Lowering.Walk.Loop.LoopReentryContext
import FormalRV.Compile.Lowering.Walk.SparseSourceEffects

/-!
# Re-entry context of an accepted loop body

This module proves `correct`: accepted loop-body lowering constructs the joint context of the next boundary.
Inferred source `effects`, sparse replay and reconstructed histories are combined here, and none is a
caller-supplied receipt. Binder transport and relocation to the next iteration remain separate operations.
-/

namespace FormalRV.Compile.LoopBodyReentry

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)
open LoopBodyLowering (Result recordOutcome)

def effects (gadgets : PPMGadgetEnv) (source : QParamPPMAST) : SourceEffects.Flags :=
  SourceEffects.body (EffectInference.lookup (EffectInference.infer gadgets)) source

/-- Construct replay, exact body histories, exit invariants and masked re-entry in one result. -/
theorem correct (result : Result cfg entry serial source binder lo hi)
    (env : Environment) (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor) (base : IdxExpr)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.body.output.Conditions cfg env decls) (fresh : ChoiceSpine.Fresh env)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx entry c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.body.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.body.after c) ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx
        (LoopReentryContext.entry (effects gadgets source) entry result.body.after) c) ∧
      ∀ output ∈ after, ∃ input ∈ before, ∃ history,
        ContextHistory.Relates env entry result.body.after input output history ∧
        (result.family base).body = history.records.map Prod.fst ∧
        ∀ site ∈ (result.family base).sites,
          ((result.family base).entry site).certain = true → recordOutcome history site = true := by
  obtain ⟨after, replay, invariants, histories⟩ := result.correct env ctx decls gadgets fuel before
    base positive rounds conditions fresh nonempty valid
  refine ⟨after, replay, invariants, ?_, histories⟩
  exact LoopReentryContext.branches cfg env ctx (effects gadgets source) entry result.body.after
    result.body.after before after valid invariants (SparseSourceEffects.inferred replay)
    (ReservationTraversal.Ordered.refl _)

#verify_clean correct

end FormalRV.Compile.LoopBodyReentry
