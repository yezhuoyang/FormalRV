import FormalRV.Compile.Lowering.RecordCompiler.LinkedRecordCompilerCertificate
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveCallReturn

/-!
# Caller record returns from a linked body receipt

This module derives caller record returns from the accepted linked body receipt (`generate`,
`histories`); no execution history or per-iteration writes are additional inputs. Full resource and
port call return and emitted-call linking are separate from this record component.
-/

namespace FormalRV.Compile.LinkedCallRecordReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LinkedRecordCompilerCertificate (Receipt)
open RecursiveRecordSummary (Summary Tracks)

/-- The check depends only on the actual lowered summaries and simultaneous call actuals. -/
def generate
    (_ : Receipt cfg scope offset above depth gadgets decls serial before source output
      targetGadgets)
    (args : List (String × IdxExpr)) :
    Option (RecursiveCallReturn.Certificate args before.records output.after.records) :=
  RecursiveCallReturn.generate args before.records output.after.records

theorem histories
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output
      targetGadgets)
    (returned : RecursiveCallReturn.Certificate args before.records output.after.records)
    (caller : Summary) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above
      (CallSubstitution.bind env args) ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg (CallSubstitution.bind env args)
      offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks (CallSubstitution.bind env args) before.records c.records)
    (ready : PlacedAllocation.Ready (CallSubstitution.bind env args) offset.logical above
      before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds (CallSubstitution.bind env args) scope)
    (names : ChoiceSpine.Fresh (CallSubstitution.bind env args)) (fuel : Nat)
    (enough : d.sourceFuel (CallSubstitution.bind env args) ≤ fuel) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree (CallSubstitution.bind env args))) after ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env caller (.seq caller returned.summary)
          initial.records final.records) := by
  obtain ⟨after, replay, _, _, extensions, _⟩ := d.histories_at (CallSubstitution.bind env args)
    ctx inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel enough
  refine ⟨after, replay, ?_⟩
  intro final member
  obtain ⟨initial, present, extension⟩ := extensions final member
  exact ⟨initial, present, returned.returned extension caller⟩

#verify_clean generate
#verify_clean histories

end FormalRV.Compile.LinkedCallRecordReturn
