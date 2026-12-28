import FormalRV.Compile.Lowering.Loops.LoopRecordOutcomes
import FormalRV.Compile.Lowering.Walk.Recursive.RecursiveChoiceCorrect
import FormalRV.Compile.Lowering.Records.RecordFamilies
import FormalRV.Compile.Lowering.Resources.SymbolicBoundWalk

/-!
# Loop-body exports and resource envelopes from recursive lowering

This module constructs a loop body's exports and four resource envelopes from accepted recursive
lowering: `lower` produces a `Result`, whose `Result.family` is the returned record family. The body
entry uses the caller's chosen local coordinate system. `Result.free`, `Result.bounds`,
`Result.records_known` and `Result.correct` give binder freedom, the envelope bounds, the known
records and the body's correctness. Relocation into iteration slots and replay of the retained outer
loop are separate obligations.
-/

namespace FormalRV.Compile.LoopBodyLowering

open FormalRV.Core
open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open LocalLowering (Config State)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)

structure Result (cfg : Config) (entry : State) (serial : Nat) (source : QParamPPMAST)
    (binder : String) (lo hi : IdxExpr) where
  body : RecursiveChoice.Result
  accepted : RecursiveChoice.lower cfg entry serial source = .ok body
  physical : BoundInterval.Certificate binder lo hi body.after.physical
  record : BoundInterval.Certificate binder lo hi body.after.record
  syndrome : BoundInterval.Certificate binder lo hi body.after.syndrome
  logical : BoundInterval.Certificate binder lo hi body.after.bindings.next

def lower (cfg : Config) (entry : State) (serial : Nat) (source : QParamPPMAST)
    (binder : String) (lo hi : IdxExpr) : Option (Result cfg entry serial source binder lo hi) :=
  match accepted : RecursiveChoice.lower cfg entry serial source with
  | .error _ => none
  | .ok body => do
      let physical ← (SymbolicBoundWalk.generate binder lo hi body.after.physical).map
        SymbolicBoundWalk.foldUpper
      let record ← (SymbolicBoundWalk.generate binder lo hi body.after.record).map
        SymbolicBoundWalk.foldUpper
      let syndrome ← (SymbolicBoundWalk.generate binder lo hi body.after.syndrome).map
        SymbolicBoundWalk.foldUpper
      let logical ← (SymbolicBoundWalk.generate binder lo hi body.after.bindings.next).map
        SymbolicBoundWalk.foldUpper
      return ⟨body, accepted, physical, record, syndrome, logical⟩

def Result.family (result : Result cfg entry serial source binder lo hi) (base : IdxExpr) :
    RecordFamilies.Family :=
  ⟨binder, lo, hi, result.record.upper, base, ChoiceContext.records entry result.body.after⟩

/-- All four slot sizes are independent of the iteration binder. -/
theorem Result.free (result : Result cfg entry serial source binder lo hi) :
    IndexScope.absent binder result.physical.upper = true ∧
    IndexScope.absent binder result.record.upper = true ∧
    IndexScope.absent binder result.syndrome.upper = true ∧
    IndexScope.absent binder result.logical.upper = true :=
  ⟨result.physical.upper_free, result.record.upper_free,
    result.syndrome.upper_free, result.logical.upper_free⟩

/-- The computed slots bound the actual compiled body at every in-range iteration. -/
theorem Result.bounds (result : Result cfg entry serial source binder lo hi)
    (vars : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i : Nat)
    (lowerBound : lo.eval vars arrays ≤ i) (upperBound : i < hi.eval vars arrays) :
    result.body.after.physical.eval (Symbolic.Env.update vars binder i) arrays ≤
        result.physical.upper.eval vars arrays ∧
    result.body.after.record.eval (Symbolic.Env.update vars binder i) arrays ≤
        result.record.upper.eval vars arrays ∧
    result.body.after.syndrome.eval (Symbolic.Env.update vars binder i) arrays ≤
        result.syndrome.upper.eval vars arrays ∧
    result.body.after.bindings.next.eval (Symbolic.Env.update vars binder i) arrays ≤
        result.logical.upper.eval vars arrays :=
  ⟨(result.physical.bounds vars arrays i lowerBound upperBound).2,
    (result.record.bounds vars arrays i lowerBound upperBound).2,
    (result.syndrome.bounds vars arrays i lowerBound upperBound).2,
    (result.logical.bounds vars arrays i lowerBound upperBound).2⟩

/-- Outcome flags are recovered from the constructed body history, including skipped writes. -/
theorem Result.records_known (result : Result cfg entry serial source binder lo hi)
    (related : ContextHistory.Relates env entry result.body.after input output history)
    (base : IdxExpr) (site : Nat) (member : site ∈ (result.family base).sites)
    (certain : ((result.family base).entry site).certain = true) :
    recordOutcome history site = true := by
  have shape := ChoiceContext.records_prefix related.records
  have bound : site < history.records.length := by
    simpa only [RecordFamilies.Family.sites, Result.family, shape, List.length_map,
      List.mem_range] using member
  have indexed : (result.family base).entry site = history.records[site].1 := by
    simp [RecordFamilies.Family.entry, Result.family, shape, bound]
  have executes := related.valid.records history.records[site] (List.getElem_mem bound)
    (by simpa only [indexed] using certain)
  simpa [recordOutcome, bound] using executes
/-- Body replay and its exported record histories are constructed together. In particular,
no externally supplied list of body export sites or branch history appears in the inputs. -/
theorem Result.correct (result : Result cfg entry serial source binder lo hi)
    (env : Environment) (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor) (base : IdxExpr)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.body.output.Conditions cfg env decls) (fresh : ChoiceSpine.Fresh env)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx entry c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.body.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.body.after c) ∧
      ∀ output ∈ after, ∃ input ∈ before, ∃ history,
        ContextHistory.Relates env entry result.body.after input output history ∧
        (result.family base).body = history.records.map Prod.fst ∧
        ∀ site ∈ (result.family base).sites,
          ((result.family base).entry site).certain = true → recordOutcome history site = true := by
  obtain ⟨after, replay, invariants, histories⟩ := RecursiveChoice.correct cfg entry serial source
    result.body result.accepted env ctx decls gadgets fuel before positive rounds conditions
    fresh nonempty valid
  refine ⟨after, replay, invariants, ?_⟩
  intro output member
  obtain ⟨input, inputMember, history, related⟩ := histories output member
  exact ⟨input, inputMember, history, related, ChoiceContext.records_prefix related.records,
    fun site member certain ↦ result.records_known related base site member certain⟩

#verify_clean lower
#verify_clean Result.free
#verify_clean Result.bounds
#verify_clean Result.records_known
#verify_clean Result.correct

end FormalRV.Compile.LoopBodyLowering