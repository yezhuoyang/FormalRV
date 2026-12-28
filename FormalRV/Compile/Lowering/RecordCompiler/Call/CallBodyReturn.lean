import FormalRV.Compile.Lowering.RecordCompiler.Call.CallBodyConstruction
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveCallReturn

/-!
# Caller-visible record summaries of a callee body

This module generates caller-visible recursive record summaries from the actual constructed callee
body: `generate` produces a `Returning` receipt, and `Returning.histories` and `Returning.tracked`
give the returned histories and their tracking. The simultaneous substitution `bindings` includes
the five administrative bases (`bound`), and callee offsets are already placed, so returned writes
are not shifted a second time.
-/

namespace FormalRV.Compile.CallBodyReturn

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr idxVar)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)
open CallBodyConstruction (Result)

def bindings (r : Result cfg offset above depth serial env before gadgets decls name args) :
    List (String × IdxExpr) :=
  r.entry.gadget.params.zip r.entry.actuals.target ++
    ValidationTraversal.hiddenScalarFormals.zip (CallEntryState.bases cfg offset before).indices

theorem bound (r : Result cfg offset above depth serial env before gadgets decls name args) :
    CallSubstitution.bind env (bindings r) = r.environment := by
  simp only [CallSubstitution.bind, bindings, Result.environment, CallConvention.environment,
    List.map_append, List.zip_map_right]
  rfl

structure Returning (cfg : Config) (offset : ProgramRelocation.Offsets) (above depth serial : Nat)
    (env : Environment) (before : ScopedSequenceRecords.State) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) (name : String) (args : List GExpr) where
  compiled : Result cfg offset above depth serial env before gadgets decls name args
  returned : RecursiveCallReturn.Certificate (bindings compiled) CallEntryState.state.records
    compiled.output.after.records

def generate (cfg : Config) (offset : ProgramRelocation.Offsets) (above depth serial : Nat)
    (env : Environment) (before : ScopedSequenceRecords.State) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) (name : String) (args : List GExpr) :
    Option (Returning cfg offset above depth serial env before gadgets decls name args) := do
  let compiled ← CallBodyConstruction.generate cfg offset above depth serial env before gadgets
    decls name args
  let returned ← RecursiveCallReturn.generate (bindings compiled) CallEntryState.state.records
    compiled.output.after.records
  return ⟨compiled, returned⟩

theorem Returning.histories
    (r : Returning cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) (caller : RecursiveRecordSummary.Summary) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx (.call name args (.gen (.var idxVar))))
      (DynamicPreparationMatch.spine (r.compiled.body.tree r.compiled.environment)) after ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env caller (.seq caller r.returned.summary)
          initial.records final.records) := by
  obtain ⟨after, replay, _, _, extensions, _⟩ := r.compiled.histories ctx inputs nonempty valid
    floors fresh data positive rounds names fuel
  refine ⟨after, replay, ?_⟩
  intro final member
  obtain ⟨initial, present, extension⟩ := extensions final member
  exact ⟨initial, present, r.returned.returned ((bound r.compiled).symm ▸ extension) caller⟩

theorem Returning.tracked
    (r : Returning cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) (caller : RecursiveRecordSummary.Summary)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller c.records) :
    ∃ certificate, SparseReplay.certifyAll cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx (.call name args (.gen (.var idxVar))))
      (r.compiled.body.tree r.compiled.environment) = some certificate ∧
      ∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks env
        (.seq caller r.returned.summary) c.records := by
  obtain ⟨after, replay, extensions⟩ := r.histories ctx inputs nonempty valid floors fresh data
    positive rounds names fuel caller
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, ?_⟩
  intro c member
  obtain ⟨initial, present, extension⟩ := extensions c (ending ▸ member)
  exact extension.tracks (tracked initial present)

#verify_clean bound
#verify_clean generate
#verify_clean Returning.histories
#verify_clean Returning.tracked

end FormalRV.Compile.CallBodyReturn
