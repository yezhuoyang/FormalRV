import FormalRV.Compile.Lowering.RecordCompiler.Call.CallEntryAdmission
import FormalRV.Compile.Lowering.RecordCompiler.RecursiveRecordCompiler

/-!
# Callee-body receipt from the common compiler

This module constructs a complete callee-body receipt with the common compiler: `generate` produces a
`Result`, and `Result.histories` and `Result.certifies` show that source-call replay, callee entry, output
histories and body decoding follow from the generated receipt. It is an environment-indexed proof adapter
(`Result.environment`, `Result.context`): the target here is the generated body, not the published
retained-call instruction or its caller-visible returned compiler context.
-/

namespace FormalRV.Compile.CallBodyConstruction

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr idxVar)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)
open CallEntryState (config bases frozen state empty)

structure Result (cfg : Config) (offset : ProgramRelocation.Offsets) (above depth serial : Nat)
    (env : Environment) (before : ScopedSequenceRecords.State) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) (name : String) (args : List GExpr) where
  entry : CallEntryAdmission.Result gadgets name args
  output : RecordContextLowering.Output
  body : RecordCompilerCertificate.Receipt (config cfg) []
    (frozen env (bases cfg offset before)) above depth gadgets decls serial state
    entry.gadget.body output

def generate (cfg : Config) (offset : ProgramRelocation.Offsets) (above depth serial : Nat)
    (env : Environment) (before : ScopedSequenceRecords.State) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) (name : String) (args : List GExpr) :
    Option (Result cfg offset above depth serial env before gadgets decls name args) := do
  let entry ← CallEntryAdmission.admit gadgets name args
  let body ← RecursiveRecordCompiler.lower (config cfg) []
    (frozen env (bases cfg offset before)) above depth serial state gadgets decls entry.gadget.body
  return ⟨entry, body.1, body.2⟩

def Result.environment
    (r : Result cfg offset above depth serial env before gadgets decls name args) : Environment :=
  CallConvention.environment env r.entry.gadget.params r.entry.actuals.target
    (bases cfg offset before)

def Result.context
    (r : Result cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) : Instrument.Context :=
  CallEntryContext.inside ctx env (bases cfg offset before) r.entry.gadget args

theorem Result.histories
    (r : Result cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx (.call name args (.gen (.var idxVar))))
      (DynamicPreparationMatch.spine (r.body.tree r.environment)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant (config cfg)
        (frozen env (bases cfg offset before)) above r.environment (r.context ctx)
        r.output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant (config cfg) r.environment
        (frozen env (bases cfg offset before)) r.output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension r.environment state.records r.output.after.records
          initial.records final.records) ∧
      ScopedPortHistory.Branches r.environment (frozen env (bases cfg offset before)).logical above
        state.core.position.bindings.ports
        r.output.after.core.position.bindings.ports inputs after := by
  have initial : ∀ c ∈ inputs, ScopedSparseReplay.Invariant (config cfg)
      (frozen env (bases cfg offset before)) above r.environment (r.context ctx) empty c := by
    intro c member
    exact CallEntryState.invariant cfg offset above env ctx before c r.entry.gadget args
      r.entry.actuals.target (valid c member) r.entry.actuals.lowered r.entry.base_free
      (r.entry.arguments_free env _)
  obtain ⟨after, replay, validAfter, floorsAfter, histories, ports⟩ := r.body.histories
    r.environment (r.context ctx) inputs nonempty initial
    (fun c member ↦ CallEntryState.floors cfg offset env before c _ _ (floors c member))
    (fun c _ ↦ CallEntryState.tracked r.environment c)
    (CallEntryState.ready r.environment _ above) fresh data positive rounds
    (by simp [SymbolicSelectorRange.Holds]) (r.entry.names env _ names) fuel
  refine ⟨after, ?_, validAfter, floorsAfter, histories, ports⟩
  exact CallEntryContext.replay gadgets fuel env ctx _ name r.entry.gadget args r.entry.found
    r.entry.arity (r.entry.call_free env _) (r.entry.bodies_free env _) replay

theorem Result.certifies
    (r : Result cfg offset above depth serial env before gadgets decls name args)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate, SparseReplay.certifyAll cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx (.call name args (.gen (.var idxVar))))
      (r.body.tree r.environment) = some certificate ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks r.environment
        r.output.after.records c.records) ∧
      ∀ targetGadgets targetFuel,
        GuardedTargetExecution.expand targetGadgets r.body.budget targetFuel
          (CheckedExecution.targetContext r.environment) r.output.instructions =
            .ok (r.body.tree r.environment) := by
  obtain ⟨after, replay, _, _, extensions, _⟩ := r.histories ctx inputs nonempty valid floors
    fresh data positive rounds names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, ?_, fun gs fuel ↦ (r.body.decoding _ gs fuel).expands⟩
  intro c member
  obtain ⟨initial, _, extension⟩ := extensions c (ending ▸ member)
  exact extension.tracks (CallEntryState.tracked r.environment initial)

#verify_clean generate
#verify_clean Result.histories
#verify_clean Result.certifies

end FormalRV.Compile.CallBodyConstruction
