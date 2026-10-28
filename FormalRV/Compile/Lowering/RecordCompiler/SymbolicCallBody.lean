import FormalRV.Compile.Lowering.RecordCompiler.SymbolicCallEntry
import FormalRV.Compile.Lowering.RecordCompiler.DeclaredRecordCompilerCertificate
import FormalRV.Compile.Lowering.RecordCompiler.RecursiveRecordCompiler

/-!
# Static callee result for every caller environment

This module shows that one static callee result supports every caller and parameter environment: `generate`
produces a `Result`, and `Result.histories` gives its histories under `Result.environment` and
`Result.context`. Its resource bases are administrative variables, not frozen semantic values. The linked body
interface also permits retained calls once a recursive body compiler constructs their receipts.
-/

namespace FormalRV.Compile.SymbolicCallBody

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr idxVar)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CallEntryState (config bases state)
open SymbolicCallEntry (offsets)

structure Result (cfg : LocalLowering.Config) (above depth serial : Nat)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (name : String)
    (args : List GExpr) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) where
  entry : CallEntryAdmission.Result gadgets name args
  output : RecordContextLowering.Output
  body : DeclaredRecordCompilerCertificate.Receipt (config cfg) [] offsets above depth gadgets
    decls serial state entry.gadget.body output targetGadgets

def generate (cfg : LocalLowering.Config) (above depth serial : Nat)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (name : String)
    (args : List GExpr) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget) :
    Option (Result cfg above depth serial gadgets decls name args targetGadgets) := do
  let entry ← CallEntryAdmission.admit gadgets name args
  let body ← RecursiveRecordCompiler.lower (config cfg) [] offsets above depth serial state
    gadgets decls entry.gadget.body
  return ⟨entry, body.1, DeclaredRecordCompilerCertificate.ofReceipt body.2 targetGadgets⟩

def Result.environment (r : Result cfg above depth serial gadgets decls name args targetGadgets)
    (offset : ProgramRelocation.Offsets) (before : ScopedSequenceRecords.State)
    (env : Environment) : Environment :=
  CallConvention.environment env r.entry.gadget.params r.entry.actuals.target
    (bases cfg offset before)

def Result.context (r : Result cfg above depth serial gadgets decls name args targetGadgets)
    (offset : ProgramRelocation.Offsets) (before : ScopedSequenceRecords.State)
    (env : Environment) (ctx : Instrument.Context) : Instrument.Context :=
  CallEntryContext.inside ctx env (bases cfg offset before) r.entry.gadget args

theorem Result.histories (r : Result cfg above depth serial gadgets decls name args targetGadgets)
    (offset : ProgramRelocation.Offsets) (before : ScopedSequenceRecords.State)
    (env : Environment) (declared : env.dataFamily = cfg.dataFamily)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d) (names : ChoiceSpine.Fresh env) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (r.body.sourceFuel (r.environment offset before env) + 1)
        ctx (.call name args (.gen (.var idxVar))))
      (DynamicPreparationMatch.spine (r.body.tree (r.environment offset before env))) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant (config cfg) offsets above
        (r.environment offset before env) (r.context offset before env ctx)
        r.output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant (config cfg)
        (r.environment offset before env) offsets r.output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension (r.environment offset before env) state.records
          r.output.after.records initial.records final.records) ∧
      ScopedPortHistory.Branches (r.environment offset before env) offsets.logical above
        state.core.position.bindings.ports r.output.after.core.position.bindings.ports
        inputs after := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories, ports⟩ := r.body.histories
    (r.environment offset before env) declared (r.context offset before env ctx) inputs nonempty
    (fun c member ↦ SymbolicCallEntry.invariant r.entry cfg offset above env ctx before c
      (valid c member))
    (fun c member ↦ SymbolicCallEntry.floors r.entry cfg offset env before c (floors c member))
    (fun c _ ↦ CallEntryState.tracked _ c) (CallEntryState.ready _ offsets above) fresh data
    positive rounds (by simp [SymbolicSelectorRange.Holds]) (r.entry.names env _ names)
  refine ⟨after, ?_, validAfter, floorsAfter, histories, ports⟩
  exact CallEntryContext.replay gadgets _ env ctx _ name r.entry.gadget args r.entry.found
    r.entry.arity (r.entry.call_free env _) (r.entry.bodies_free env _) replay

#verify_clean generate
#verify_clean Result.histories

end FormalRV.Compile.SymbolicCallBody
