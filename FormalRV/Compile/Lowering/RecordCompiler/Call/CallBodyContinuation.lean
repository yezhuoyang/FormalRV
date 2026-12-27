import FormalRV.Compile.Lowering.RecordCompiler.Call.CallBodyStateReturn

/-!
# Resuming the common compiler after a call return

This module resumes the common compiler from a constructed call return: `generate` produces a `Result`
(`generate_some` shows it succeeds), and `Result.histories` and `Result.certifies` compose source replay and
caller-state histories across the call boundary, with `Result.tree` the combined syntax. The callee body and
caller continuation keep separate decoding contexts, and retained-call linking is a separate obligation.
-/

namespace FormalRV.Compile.CallBodyContinuation

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr idxVar)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open CallBodyStateReturn (Checked returned)

structure Result (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (above depth serial : Nat) (env : Environment) (before : RecordContextLowering.State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (name : String)
    (args : List GExpr) (rest : QParamPPMAST) where
  call : Checked cfg offset above depth serial env before.core gadgets decls name args
  output : RecordContextLowering.Output
  continuation : RecordCompilerCertificate.Receipt cfg [] offset above depth gadgets decls
    (serial + 1) (returned call.result before.records) rest output

def generate (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets)
    (above depth serial : Nat) (env : Environment) (before : RecordContextLowering.State)
    (gadgets : PPMGadgetEnv) (decls : List (String × String × Nat)) (name : String)
    (args : List GExpr) (rest : QParamPPMAST) :
    Option (Result cfg offset above depth serial env before gadgets decls name args rest) := do
  let call ← CallBodyStateReturn.generate cfg offset above depth serial env before.core gadgets
    decls name args
  let continuation ← RecursiveRecordCompiler.lower cfg [] offset above depth
    (serial + 1) (returned call.result before.records) gadgets decls rest
  return ⟨call, continuation.1, continuation.2⟩

theorem generate_some {before : RecordContextLowering.State}
    (call : Checked cfg offset above depth serial env before.core gadgets decls name args)
    (tail : Σ output : RecordContextLowering.Output,
      RecordCompilerCertificate.Receipt cfg [] offset above depth gadgets decls (serial + 1)
        (returned call.result before.records) rest output)
    (callAccepted : CallBodyStateReturn.generate cfg offset above depth serial env before.core
      gadgets decls name args = some call)
    (tailAccepted : RecursiveRecordCompiler.lower cfg [] offset above depth (serial + 1)
      (returned call.result before.records) gadgets decls rest = some tail) :
    generate cfg offset above depth serial env before gadgets decls name args rest =
      some ⟨call, tail.1, tail.2⟩ := by
  simp [generate, callAccepted, tailAccepted]

def Result.tree
    (r : Result cfg offset above depth serial env before gadgets decls name args rest) :
    GuardedTargetExecution.Action := TargetContinuation.attach
      (r.call.result.compiled.body.tree r.call.result.compiled.environment)
      (r.continuation.tree env)

theorem Result.histories
    (r : Result cfg offset above depth serial env before gadgets decls name args rest)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx
        (.app (.call name args (.gen (.var idxVar))) rest))
      (DynamicPreparationMatch.spine r.tree) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx r.output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset r.output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records r.output.after.records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        r.output.after.core.position.bindings.ports inputs after := by
  obtain ⟨middle, leftReplay, leftValid, leftFloors, leftTracked, leftPorts⟩ :=
    CallBodyStateReturn.histories r.call.result ctx inputs nonempty valid floors fresh data
      positive rounds names fuel before.records r.call.localPorts
  obtain ⟨after, rightReplay, rightValid, rightFloors, rightTracked, rightPorts⟩ :=
    r.continuation.histories env ctx middle (leftReplay.nonempty nonempty) leftValid leftFloors
      (by
        intro c member
        obtain ⟨initial, present, extension⟩ := leftTracked c member
        exact extension.tracks (tracked initial present))
      (CallBodyStateReturn.ready r.call.result.compiled fresh r.call.localPorts ready)
      fresh data positive rounds (by simp [SymbolicSelectorRange.Holds]) names (fuel + 1)
  refine ⟨after, ?_, rightValid, rightFloors, ?_, leftPorts.trans rightPorts⟩
  · simpa only [Result.tree, TargetContinuation.spine_attach, SourceComposition.expansion,
      SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay
  · intro final member
    obtain ⟨middle, present, second⟩ := rightTracked final member
    obtain ⟨initial, initialMember, first⟩ := leftTracked middle present
    exact ⟨initial, initialMember, first.trans second⟩

theorem Result.certifies
    (r : Result cfg offset above depth serial env before gadgets decls name args rest)
    (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    PlacedAllocation.Ready env offset.logical above r.output.after.core.position.bindings ∧
    ∃ certificate, SparseReplay.certifyAll cfg.code decls inputs
      (SourceExecution.expand gadgets (fuel + 1) ctx
        (.app (.call name args (.gen (.var idxVar))) rest)) r.tree = some certificate ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env ctx
        r.output.after.core c) ∧
      (∀ c ∈ certificate.after, ScopedResourceContext.Invariant cfg env offset
        r.output.after.core c) ∧
      (∀ c ∈ certificate.after, RecursiveRecordSummary.Tracks env r.output.after.records
        c.records) := by
  obtain ⟨after, replay, finalValid, finalFloors, extensions, _⟩ := r.histories ctx inputs nonempty
    valid floors tracked ready fresh data positive rounds names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨r.continuation.ready env
    (CallBodyStateReturn.ready r.call.result.compiled fresh r.call.localPorts ready) fresh,
    certificate, accepted, ?_, ?_, ?_⟩
  · exact fun c member ↦ finalValid c (ending ▸ member)
  · exact fun c member ↦ finalFloors c (ending ▸ member)
  · intro c member
    obtain ⟨initial, present, extension⟩ := extensions c (ending ▸ member)
    exact extension.tracks (tracked initial present)

#verify_clean generate
#verify_clean generate_some
#verify_clean Result.histories
#verify_clean Result.certifies

end FormalRV.Compile.CallBodyContinuation
