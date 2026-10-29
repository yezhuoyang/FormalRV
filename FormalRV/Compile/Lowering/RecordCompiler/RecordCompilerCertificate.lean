import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextProgram

/-!
# Compositional record-compiler receipt

This module defines the compositional compiler `Receipt`: its executable tree and budget accompany erased
proofs of replay, exact histories, resources and decoding (`Receipt.decoding`,
`Receipt.correct_histories_context`, `Receipt.correct_context`, `Receipt.portHistory`,
`Receipt.certifies_context`), and `ofProgram` builds one from a `RecordContextProgram` derivation. The
interface does not assume flat-record prefix growth, so it can be used recursively on both sides of a retained
loop.
-/

namespace FormalRV.Compile.RecordCompilerCertificate

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Gadget)
open RecordContextLowering (State Output)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecursiveRecordSummary (Tracks)

structure Receipt (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) (serial : Nat) (before : State)
    (source : QParamPPMAST) (output : Output) where
  tree : Environment → GuardedTargetExecution.Action
  budget : Nat
  ports : ∃ newer, output.after.core.position.bindings.ports =
    newer ++ before.core.position.bindings.ports
  ordered (env : Environment) : ReservationTraversal.Ordered
    (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before.core))
    (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position output.after.core))
  ready (env : Environment)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) :
    PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings
  histories (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after
  decoded (env : Environment) (targetGadgets : List Gadget) (fuel : Nat) :
    Nonempty (TargetComposition.Derivation targetGadgets budget fuel
      (CheckedExecution.targetContext env) output.instructions (tree env))

def ofProgram (d : RecordContextProgram.Lowered cfg scope offset above depth gadgets decls serial
    before source output) : Receipt cfg scope offset above depth gadgets decls serial before source
      output where
  tree := d.tree
  budget := d.budget
  ports := d.ports
  ordered := d.ordered
  ready := d.ready
  histories := d.correct_histories_context
  decoded env targetGadgets fuel := ⟨d.decoding env targetGadgets fuel⟩

noncomputable def Receipt.decoding
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (targetGadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation targetGadgets d.budget fuel (CheckedExecution.targetContext env)
      output.instructions (d.tree env) := Classical.choice (d.decoded env targetGadgets fuel)

theorem Receipt.correct_histories_context
    (d : Receipt cfg scope offset above depth gadgets decls serial
    before source output) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records) := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories, _⟩ := d.histories env ctx inputs
    nonempty valid floors tracked ready fresh data positive rounds held names fuel
  exact ⟨after, replay, validAfter, floorsAfter, histories⟩

theorem Receipt.correct_context (d : Receipt cfg scope offset above depth gadgets decls serial
    before source output) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ after, Tracks env output.after.records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after := by
  obtain ⟨after, replay, finalValid, finalFloors, histories, ports⟩ :=
    d.histories env ctx inputs nonempty valid floors tracked ready fresh data
      positive rounds held names fuel
  refine ⟨after, replay, finalValid, finalFloors, ?_, ports⟩
  intro final member
  obtain ⟨initial, present, extension⟩ := histories final member
  exact extension.tracks (tracked initial present)

theorem Receipt.portHistory
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat)
    (replay : SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after) :
    ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
      output.after.core.position.bindings.ports inputs after := by
  obtain ⟨actual, generated, _, _, _, ports⟩ := d.histories env ctx inputs nonempty valid floors
    tracked ready fresh data positive rounds held names fuel
  exact RecordContextPorts.same_outputs generated replay nonempty ▸ ports

theorem Receipt.certifies_context
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ certificate,
      SparseReplay.certifyAll cfg.code decls inputs (SourceExecution.expand gadgets fuel ctx source)
        (d.tree env) = some certificate ∧
      PlacedAllocation.Ready env offset.logical above output.after.core.position.bindings ∧
      (∀ c ∈ certificate.after, ScopedSparseReplay.Invariant cfg offset above env ctx
        output.after.core c) ∧
      (∀ c ∈ certificate.after,
        ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ certificate.after, Tracks env output.after.records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs certificate.after ∧
      ∀ targetGadgets budget targetFuel, d.budget ≤ budget →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) output.instructions = .ok (d.tree env) := by
  obtain ⟨after, replay, validAfter, floorsAfter, trackedAfter, ports⟩ := d.correct_context env ctx
    inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, d.ready env ready fresh, ending.symm ▸ validAfter,
    ending.symm ▸ floorsAfter, ending.symm ▸ trackedAfter, ending.symm ▸ ports, ?_⟩
  intro targetGadgets budget targetFuel enough
  exact TargetFuel.expand_le targetGadgets _ _ enough (Nat.zero_le targetFuel)
    (d.decoding env targetGadgets 0).expands

#verify_clean ofProgram
#verify_clean Receipt.decoding
#verify_clean Receipt.correct_histories_context
#verify_clean Receipt.correct_context
#verify_clean Receipt.portHistory
#verify_clean Receipt.certifies_context

end FormalRV.Compile.RecordCompilerCertificate
