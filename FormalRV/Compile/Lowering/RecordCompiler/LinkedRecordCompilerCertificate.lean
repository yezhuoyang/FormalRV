import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerCertificate
import FormalRV.Compile.Target.SparseReplayFuel

/-!
# Record-compiler receipts linked to a target gadget table

This module defines compiler receipts linked to an exact target gadget table, with separate sufficient source
and target call depths: `Receipt`, built by `ofReceipt`, with `Receipt.decoding`, `Receipt.histories_at`,
`Receipt.correct_context` and `Receipt.certifies_context`. Bounds depend on the parameter environment, so
structurally recursive gadgets are not excluded by a fixed-depth interface, and larger-fuel histories follow
from replay. The public receipts are left unchanged; retained-call lowering must construct this stronger link,
because an arbitrary target table cannot justify a retained call.
-/

namespace FormalRV.Compile.LinkedRecordCompilerCertificate

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Gadget)
open RecordContextLowering (State Output)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecursiveRecordSummary (Tracks)

structure Receipt (cfg : LocalLowering.Config) (scope : List SymbolicSelectorRange.Bound)
    (offset : ProgramRelocation.Offsets) (above depth : Nat) (gadgets : PPMGadgetEnv)
    (decls : List (String × String × Nat)) (serial : Nat) (before : State)
    (source : QParamPPMAST) (output : Output) (targetGadgets : List Gadget) where
  tree : Environment → GuardedTargetExecution.Action
  budget : Environment → Nat
  sourceFuel : Environment → Nat
  targetFuel : Environment → Nat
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
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets (sourceFuel env) ctx source)
      (DynamicPreparationMatch.spine (tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after
  decoded (env : Environment) (fuel : Nat) (enough : targetFuel env ≤ fuel) :
    Nonempty (TargetComposition.Derivation targetGadgets (budget env) fuel
      (CheckedExecution.targetContext env) output.instructions (tree env))

/-- Existing call-free compiler receipts embed without changing their public interface. -/
def ofReceipt
    (d : RecordCompilerCertificate.Receipt cfg scope offset above depth gadgets decls serial
      before source output) (targetGadgets : List Gadget) :
    Receipt cfg scope offset above depth gadgets decls serial before source output
      targetGadgets where
  tree := d.tree
  budget := fun _ ↦ d.budget
  sourceFuel := fun _ ↦ 0
  targetFuel := fun _ ↦ 0
  ports := d.ports
  ordered := d.ordered
  ready := d.ready
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names := d.histories env ctx inputs nonempty valid floors tracked ready fresh data positive
        rounds held names 0
  decoded env fuel _ := d.decoded env targetGadgets fuel

noncomputable def Receipt.decoding
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output
      targetGadgets) (env : Environment) (fuel : Nat) (enough : d.targetFuel env ≤ fuel) :
    TargetComposition.Derivation targetGadgets (d.budget env) fuel
      (CheckedExecution.targetContext env) output.instructions (d.tree env) :=
  Classical.choice (d.decoded env fuel enough)

theorem Receipt.histories_at
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output
      targetGadgets) (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (fuel : Nat) (enough : d.sourceFuel env ≤ fuel) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ final ∈ after, ∃ initial ∈ inputs,
        RecursiveRecordExtension.Extension env before.records output.after.records
          initial.records final.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after := by
  obtain ⟨after, replay, finalValid, finalFloors, extensions, ports⟩ := d.histories env ctx inputs
    nonempty valid floors tracked ready fresh data positive rounds held names
  have stable := SourceFuel.expand_le gadgets ctx source
    (SparseReplayFuel.replay replay nonempty) enough
  exact ⟨after, stable.symm ▸ replay, finalValid, finalFloors, extensions, ports⟩

theorem Receipt.correct_context (d : Receipt cfg scope offset above depth gadgets decls serial
    before source output targetGadgets) (env : Environment) (ctx : Instrument.Context)
    (inputs : List Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (fuel : Nat) (enough : d.sourceFuel env ≤ fuel) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after.core c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after.core c) ∧
      (∀ c ∈ after, Tracks env output.after.records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above before.core.position.bindings.ports
        output.after.core.position.bindings.ports inputs after := by
  obtain ⟨after, replay, finalValid, finalFloors, histories, ports⟩ :=
    d.histories_at env ctx inputs nonempty valid floors tracked ready fresh data
      positive rounds held names fuel enough
  refine ⟨after, replay, finalValid, finalFloors, ?_, ports⟩
  intro final member
  obtain ⟨initial, present, extension⟩ := histories final member
  exact extension.tracks (tracked initial present)

theorem Receipt.certifies_context
    (d : Receipt cfg scope offset above depth gadgets decls serial before source output
      targetGadgets)
    (env : Environment) (ctx : Instrument.Context) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before.core c)
    (tracked : ∀ c ∈ inputs, Tracks env before.records c.records)
    (ready : PlacedAllocation.Ready env offset.logical above before.core.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (fuel : Nat) (enough : d.sourceFuel env ≤ fuel) :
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
      ∀ budget targetFuel, d.budget env ≤ budget → d.targetFuel env ≤ targetFuel →
        GuardedTargetExecution.expand targetGadgets budget targetFuel
          (CheckedExecution.targetContext env) output.instructions = .ok (d.tree env) := by
  obtain ⟨after, replay, validAfter, floorsAfter, trackedAfter, ports⟩ := d.correct_context env ctx
    inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel enough
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay nonempty)
  refine ⟨certificate, accepted, d.ready env ready fresh, ending.symm ▸ validAfter,
    ending.symm ▸ floorsAfter, ending.symm ▸ trackedAfter, ending.symm ▸ ports, ?_⟩
  intro budget targetFuel enoughBudget enoughFuel
  exact TargetFuel.expand_le targetGadgets _ _ enoughBudget enoughFuel
    (d.decoding env (d.targetFuel env) (Nat.le_refl _)).expands

#verify_clean ofReceipt
#verify_clean Receipt.decoding
#verify_clean Receipt.histories_at
#verify_clean Receipt.correct_context
#verify_clean Receipt.certifies_context

end FormalRV.Compile.LinkedRecordCompilerCertificate
