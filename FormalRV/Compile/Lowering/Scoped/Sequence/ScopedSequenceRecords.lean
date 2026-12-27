import FormalRV.Compile.Lowering.Scoped.ScopedConditional
import FormalRV.Compile.Lowering.Scoped.ScopedFamilyConditional

/-!
# Record-aware scoped sequence walk

The scoped sequence compiler carries its generated record-origin context into each following conditional. This
module defines its `State`, `Output`, derivation `Lowered`, and the executable `lower` and `lowerWithScope`;
the dependent state rules out a detached selector history, and `Plain` keeps depth-zero conditional leaves out
of the ordinary-leaf constructor. `Lowered.record_suffix`, `leaf_tracked`, `Lowered.executeRecords` and
`Lowered.tracked` give the record facts.
-/

namespace FormalRV.Compile.ScopedSequenceRecords

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog)
open LocalLowering (Config Op)
open TranslationValidation (Environment)
open ScopedRecordContext (Context Tracks)

structure State where
  position : ScopedSequenceLowering.State
  records : Context position.bindings.records

structure Output where
  after : State
  instructions : List Prog

def Plain : Op → Prop
  | .conditional _ _ => False
  | _ => True

instance (op : Op) : Decidable (Plain op) := by cases op <;> unfold Plain <;> infer_instance

def returned (depth : Nat) (before : State)
    (result : ScopedLeafEmission.Result cfg before.position.bindings
      before.position.position source) :
    Output :=
  ⟨⟨⟨result.bindings depth, result.after⟩, ScopedRecordContext.leaf depth result before.records⟩,
    result.instructions⟩

inductive Lowered (cfg : Config) (depth : Nat) : State → QParamPPMAST → Output → Type where
  | nop (before) : Lowered cfg depth before .nop ⟨before, []⟩
  | leaf {before source}
      (result : ScopedLeafEmission.Result cfg before.position.bindings
        before.position.position source)
      (plain : Plain result.op) : Lowered cfg depth before source (returned depth before result)
  | conditional {before site factors}
      (result : ScopedConditional.Result cfg before.position.bindings.ports before.records.exports
        site factors) :
      Lowered cfg depth before (.cond site (.frameP factors)) ⟨before, [.stmt result.instruction]⟩
  | familyConditional (scope : List SymbolicSelectorRange.Bound) {before site factors}
      (result : ScopedFamilyConditional.Result cfg scope before.position.bindings.ports
        before.records.exports site factors) :
      Lowered cfg depth before (.cond site (.frameP factors)) ⟨before, [.stmt result.instruction]⟩
  | seq {before first second left right}
      (a : Lowered cfg depth before first left)
      (b : Lowered cfg depth left.after second right) :
      Lowered cfg depth before (.app first second)
        ⟨right.after, left.instructions ++ right.instructions⟩

def lower (cfg : Config) (depth : Nat) (before : State) (source : QParamPPMAST) :
    Except Unit (Σ output : Output, Lowered cfg depth before source output) :=
  match source with
  | .nop => .ok ⟨_, .nop before⟩
  | .app first second => do
      let left ← lower cfg depth before first
      let right ← lower cfg depth left.1.after second
      return ⟨_, .seq left.2 right.2⟩
  | .cond site (.frameP factors) => do
      let result ← ScopedConditional.lower cfg before.position.bindings.ports
        before.records.exports site factors
      return ⟨_, .conditional result⟩
  | source => do
      let result ← ScopedLeafEmission.lower cfg before.position.bindings
        before.position.position source
      if plain : Plain result.op then return ⟨_, .leaf result plain⟩ else .error ()

def lowerWithScope (cfg : Config) (scope : List SymbolicSelectorRange.Bound) (depth : Nat)
    (before : State) (source : QParamPPMAST) :
    Except Unit (Σ output : Output, Lowered cfg depth before source output) :=
  match source with
  | .app first second => do
      let left ← lowerWithScope cfg scope depth before first
      let right ← lowerWithScope cfg scope depth left.1.after second
      return ⟨_, .seq left.2 right.2⟩
  | .cond site (.frameP factors) => do
      let result ← ScopedFamilyConditional.lower cfg scope before.position.bindings.ports
        before.records.exports site factors
      return ⟨_, .familyConditional scope result⟩
  | source => lower cfg depth before source

theorem Lowered.allocated (d : Lowered cfg depth before source output)
    (valid : ScopedAllocationContext.Allocated env above depth before.position.bindings) :
    ScopedAllocationContext.Allocated env above depth output.after.position.bindings := by
  induction d with
  | nop => exact valid
  | leaf result plain => exact result.allocated valid
  | conditional result => exact valid
  | familyConditional scope result => exact valid
  | seq a b ia ib => exact ib (ia valid)

theorem Lowered.record_suffix (d : Lowered cfg depth before source output) :
    ∃ newer, output.after.records.exports = newer ++ before.records.exports := by
  induction d with
  | nop | conditional | familyConditional => exact ⟨[], rfl⟩
  | leaf result plain => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

def leafRecords (result : ScopedLeafEmission.Result cfg caller position source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (records : ExecutionSimulation.Records) : ExecutionSimulation.Records :=
  match result.op with
  | .measure target reg index => records.bind reg (env.eval index)
      (ExecutionMatch.finalPair env (RelocatedSurgerySyntax.decoded
        (ProgramRelocation.protocol offset above
          (ScopedLeafEmission.protocol cfg (ScopedRecursiveContext.entry caller position) target))))
  | _ => records

theorem leaf_tracked (result : ScopedLeafEmission.Result cfg caller position source)
    (older : Context caller.records) (offset : ProgramRelocation.Offsets) (above depth : Nat)
    (env : Environment) (records : ExecutionSimulation.Records)
    (tracked : Tracks env offset.record above older records)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Tracks env offset.record above (ScopedRecordContext.leaf depth result older)
      (leafRecords result offset above env records) := by
  cases shape : result.op with
  | measure target reg index =>
      simpa only [leafRecords, shape] using! ScopedRecordWrites.measurement result older offset
        above depth env records tracked fresh rounds target reg index shape
  | prepare species index | frame target | rotation spec | conditional band target =>
      unfold Tracks ScopedRecordContext.placed
      rw [ScopedRecordContext.leaf_exports, shape]
      simpa only [ScopedRecordContext.writes, List.map_nil, List.nil_append, leafRecords, shape]
        using! tracked

def Lowered.executeRecords (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (records : ExecutionSimulation.Records) : ExecutionSimulation.Records :=
  match d with
  | .nop _ | .conditional _ | .familyConditional _ _ => records
  | .leaf result _ => leafRecords result offset above env records
  | .seq a b => b.executeRecords offset above env (a.executeRecords offset above env records)

theorem Lowered.tracked (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (records : ExecutionSimulation.Records)
    (tracked : Tracks env offset.record above before.records records)
    (fresh : above < depth) (rounds : 0 < cfg.code.d) :
    Tracks env offset.record above output.after.records
      (d.executeRecords offset above env records) := by
  induction d generalizing records with
  | nop | conditional | familyConditional => exact tracked
  | leaf result plain =>
      exact leaf_tracked result _ offset above depth env records tracked fresh rounds
  | seq a b ia ib => exact ib (a.executeRecords offset above env records) (ia records tracked)

#verify_clean lower
#verify_clean lowerWithScope
#verify_clean Lowered.allocated
#verify_clean Lowered.record_suffix
#verify_clean leaf_tracked
#verify_clean Lowered.tracked

end FormalRV.Compile.ScopedSequenceRecords
