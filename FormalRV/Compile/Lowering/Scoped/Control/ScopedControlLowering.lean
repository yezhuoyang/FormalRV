import FormalRV.Compile.Lowering.Scoped.ScopedGuardReturn

/-!
# Record-aware lowering through sequences and runtime guards

This module defines the record-aware compiler that recurses through sequences and retained runtime
guards: `lower` builds the derivation `Lowered`, with `pack` and `guarded` forming the emitted
syntax and `Lowered.tree`, `Lowered.budget` and `Lowered.execute` its target. Guard selectors carry
their producer's origin, and guard exits weaken only new exports (`sequence_ports`, `Lowered.ports`,
`Lowered.records`, `Lowered.allocated`, `Lowered.imports`).
-/

namespace FormalRV.Compile.ScopedControlLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Band)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State Output)
open LocalLowering (Config)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

def pack (instructions : List Prog) : Prog := instructions.foldr Prog.seq .skip

def guarded (before : State) (pair : Band × Nat) (body : Output) : Output :=
  ⟨ScopedGuardReturn.close before body.after,
    [.guard [.bits .cRec pair.1 pair.2] (pack body.instructions)]⟩

inductive Lowered : Config → Nat → State → QParamPPMAST → Output → Type where
  | sequence (body : ScopedSequenceRecords.Lowered cfg depth before source output) :
      Lowered cfg depth before source output
  | seq (left : Lowered cfg depth before first a) (right : Lowered cfg depth a.after second b) :
      Lowered cfg depth before (.app first second) ⟨b.after, a.instructions ++ b.instructions⟩
  | guard {before : State} {site : CSite} {index : IdxExpr} {pair : Band × Nat}
      {source : QParamPPMAST} {output : Output}
      (indexed : SourceIndex.lower site.idx = some index)
      (selected : ScopedRecordOrigins.resolve site.reg index before.records.exports =
        .ok (some pair)) (body : Lowered cfg depth before source output) :
      Lowered cfg depth before (.cond site source) (guarded before pair output)
  | embed (indexed : SourceIndex.lower sourceOffset = some index)
      (body : Lowered (cfg.embedded index) depth before source output) :
      Lowered cfg depth before (.embed sourceOffset source) output

def lower (cfg : Config) (depth : Nat) (before : State) (source : QParamPPMAST) :
    Except Unit (Σ output : Output, Lowered cfg depth before source output) :=
  match source with
  | .embed sourceOffset source =>
      match indexed : SourceIndex.lower sourceOffset with
      | none => .error ()
      | some index => do
          let body ← lower (cfg.embedded index) depth before source
          return ⟨_, .embed indexed body.2⟩
  | .app first second => do
      let left ← lower cfg depth before first
      let right ← lower cfg depth left.1.after second
      return ⟨_, .seq left.2 right.2⟩
  | .cond site (.frameP factors) => do
      let body ← ScopedSequenceRecords.lower cfg depth before (.cond site (.frameP factors))
      return ⟨_, .sequence body.2⟩
  | .cond site source =>
      match indexed : SourceIndex.lower site.idx with
      | none => .error ()
      | some index =>
          match selected : ScopedRecordOrigins.resolve site.reg index before.records.exports with
          | .error message => .error message
          | .ok none => .error ()
          | .ok (some pair) => do
              let body ← lower cfg depth before source
              return ⟨_, .guard (pair := pair) indexed selected body.2⟩
  | source => do
      let body ← ScopedSequenceRecords.lower cfg depth before source
      return ⟨_, .sequence body.2⟩

def Lowered.tree (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    GuardedTargetExecution.Action :=
  match d with
  | .sequence body => body.tree offset above env
  | .embed _ body => body.tree offset above env
  | .seq a b => TargetContinuation.attach (a.tree offset above env) (b.tree offset above env)
  | @Lowered.guard _ _ _ _ _ pair _ _ _ _ body =>
      .seq (.guard [((ScopedRecordOrigins.movePair offset.record above pair).1.at env)]
        (body.tree offset above env)) .skip

def Lowered.budget (d : Lowered cfg depth before source output) : Nat :=
  match d with
  | .sequence body => body.budget
  | .embed _ body => body.budget
  | .seq a b => a.budget + b.budget
  | .guard _ _ body => body.budget + 2

def Lowered.execute (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (cursors : List Cursor) : List Cursor :=
  match d with
  | .sequence body => cursors.map (body.execute offset above env)
  | .embed _ body => body.execute offset above env cursors
  | .seq a b => b.execute offset above env (a.execute offset above env cursors)
  | .guard _ _ body => body.execute offset above env cursors ++
      cursors.map (fun c ↦ DynamicPreparationMatch.reserve c
        (GuardedExecutionSimulation.reservations (body.tree offset above env)))

def Lowered.Conditions (d : Lowered cfg depth before source output) (env : Environment)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (decls : List (String × String × Nat)) : Prop :=
  match d with
  | .sequence body => body.Conditions env offset above decls
  | .embed _ body => body.Conditions env offset above decls
  | .seq a b => a.Conditions env offset above decls ∧ b.Conditions env offset above decls
  | .guard _ _ body => body.Conditions env offset above decls

theorem sequence_ports (d : ScopedSequenceRecords.Lowered cfg depth before source output) :
    ∃ newer, output.after.position.bindings.ports = newer ++ before.position.bindings.ports := by
  induction d with
  | nop | conditional | familyConditional => exact ⟨[], rfl⟩
  | leaf result plain => exact ⟨_, ScopedCursorContext.result_ports result depth⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.ports (d : Lowered cfg depth before source output) :
    ∃ newer, output.after.position.bindings.ports = newer ++ before.position.bindings.ports := by
  induction d with
  | sequence body => exact sequence_ports body
  | embed indexed body ih => exact ih
  | guard => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.records (d : Lowered cfg depth before source output) :
    ∃ newer, output.after.records.exports = newer ++ before.records.exports := by
  induction d with
  | sequence body => exact body.record_suffix
  | embed indexed body ih => exact ih
  | guard => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.allocated (d : Lowered cfg depth before source output)
    (valid : ScopedAllocationContext.Allocated env above depth before.position.bindings) :
    ScopedAllocationContext.Allocated env above depth output.after.position.bindings := by
  induction d with
  | sequence body => exact body.allocated valid
  | embed indexed body ih => exact ih valid
  | guard indexed selected body ih =>
      obtain ⟨_, shape⟩ := body.ports
      exact ScopedGuardReturn.allocated (ih valid) shape
  | seq a b ia ib => exact ib (ia valid)

theorem Lowered.imports (d : Lowered cfg depth before source output)
    (valid : OriginAllocationLedger.Imports env above offset before.position.bindings.ledger)
    (fresh : above < depth) :
    OriginAllocationLedger.Imports env above offset output.after.position.bindings.ledger := by
  induction d with
  | sequence body => exact ScopedResourceContext.imports body valid fresh
  | embed indexed body ih => exact ih valid fresh
  | guard indexed selected body ih => exact ih valid fresh
  | seq a b ia ib => exact ib (ia valid fresh) fresh

#verify_clean sequence_ports
#verify_clean Lowered.ports
#verify_clean Lowered.records
#verify_clean Lowered.allocated
#verify_clean Lowered.imports

end FormalRV.Compile.ScopedControlLowering
