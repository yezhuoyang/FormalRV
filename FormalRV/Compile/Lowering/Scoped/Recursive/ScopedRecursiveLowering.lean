import FormalRV.Compile.Lowering.Scoped.Choice.ScopedChoiceSyntax

/-!
# Scope-aware recursive lowering walk

This module defines a scope-aware recursive walk through parameter choices, runtime guards and embeddings: the
derivation `Lowered`, its executable `lower` and `lowerWithScope`, and the outputs `basic`, `guarded` and
`choice`. Both choice arms retain the entry bindings, and generated names advance through the full tree. The
retained target program carries the same origin-tagged contexts as its lowering receipt; `Lowered.tree`,
`Lowered.budget` and `Lowered.Conditions` describe it, and `Lowered.ports`, `Lowered.records`,
`Lowered.allocated`, `Lowered.imports` and `Lowered.ordered` give its structural facts.
-/

namespace FormalRV.Compile.ScopedRecursiveLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedSequenceRecords (State)
open LocalLowering (Config)
open ChoiceSpine (yesName noName)

structure Output where
  after : State
  instructions : List Prog
  nextName : Nat

def basic (serial : Nat) (output : ScopedSequenceRecords.Output) : Output :=
  ⟨output.after, output.instructions, serial⟩

def guarded (before : State) (pair : Band × Nat) (body : Output) : Output :=
  let result := ScopedControlLowering.guarded before pair ⟨body.after, body.instructions⟩
  ⟨result.after, result.instructions, body.nextName⟩

def choice (before : State) (serial : Nat) (guard : IdxExpr) (left right : Output) : Output :=
  ⟨ScopedChoiceContext.join before left.after right.after,
    [ScopedChoiceSyntax.loop left.instructions (yesName serial) guard,
      ScopedChoiceSyntax.loop right.instructions (noName serial) (.sub (.lit 1) guard)],
    right.nextName⟩

inductive Lowered : Config → Nat → Nat → State → QParamPPMAST → Output → Type where
  | basic (body : ScopedControlLowering.Lowered cfg depth before source output) :
      Lowered cfg depth serial before source (basic serial output)
  | seq (left : Lowered cfg depth serial before first a)
      (right : Lowered cfg depth a.nextName a.after second b) :
      Lowered cfg depth serial before (.app first second)
        ⟨b.after, a.instructions ++ b.instructions, b.nextName⟩
  | embed (indexed : SourceIndex.lower sourceOffset = some index)
      (body : Lowered (cfg.embedded index) depth serial before source output) :
      Lowered cfg depth serial before (.embed sourceOffset source) output
  | guard {cfg : Config} {depth serial : Nat} {before : State} {site : CSite}
      {index : IdxExpr} {pair : Band × Nat}
      {source : QParamPPMAST} {output : Output}
      (indexed : SourceIndex.lower site.idx = some index)
      (selected : ScopedRecordOrigins.resolve site.reg index before.records.exports =
        .ok (some pair)) (body : Lowered cfg depth serial before source output) :
      Lowered cfg depth serial before (.cond site source) (guarded before pair output)
  | familyGuard (scope : List SymbolicSelectorRange.Bound)
      {cfg : Config} {depth serial : Nat} {before : State} {site : CSite}
      {index : IdxExpr} {pair : Band × Nat} {source : QParamPPMAST} {output : Output}
      (indexed : SourceIndex.lower site.idx = some index)
      (selected : SymbolicFamilySelector.Read scope site.reg index before.records.exports
        (some pair))
      (body : Lowered cfg depth serial before source output) :
      Lowered cfg depth serial before (.cond site source) (guarded before pair output)
  | choice {cfg : Config} {depth serial : Nat} {before : State}
      {predicate : FormalRV.Shor.Program.GateLang.GPred} {guard : IdxExpr}
      {first second : QParamPPMAST} {a b : Output}
      (indexed : ProductionPredicate.lower predicate = some guard)
      (left : Lowered cfg depth (serial + 1) before first a)
      (right : Lowered cfg depth a.nextName
        (ScopedChoiceContext.secondEntry before a.after) second b) :
      Lowered cfg depth serial before (.ite predicate first second) (choice before serial guard a b)

def lower (cfg : Config) (depth serial : Nat) (before : State) (source : QParamPPMAST) :
    Except Unit (Σ output : Output, Lowered cfg depth serial before source output) :=
  match source with
  | .ite predicate first second =>
      match indexed : ProductionPredicate.lower predicate with
      | none => .error ()
      | some _guard => do
          let left ← lower cfg depth (serial + 1) before first
          let right ← lower cfg depth left.1.nextName
            (ScopedChoiceContext.secondEntry before left.1.after) second
          return ⟨_, .choice indexed left.2 right.2⟩
  | .app first second => do
      let left ← lower cfg depth serial before first
      let right ← lower cfg depth left.1.nextName left.1.after second
      return ⟨_, .seq left.2 right.2⟩
  | .embed sourceOffset source =>
      match indexed : SourceIndex.lower sourceOffset with
      | none => .error ()
      | some index => do
          let body ← lower (cfg.embedded index) depth serial before source
          return ⟨_, .embed indexed body.2⟩
  | .cond site (.frameP factors) => do
      let body ← ScopedControlLowering.lower cfg depth before (.cond site (.frameP factors))
      return ⟨_, .basic body.2⟩
  | .cond site source =>
      match indexed : SourceIndex.lower site.idx with
      | none => .error ()
      | some index =>
          match selected : ScopedRecordOrigins.resolve site.reg index before.records.exports with
          | .error message => .error message
          | .ok none => .error ()
          | .ok (some pair) => do
              let body ← lower cfg depth serial before source
              return ⟨_, .guard (pair := pair) indexed selected body.2⟩
  | source => do
      let body ← ScopedControlLowering.lower cfg depth before source
      return ⟨_, .basic body.2⟩

def lowerWithScope (cfg : Config) (scope : List SymbolicSelectorRange.Bound)
    (depth serial : Nat) (before : State) (source : QParamPPMAST) :
    Except Unit (Σ output : Output, Lowered cfg depth serial before source output) :=
  match source with
  | .ite predicate first second =>
      match indexed : ProductionPredicate.lower predicate with
      | none => .error ()
      | some _guard => do
          let left ← lowerWithScope cfg scope depth (serial + 1) before first
          let right ← lowerWithScope cfg scope depth left.1.nextName
            (ScopedChoiceContext.secondEntry before left.1.after) second
          return ⟨_, .choice indexed left.2 right.2⟩
  | .app first second => do
      let left ← lowerWithScope cfg scope depth serial before first
      let right ← lowerWithScope cfg scope depth left.1.nextName left.1.after second
      return ⟨_, .seq left.2 right.2⟩
  | .embed sourceOffset source =>
      match indexed : SourceIndex.lower sourceOffset with
      | none => .error ()
      | some index => do
          let body ← lowerWithScope (cfg.embedded index) scope depth serial before source
          return ⟨_, .embed indexed body.2⟩
  | .cond site (.frameP factors) => do
      let body ← ScopedSequenceRecords.lowerWithScope cfg scope depth before
        (.cond site (.frameP factors))
      return ⟨_, .basic (.sequence body.2)⟩
  | .cond site source =>
      match indexed : SourceIndex.lower site.idx with
      | none => .error ()
      | some index => do
          let ⟨some pair, selected⟩ ← SymbolicFamilySelector.resolve scope site.reg index
            before.records.exports | .error ()
          let body ← lowerWithScope cfg scope depth serial before source
          return ⟨_, .familyGuard scope (pair := pair) indexed selected body.2⟩
  | source => do
      let body ← ScopedSequenceRecords.lowerWithScope cfg scope depth before source
      return ⟨_, .basic (.sequence body.2)⟩

#verify_clean lowerWithScope

def loopTree (env : Environment) (name : String) (count : Nat)
    (inside : Environment → GuardedTargetExecution.Action) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range count).map
    (fun i ↦ inside (EnvironmentTransport.bind env name i)))) .skip

def Lowered.tree (d : Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    GuardedTargetExecution.Action :=
  match d with
  | .basic body => body.tree offset above env
  | .embed _ body => body.tree offset above env
  | .seq a b => TargetContinuation.attach (a.tree offset above env) (b.tree offset above env)
  | @Lowered.guard _ _ _ _ _ _ pair _ _ _ _ body =>
      .seq (.guard [((ScopedRecordOrigins.movePair offset.record above pair).1.at env)]
        (body.tree offset above env)) .skip
  | @Lowered.familyGuard _ _ _ _ _ _ _ pair _ _ _ _ body =>
      .seq (.guard [((ScopedRecordOrigins.movePair offset.record above pair).1.at env)]
        (body.tree offset above env)) .skip
  | @Lowered.choice _ _ serial _ _ indexGuard _ _ _ _ _ left right =>
      TargetContinuation.attach
        (loopTree env (yesName serial) (env.eval indexGuard) (left.tree offset above))
        (loopTree env (noName serial) (1 - env.eval indexGuard) (right.tree offset above))

def Lowered.budget (d : Lowered cfg depth serial before source output) : Nat :=
  match d with
  | .basic body => body.budget
  | .embed _ body => body.budget
  | .seq a b => a.budget + b.budget
  | .guard _ _ body => body.budget + 2
  | .familyGuard _ _ _ body => body.budget + 2
  | .choice _ a b => (a.budget + 2) + (b.budget + 2)

def Lowered.Conditions (d : Lowered cfg depth serial before source output) (env : Environment)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (decls : List (String × String × Nat)) : Prop :=
  match d with
  | .basic body => body.Conditions env offset above decls
  | .embed _ body | .guard _ _ body => body.Conditions env offset above decls
  | .familyGuard scope _ _ body =>
      SymbolicSelectorRange.Holds env scope ∧ body.Conditions env offset above decls
  | .seq a b | .choice _ a b =>
      a.Conditions env offset above decls ∧ b.Conditions env offset above decls

theorem Lowered.ports (d : Lowered cfg depth serial before source output) :
    ∃ newer, output.after.position.bindings.ports = newer ++ before.position.bindings.ports := by
  induction d with
  | basic body => exact body.ports
  | embed indexed body ih => exact ih
  | guard | familyGuard | choice => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.records (d : Lowered cfg depth serial before source output) :
    ∃ newer, output.after.records.exports = newer ++ before.records.exports := by
  induction d with
  | basic body => exact body.records
  | embed indexed body ih => exact ih
  | guard | familyGuard | choice => exact ⟨_, rfl⟩
  | seq a b ia ib =>
      obtain ⟨left, leftShape⟩ := ia
      obtain ⟨right, rightShape⟩ := ib
      exact ⟨right ++ left, by simp only [rightShape, leftShape, List.append_assoc]⟩

theorem Lowered.allocated (d : Lowered cfg depth serial before source output)
    (valid : ScopedAllocationContext.Allocated env above depth before.position.bindings) :
    ScopedAllocationContext.Allocated env above depth output.after.position.bindings := by
  induction d with
  | basic body => exact body.allocated valid
  | embed indexed body ih => exact ih valid
  | seq a b ia ib => exact ib (ia valid)
  | guard indexed selected body ih | familyGuard scope indexed selected body ih =>
      obtain ⟨_, shape⟩ := body.ports
      exact ScopedGuardReturn.allocated (ih valid) shape
  | choice indexed a b ia ib =>
      obtain ⟨_, leftShape⟩ := a.ports
      obtain ⟨_, rightShape⟩ := b.ports
      exact ScopedChoiceContext.allocated
        (ib (ScopedChoiceContext.second_allocated (ia valid) leftShape)) rightShape

theorem Lowered.imports (d : Lowered cfg depth serial before source output)
    (valid : OriginAllocationLedger.Imports env above offset before.position.bindings.ledger)
    (fresh : above < depth) :
    OriginAllocationLedger.Imports env above offset output.after.position.bindings.ledger := by
  induction d with
  | basic body => exact body.imports valid fresh
  | embed indexed body ih | guard indexed selected body ih => exact ih valid fresh
  | familyGuard scope indexed selected body ih => exact ih valid fresh
  | seq a b ia ib | choice indexed a b ia ib => exact ib (ia valid fresh) fresh

theorem Lowered.conditions_transport (d : Lowered cfg depth serial before source output)
    (same : EnvironmentTransport.Equivalent a b) :
    d.Conditions a offset above decls ↔ d.Conditions b offset above decls := by
  induction d with
  | basic body => exact same.scoped_conditions body
  | embed indexed body ih | guard indexed selected body ih => exact ih
  | familyGuard scope indexed selected body ih =>
      exact and_congr (by simp only [SymbolicSelectorRange.Holds, same.eval]) ih
  | seq a b ia ib | choice indexed a b ia ib => exact and_congr ia ib

theorem Lowered.ordered (d : Lowered cfg depth serial before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) :
    ReservationTraversal.Ordered
      (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before))
      (ScopedResourceWindows.bases env offset (ScopedResourceWindows.position output.after)) := by
  induction d with
  | basic body => exact (body.windows env offset 0).ordered
  | embed indexed body ih | guard indexed selected body ih => exact ih
  | familyGuard scope indexed selected body ih => exact ih
  | seq a b ia ib | choice indexed a b ia ib => exact ia.trans ib

#verify_clean Lowered.ports
#verify_clean Lowered.records
#verify_clean Lowered.allocated
#verify_clean Lowered.imports
#verify_clean Lowered.conditions_transport
#verify_clean Lowered.ordered

end FormalRV.Compile.ScopedRecursiveLowering
