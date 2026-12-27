import FormalRV.Compile.Lowering.Walk.GuardLowering
import FormalRV.Compile.Lowering.Walk.EmbeddedContext

/-!
# Hierarchical lowering through sequences and runtime guards

This module defines recursive source-directed lowering through sequences, embeddings and retained runtime
guards: the `Output` tree with its program, action tree and budget, the executable `lower`, the derivation
`Lowered`, and `derive`, by which the compiler constructs its own derivation. Local fragments keep their
existing conditional-frame specialization. Calls, loops and other unsupported local forms are refused; this
walk does not unroll or erase control flow.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open LocalLowering (Config State)

inductive Output where
  | local (result : LocalLowering.Result)
  | seq (first second : Output)
  | guard (band : Band) (body : Output)

def Output.items : Output → List LocalLowering.Item
  | .local result => result.items
  | .seq first second => first.items ++ second.items
  | .guard _ body => body.items

def Output.program (cfg : Config) : Output → Prog
  | .local result => result.program cfg
  | .seq first second => .seq (first.program cfg) (second.program cfg)
  | .guard band body => .guard [.bits .cRec band 0] (body.program cfg)

def Output.tree (cfg : Config) (env : Environment) : Output → GuardedTargetExecution.Action
  | .local result => GuardedTargetExecution.sequence (result.actions cfg env)
  | .seq first second => TargetContinuation.attach (first.tree cfg env) (second.tree cfg env)
  | .guard band body => .seq (.guard [band.at env] (body.tree cfg env)) .skip

def Output.budget : Output → Nat
  | .local result => result.items.length + 1
  | .seq first second => first.budget + second.budget
  | .guard _ body => body.budget + 2

structure Result where
  after : State
  output : Output

def Result.summary (result : Result) : LocalLowering.Result :=
  ⟨result.after, result.output.items⟩

def lower (cfg : Config) (state : State) : QParamPPMAST → Except Unit Result
  | .embed offset body => do
      let some index := SourceIndex.lower offset | .error ()
      lower (cfg.embedded index) state body
  | .app first second =>
      match LocalLowering.lower cfg state (.app first second) with
      | .ok result => .ok ⟨result.after, .local result⟩
      | .error _ => do
          let left ← lower cfg state first
          let right ← lower cfg left.after second
          return ⟨right.after, .seq left.output right.output⟩
  | .cond site body =>
      match LocalLowering.lower cfg state (.cond site body) with
      | .ok result => .ok ⟨result.after, .local result⟩
      | .error _ => do
          let some index := SourceIndex.lower site.idx | .error ()
          let some band ← SymbolicRecordLookup.resolve site.reg index state.bindings.records
            | .error ()
          let inside ← lower cfg state body
          return ⟨LocalLowering.closeGuard state inside.after, .guard band inside.output⟩
  | program => match LocalLowering.lower cfg state program with
      | .ok result => .ok ⟨result.after, .local result⟩
      | .error _ => .error ()

inductive Lowered : Config → State → QParamPPMAST → Result → Type where
  | local (accepted : LocalLowering.lower cfg state program = .ok result) :
      Lowered cfg state program ⟨result.after, .local result⟩
  | seq (left : Lowered cfg state first a) (right : Lowered cfg a.after second b) :
      Lowered cfg state (.app first second) ⟨b.after, .seq a.output b.output⟩
  | guard (indexed : SourceIndex.lower site.idx = some index)
      (selected : SymbolicRecordLookup.resolve site.reg index state.bindings.records =
        .ok (some band)) (inside : Lowered cfg state body result) :
      Lowered cfg state (.cond site body)
        ⟨LocalLowering.closeGuard state result.after, .guard band result.output⟩
  | embed (indexed : SourceIndex.lower offset = some index)
      (inside : Lowered (cfg.embedded index) state body result) :
      Lowered cfg state (.embed offset body) result

/-- The recursive compiler constructs its own lowering derivation. -/
noncomputable def derive (cfg : Config) (state : State) (program : QParamPPMAST) (result : Result)
    (accepted : lower cfg state program = .ok result) : Lowered cfg state program result := by
  induction program generalizing cfg state result
  case embed offset body bodyIH =>
    cases hi : SourceIndex.lower offset with
    | none => simp [lower, hi] at accepted
    | some index =>
        apply Lowered.embed hi
        exact bodyIH (cfg.embedded index) state result (by simpa [lower, hi] using! accepted)
  case app first second firstIH secondIH =>
    cases hl : LocalLowering.lower cfg state (.app first second)
    case ok output =>
      have equal : result = ⟨output.after, .local output⟩ := by
        simpa only [lower, hl, Except.ok.injEq] using! accepted.symm
      subst result
      exact .local hl
    cases ha : lower cfg state first with
    | error error => simp [lower, hl, ha, Except.bind, Bind.bind] at accepted
    | ok a =>
        cases hb : lower cfg a.after second with
        | error error => simp [lower, hl, ha, hb, Except.bind, Bind.bind] at accepted
        | ok b =>
            have equal : result = ⟨b.after, .seq a.output b.output⟩ := by
              simpa [lower, hl, ha, hb, Except.bind, Bind.bind, Except.pure, Pure.pure]
                using! accepted.symm
            subst result
            exact .seq (firstIH cfg state a ha) (secondIH cfg a.after b hb)
  case cond site body bodyIH =>
    cases hl : LocalLowering.lower cfg state (.cond site body)
    case ok output =>
      have equal : result = ⟨output.after, .local output⟩ := by
        simpa only [lower, hl, Except.ok.injEq] using! accepted.symm
      subst result
      exact .local hl
    cases hi : SourceIndex.lower site.idx with
    | none => simp [lower, hl, hi] at accepted
    | some index =>
        cases hs : SymbolicRecordLookup.resolve site.reg index state.bindings.records with
        | error error => simp [lower, hl, hi, hs, Except.bind, Bind.bind] at accepted
        | ok selected =>
            cases selected with
            | none => simp [lower, hl, hi, hs, Except.bind, Bind.bind] at accepted
            | some band =>
                cases hb : lower cfg state body with
                | error error => simp [lower, hl, hi, hs, hb, Except.bind, Bind.bind] at accepted
                | ok inside =>
                    have equal : result =
                        ⟨LocalLowering.closeGuard state inside.after,
                          .guard band inside.output⟩ := by
                      simpa [lower, hl, hi, hs, hb, Except.bind, Bind.bind,
                        Except.pure, Pure.pure] using! accepted.symm
                    subst result
                    exact .guard hi hs (bodyIH cfg state inside hb)
  all_goals
    simp only [lower] at accepted
    split at accepted
    · rename_i output hl
      have equal : result = ⟨output.after, .local output⟩ := Except.ok.inj accepted.symm
      subst result
      exact .local hl
    · cases accepted

#verify_clean derive

end FormalRV.Compile.HierarchicalLowering
