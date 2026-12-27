import FormalRV.Compile.Lowering.Walk.Choice.ChoiceSpine

/-!
# Recursive parameter-choice lowering

This module defines lowering of recursive parameter-choice arms: the `Output` tree with its program, action
tree, budget and conditions, the executable `lower`, the derivation `Lowered` and its constructor `derive`.
Both arms compile against the incoming bindings and successive allocation bands; nested choices receive
successive names and retain their loops. Embeddings recurse through choices; runtime guards without choices
use the hierarchical compiler. General loops, retained calls and recursive choices under runtime guards are
unsupported. `Output.decoding` with `loop_decoding` decodes the output, and `Lowered.ordered`,
`Output.conditions_transport`, `fresh_transport`, `Output.tree_embedded` and `selected_spine` give its
structural and transport facts.
-/

namespace FormalRV.Compile.RecursiveChoice

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Gadget Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open LocalLowering (Config State bases)
open ChoiceSpine (Fresh yesName noName)

inductive Output where
  | local (result : HierarchicalLowering.Result)
  | seq (first second : Output)
  | choice (serial : Nat) (guard : IdxExpr) (first second : Output)
  | guard (band : Band) (body : Output)

def Output.program (cfg : Config) : Output → Prog
  | .local result => result.output.program cfg
  | .seq first second => .seq (first.program cfg) (second.program cfg)
  | .guard band body => .guard [.bits .cRec band 0] (body.program cfg)
  | .choice serial predicate first second =>
      .seq (.forRange (yesName serial) (.lit 0) predicate (first.program cfg))
        (.forRange (noName serial) (.lit 0) (.sub (.lit 1) predicate) (second.program cfg))

def loopTree (env : Environment) (name : String) (count : Nat)
    (inside : Environment → GuardedTargetExecution.Action) : GuardedTargetExecution.Action :=
  .seq (GuardedTargetExecution.sequence ((List.range count).map
    (fun i ↦ inside (EnvironmentTransport.bind env name i)))) .skip

def Output.tree (cfg : Config) (env : Environment) : Output → GuardedTargetExecution.Action
  | .local result => result.output.tree cfg env
  | .seq first second => TargetContinuation.attach (first.tree cfg env) (second.tree cfg env)
  | .guard band body => .seq (.guard [band.at env] (body.tree cfg env)) .skip
  | .choice serial predicate first second =>
      TargetContinuation.attach
        (loopTree env (yesName serial) (env.eval predicate) (first.tree cfg))
        (loopTree env (noName serial) (1 - env.eval predicate) (second.tree cfg))

def Output.budget : Output → Nat
  | .local result => result.output.budget
  | .seq first second => first.budget + second.budget
  | .guard _ body => body.budget + 2
  | .choice _ _ first second => (first.budget + 2) + (second.budget + 2)

def Output.Conditions (cfg : Config) (env : Environment)
    (decls : List (String × String × Nat)) : Output → Prop
  | .local result => result.summary.Conditions cfg env decls
  | .guard _ body => body.Conditions cfg env decls
  | .seq first second | .choice _ _ first second =>
      first.Conditions cfg env decls ∧ second.Conditions cfg env decls

structure Result where
  after : State
  nextName : Nat
  output : Output

def Output.items : Output → List LocalLowering.Item
  | .local result => result.output.items
  | .guard _ body => body.items
  | .seq first second | .choice _ _ first second => first.items ++ second.items

def Result.summary (result : Result) : LocalLowering.Result := ⟨result.after, result.output.items⟩

def lower (cfg : Config) (state : State) (serial : Nat) : QParamPPMAST → Except Unit Result
  | .cond site body =>
      match HierarchicalLowering.lower cfg state (.cond site body) with
      | .ok result => .ok ⟨result.after, serial, .local result⟩
      | .error _ => do
          let some index := SourceIndex.lower site.idx | .error ()
          let some band ← SymbolicRecordLookup.resolve site.reg index state.bindings.records
            | .error ()
          let inside ← lower cfg state serial body
          return ⟨LocalLowering.closeGuard state inside.after, inside.nextName,
            .guard band inside.output⟩
  | .embed offset body => do
      let some index := SourceIndex.lower offset | .error ()
      lower (cfg.embedded index) state serial body
  | .app first second => do
      let left ← lower cfg state serial first
      let right ← lower cfg left.after left.nextName second
      return ⟨right.after, right.nextName, .seq left.output right.output⟩
  | .ite predicate first second => do
      let some guard := ProductionPredicate.lower predicate | .error ()
      let left ← lower cfg state (serial + 1) first
      let right ← lower cfg (ChoiceContext.secondEntry state left.after) left.nextName second
      return ⟨ChoiceContext.join state left.after right.after, right.nextName,
        .choice serial guard left.output right.output⟩
  | source => do
      let result ← HierarchicalLowering.lower cfg state source
      return ⟨result.after, serial, .local result⟩

inductive Lowered : Config → State → Nat → QParamPPMAST → Result → Type where
  | guard {cfg : Config} {state : State} {serial : Nat} {site : CSite}
      {index : IdxExpr} {band : Band} {body : QParamPPMAST} {result : Result}
      (indexed : SourceIndex.lower site.idx = some index)
      (selected : SymbolicRecordLookup.resolve site.reg index state.bindings.records =
        .ok (some band))
      (inside : Lowered cfg state serial body result) :
      Lowered cfg state serial (.cond site body)
        ⟨LocalLowering.closeGuard state result.after, result.nextName, .guard band result.output⟩
  | embed {cfg : Config} {state : State} {serial : Nat}
      {offset : FormalRV.Shor.Program.GateLang.GExpr} {index : IdxExpr}
      {body : QParamPPMAST} {result : Result}
      (indexed : SourceIndex.lower offset = some index)
      (inside : Lowered (cfg.embedded index) state serial body result) :
      Lowered cfg state serial (.embed offset body) result
  | local (accepted : HierarchicalLowering.lower cfg state source = .ok result) :
      Lowered cfg state serial source ⟨result.after, serial, .local result⟩
  | seq (left : Lowered cfg state serial first a)
      (right : Lowered cfg a.after a.nextName second b) :
      Lowered cfg state serial (.app first second) ⟨b.after, b.nextName, .seq a.output b.output⟩
  | choice {cfg : Config} {state : State} {serial : Nat}
      {predicate : FormalRV.Shor.Program.GateLang.GPred} {guard : IdxExpr}
      {first second : QParamPPMAST} {a b : Result}
      (indexed : ProductionPredicate.lower predicate = some guard)
      (left : Lowered cfg state (serial + 1) first a)
      (right : Lowered cfg (ChoiceContext.secondEntry state a.after) a.nextName second b) :
      Lowered cfg state serial (.ite predicate first second)
        ⟨ChoiceContext.join state a.after b.after, b.nextName,
          .choice serial guard a.output b.output⟩

noncomputable def derive (cfg : Config) (state : State) (serial : Nat) (source : QParamPPMAST)
    (result : Result) (accepted : lower cfg state serial source = .ok result) :
    Lowered cfg state serial source result := by
  induction source generalizing cfg state serial result
  case cond site body bodyIH =>
    cases hh : HierarchicalLowering.lower cfg state (.cond site body) with
    | ok inside =>
        have same : result = ⟨inside.after, serial, .local inside⟩ := by
          simpa only [lower, hh, Except.ok.injEq] using! accepted.symm
        subst result
        exact .local hh
    | error message =>
        cases hi : SourceIndex.lower site.idx with
        | none => simp [lower, hh, hi] at accepted
        | some index =>
            cases hs : SymbolicRecordLookup.resolve site.reg index state.bindings.records with
            | error message => simp [lower, hh, hi, hs, Except.bind, Bind.bind] at accepted
            | ok band =>
                cases band with
                | none => simp [lower, hh, hi, hs, Except.bind, Bind.bind] at accepted
                | some band =>
                    cases hb : lower cfg state serial body with
                    | error message =>
                        simp [lower, hh, hi, hs, hb, Except.bind, Bind.bind] at accepted
                    | ok inside =>
                        have same : result = ⟨LocalLowering.closeGuard state inside.after,
                            inside.nextName, .guard band inside.output⟩ := by
                          simpa [lower, hh, hi, hs, hb, Except.bind, Bind.bind,
                            Except.pure, Pure.pure] using! accepted.symm
                        subst result
                        exact .guard hi hs (bodyIH cfg state serial inside hb)
  case embed offset body bodyIH =>
    cases hi : SourceIndex.lower offset with
    | none => simp [lower, hi] at accepted
    | some index =>
        exact .embed hi (bodyIH (cfg.embedded index) state serial result
          (by simpa [lower, hi] using! accepted))
  case app first second firstIH secondIH =>
    cases hl : lower cfg state serial first with
    | error message => simp [lower, hl, Except.bind, Bind.bind] at accepted
    | ok left =>
        cases hr : lower cfg left.after left.nextName second with
        | error message => simp [lower, hl, hr, Except.bind, Bind.bind] at accepted
        | ok right =>
            have same : result = ⟨right.after, right.nextName, .seq left.output right.output⟩ := by
              simpa [lower, hl, hr, Except.bind, Bind.bind, Except.pure, Pure.pure]
                using! accepted.symm
            subst result
            exact .seq (firstIH cfg state serial left hl)
              (secondIH cfg left.after left.nextName right hr)
  case ite predicate first second firstIH secondIH =>
    cases hi : ProductionPredicate.lower predicate with
    | none => simp [lower, hi] at accepted
    | some guard =>
        cases hl : lower cfg state (serial + 1) first with
        | error message => simp [lower, hi, hl, Except.bind, Bind.bind] at accepted
        | ok left =>
            cases hr : lower cfg (ChoiceContext.secondEntry state left.after)
                left.nextName second with
            | error message => simp [lower, hi, hl, hr, Except.bind, Bind.bind] at accepted
            | ok right =>
                have same : result = ⟨ChoiceContext.join state left.after right.after,
                    right.nextName,
                    .choice serial guard left.output right.output⟩ := by
                  simpa [lower, hi, hl, hr, Except.bind, Bind.bind, Except.pure, Pure.pure]
                    using! accepted.symm
                subst result
                exact .choice hi (firstIH cfg state (serial + 1) left hl)
                  (secondIH cfg (ChoiceContext.secondEntry state left.after) left.nextName right hr)
  all_goals
    simp only [lower, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
    split at accepted
    · cases accepted
    · rename_i inside hl
      have same : result = ⟨inside.after, serial, .local inside⟩ := Except.ok.inj accepted.symm
      subst result
      exact .local hl

theorem Lowered.ordered (d : Lowered cfg state serial source result) (env : Environment) :
    ReservationTraversal.Ordered (bases env state) (bases env result.after) := by
  induction d with
  | guard indexed selected inside insideIH => exact insideIH
  | embed indexed inside insideIH => exact insideIH
  | «local» accepted => exact (HierarchicalLowering.safety accepted env).windows.ordered
  | seq left right leftIH rightIH => exact leftIH.trans rightIH
  | choice indexed left right leftIH rightIH => exact leftIH.trans rightIH

noncomputable def loop_decoding (cfg : Config) (gadgets : List Gadget) (fuel depth : Nat)
    (body : Prog) (inside : Environment → GuardedTargetExecution.Action)
    (decoded : ∀ env, TargetComposition.Derivation gadgets depth fuel
      (LocalLowering.targetContext cfg env) body.spine (inside env))
    (env : Environment) (name : String) (bound : IdxExpr) :
    TargetComposition.Derivation gadgets (depth + 2) fuel (LocalLowering.targetContext cfg env)
      [.forRange name (.lit 0) bound body] (loopTree env name (env.eval bound) inside) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ inside (EnvironmentTransport.bind env name i))
  · intro i hi
    simpa only [LocalLowering.targetContext, EnvironmentTransport.bind,
      Environment.eval, nexpr_eval, Nat.zero_add] using!
      TargetContinuation.budget (decoded (EnvironmentTransport.bind env name i)) 1
  · exact .nil

noncomputable def Output.decoding (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (output : Output) :
    TargetComposition.Derivation gadgets output.budget fuel (LocalLowering.targetContext cfg env)
      (output.program cfg).spine (output.tree cfg env) := by
  induction output generalizing env with
  | guard band body bodyIH =>
      apply TargetComposition.Derivation.guard
      · simp [TargetExecution.Context.selector, LocalLowering.targetContext, ZeroFrame.band,
          Except.bind, Bind.bind, Except.pure, Pure.pure]
      · exact TargetContinuation.budget (bodyIH env) 1
      · exact .nil
  | «local» result => exact result.output.decoding cfg env gadgets fuel
  | seq first second firstIH secondIH =>
      exact TargetContinuation.append (firstIH env) (secondIH env)
  | choice serial guard first second firstIH secondIH =>
      exact TargetContinuation.append
        (loop_decoding cfg gadgets fuel first.budget (first.program cfg) (first.tree cfg)
          firstIH env (yesName serial) guard)
        (loop_decoding cfg gadgets fuel second.budget (second.program cfg) (second.tree cfg)
          secondIH env (noName serial) (.sub (.lit 1) guard))

theorem Output.conditions_transport (output : Output) (h : EnvironmentTransport.Equivalent a b)
    (conditions : output.Conditions cfg a decls) : output.Conditions cfg b decls := by
  induction output with
  | guard band body bodyIH => exact bodyIH conditions
  | «local» result => exact fun item member ↦ (h.conditions item.op).mp (conditions item member)
  | seq first second firstIH secondIH | choice serial guard first second firstIH secondIH =>
      exact ⟨firstIH conditions.1, secondIH conditions.2⟩

theorem fresh_transport (h : EnvironmentTransport.Equivalent a b) (fresh : Fresh a) : Fresh b := by
  intro serial
  rw [← congrFun h.scalars (yesName serial), ← congrFun h.scalars (noName serial)]
  exact fresh serial

theorem Output.tree_embedded (output : Output) (cfg : Config) (env : Environment)
    (index : IdxExpr) : output.tree (cfg.embedded index) env = output.tree cfg env := by
  induction output generalizing env with
  | guard band body bodyIH => simp only [Output.tree, bodyIH]
  | «local» result => exact result.output.tree_embedded cfg env index
  | seq first second firstIH secondIH => simp only [Output.tree, firstIH, secondIH]
  | choice serial guard first second firstIH secondIH =>
      simp only [Output.tree, funext firstIH, funext secondIH]

theorem Output.conditions_embedded (output : Output) (cfg : Config) (env : Environment)
    (index : IdxExpr) (decls : List (String × String × Nat)) :
    output.Conditions (cfg.embedded index) env decls ↔ output.Conditions cfg env decls := by
  induction output with
  | guard band body bodyIH => exact bodyIH
  | «local» result => rfl
  | seq first second firstIH secondIH | choice serial guard first second firstIH secondIH =>
      exact and_congr firstIH secondIH

theorem selected_spine (cfg : Config) (env : Environment) (serial : Nat) (guard : IdxExpr)
    (first second : Output) (selected : Bool)
    (count : env.eval guard = if selected then 1 else 0) :
    DynamicPreparationMatch.spine ((Output.choice serial guard first second).tree cfg env) =
      DynamicPreparationMatch.spine ((if selected then first else second).tree cfg
        (ChoiceSyntax.selectedEnvironment env (yesName serial) (noName serial) selected)) := by
  cases selected <;> simp [Output.tree, count, loopTree, TargetContinuation.spine_attach,
    DynamicPreparationMatch.spine, GuardedTargetExecution.sequence,
    ChoiceSyntax.selectedEnvironment]

#verify_clean derive
#verify_clean Lowered.ordered
#verify_clean loop_decoding
#verify_clean Output.decoding
#verify_clean Output.conditions_transport
#verify_clean fresh_transport
#verify_clean Output.tree_embedded
#verify_clean Output.conditions_embedded
#verify_clean selected_spine

end FormalRV.Compile.RecursiveChoice
