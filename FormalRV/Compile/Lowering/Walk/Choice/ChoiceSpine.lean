import FormalRV.Compile.Lowering.Walk.Choice.ChoiceSyntax

/-!
# Retained choices composed with program spines

This module composes retained choices with surrounding program spines, directed by the source. The existing
hierarchical compiler supplies each arm, including runtime guards and embeddings. `lower` and the derivation
`Lowered` produce an `Output` whose choice loops use the generated names `yesName` and `noName` (`Fresh`
assumes both are unset in the environment); `Output.decoding` decodes it and `Lowered.correct` and `correct`
prove the composition. Choices nested inside an arm, a runtime guard or an embedding are not integrated
here: such arms are refused.
-/

namespace FormalRV.Compile.ChoiceSpine

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open LocalLowering (Config State)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant)

def yesName (serial : Nat) : String := "rv_g" ++ toString serial
def noName (serial : Nat) : String := "rv_e" ++ toString serial

def Fresh (env : Environment) : Prop := ∀ serial,
  (env.vars.lookup (yesName serial)).getD 0 = 0 ∧
  (env.vars.lookup (noName serial)).getD 0 = 0

inductive Output where
  | local (result : HierarchicalLowering.Result)
  | choice (serial : Nat) (guard : IdxExpr) (result : ChoiceLowering.Result)
  | seq (first second : Output)

def Output.program (cfg : Config) : Output → Prog
  | .local result => result.output.program cfg
  | .choice serial guard result =>
      ChoiceSyntax.program cfg (yesName serial) (noName serial) guard result
  | .seq first second => .seq (first.program cfg) (second.program cfg)

def Output.tree (cfg : Config) (env : Environment) : Output → GuardedTargetExecution.Action
  | .local result => result.output.tree cfg env
  | .choice serial guard result =>
      ChoiceSyntax.tree cfg env (yesName serial) (noName serial) guard result
  | .seq first second => TargetContinuation.attach (first.tree cfg env) (second.tree cfg env)

def Output.budget : Output → Nat
  | .local result => result.output.budget
  | .choice _ _ result => ChoiceSyntax.budget result
  | .seq first second => first.budget + second.budget

def Output.Conditions (cfg : Config) (env : Environment)
    (decls : List (String × String × Nat)) : Output → Prop
  | .local result => result.summary.Conditions cfg env decls
  | .choice _ _ result => result.Conditions cfg env decls
  | .seq first second => first.Conditions cfg env decls ∧ second.Conditions cfg env decls

structure Result where
  after : State
  nextName : Nat
  output : Output

def lower (cfg : Config) (state : State) (serial : Nat) : QParamPPMAST → Except Unit Result
  | .app first second => do
      let left ← lower cfg state serial first
      let right ← lower cfg left.after left.nextName second
      return ⟨right.after, right.nextName, .seq left.output right.output⟩
  | .ite predicate first second => do
      let some guard := ProductionPredicate.lower predicate | .error ()
      let result ← ChoiceLowering.lower cfg state first second
      return ⟨result.after state, serial + 1, .choice serial guard result⟩
  | source => do
      let result ← HierarchicalLowering.lower cfg state source
      return ⟨result.after, serial, .local result⟩

inductive Lowered : Config → State → Nat → QParamPPMAST → Result → Type where
  | local (accepted : HierarchicalLowering.lower cfg state source = .ok result) :
      Lowered cfg state serial source ⟨result.after, serial, .local result⟩
  | choice {guard : IdxExpr} (indexed : ProductionPredicate.lower predicate = some guard)
      (accepted : ChoiceLowering.lower cfg state first second = .ok result) :
      Lowered cfg state serial (.ite predicate first second)
        ⟨result.after state, serial + 1, .choice serial guard result⟩
  | seq (left : Lowered cfg state serial first a)
      (right : Lowered cfg a.after a.nextName second b) :
      Lowered cfg state serial (.app first second) ⟨b.after, b.nextName, .seq a.output b.output⟩

noncomputable def derive (cfg : Config) (state : State) (serial : Nat) (source : QParamPPMAST)
    (result : Result) (accepted : lower cfg state serial source = .ok result) :
    Lowered cfg state serial source result := by
  induction source generalizing state serial result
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
            exact .seq (firstIH state serial left hl) (secondIH left.after left.nextName right hr)
  case ite predicate first second firstIH secondIH =>
    cases hi : ProductionPredicate.lower predicate with
    | none => simp [lower, hi] at accepted
    | some guard =>
        cases hc : ChoiceLowering.lower cfg state first second with
        | error message => simp [lower, hi, hc, Except.bind, Bind.bind] at accepted
        | ok choice =>
            have same : result =
                ⟨choice.after state, serial + 1, .choice serial guard choice⟩ := by
              simpa [lower, hi, hc, Except.bind, Bind.bind, Except.pure, Pure.pure]
                using! accepted.symm
            subst result
            exact .choice hi hc
  all_goals
    simp only [lower, Except.bind, Bind.bind, Except.pure, Pure.pure] at accepted
    split at accepted
    · cases accepted
    · rename_i inside hl
      have same : result = ⟨inside.after, serial, .local inside⟩ := by
        exact Except.ok.inj accepted.symm
      subst result
      exact .local hl

noncomputable def Output.decoding (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (output : Output) :
    TargetComposition.Derivation gadgets output.budget fuel (LocalLowering.targetContext cfg env)
      (output.program cfg).spine (output.tree cfg env) := by
  induction output with
  | «local» result => exact result.output.decoding cfg env gadgets fuel
  | choice serial guard result =>
      exact ChoiceSyntax.decoding cfg env gadgets fuel (yesName serial) (noName serial) guard result
  | seq first second firstIH secondIH => exact TargetContinuation.append firstIH secondIH

theorem Lowered.correct (d : Lowered cfg state serial source result) (env : Environment)
    (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.output.Conditions cfg env decls) (fresh : Fresh env)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.after c) ∧
      ContextHistory.Branches env state result.after before after := by
  induction d generalizing before with
  | «local» accepted =>
      exact HierarchicalLowering.sparse_history _ env ctx decls gadgets fuel _ _ before _
        positive rounds accepted conditions nonempty valid
  | choice indexed accepted =>
      exact ChoiceSyntax.correct _ env ctx decls gadgets fuel _ _ _ _ before _ _ _ _
        positive rounds accepted indexed conditions (fresh _).1 (fresh _).2 nonempty valid
  | seq left right firstIH secondIH =>
      obtain ⟨middle, leftReplay, leftValid, leftHistory⟩ :=
        firstIH before positive rounds conditions.1 nonempty valid
      obtain ⟨after, rightReplay, rightValid, rightHistory⟩ :=
        secondIH middle positive rounds conditions.2 (leftReplay.nonempty nonempty) leftValid
      refine ⟨after, ?_, rightValid, leftHistory.trans rightHistory⟩
      simpa only [Output.tree, TargetContinuation.spine_attach, SourceComposition.expansion,
        SourceExecution.expandBody] using! SparseReplay.Derivation.seq leftReplay rightReplay

theorem correct (cfg : Config) (state : State) (serial : Nat) (source : QParamPPMAST)
    (result : Result) (accepted : lower cfg state serial source = .ok result)
    (env : Environment) (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : result.output.Conditions cfg env decls) (fresh : Fresh env)
    (nonempty : before ≠ []) (valid : ∀ c ∈ before, SparseInvariant cfg env ctx state c) :
    ∃ after, SparseReplay.Derivation cfg.code decls before
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (result.output.tree cfg env)) after ∧
      (∀ c ∈ after, SparseInvariant cfg env ctx result.after c) ∧
      ContextHistory.Branches env state result.after before after :=
  (derive cfg state serial source result accepted).correct env ctx decls gadgets fuel before
    positive rounds conditions fresh nonempty valid

#verify_clean derive
#verify_clean Output.decoding
#verify_clean Lowered.correct
#verify_clean correct

end FormalRV.Compile.ChoiceSpine
