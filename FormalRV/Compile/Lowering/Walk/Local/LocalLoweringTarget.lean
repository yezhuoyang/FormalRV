import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringSequence

/-!
# Decoding derivations for local lowering output

This module constructs decoding derivations for the exact instruction lists emitted by local lowering:
`decode_frame`, `decode_conditional`, `decode_preparation` and `decode_rotation` for each operation, and
`target_derivation` and `emitted_expands` for the whole list. The syntax budget is computed from the generated
items; decoding success is a conclusion. `compilation` constructs both source and target sides from successful
lowering.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal

def targetContext (cfg : Config) (env : Environment) : TargetExecution.Context :=
  { environment := env, logicalFamily := cfg.ancillaFamily }

theorem decode_frame (cfg : Config) (env : Environment) (state : State) (target : LTarget) :
    GuardedTargetExecution.atomic (targetContext cfg env) (instructions cfg state (.frame target)) =
      .ok (.atom (action cfg env state (.frame target))) := by
  simp [instructions, action, GuardedTargetExecution.atomic, TargetExecution.expand,
    readPrefix, targetContext, TargetExecution.Context.target, ZeroFrame.target,
    Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem decode_conditional (cfg : Config) (env : Environment) (state : State)
    (band : Band) (target : LTarget) :
    GuardedTargetExecution.atomic (targetContext cfg env)
      (instructions cfg state (.conditional band target)) =
      .ok (.atom (action cfg env state (.conditional band target))) := by
  simp [instructions, action, GuardedTargetExecution.atomic, TargetExecution.expand,
    readPrefix, targetContext, TargetExecution.Context.target, TargetExecution.Context.selector,
    ZeroFrame.target, ZeroFrame.band, Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem decode_preparation (cfg : Config) (env : Environment) (state : State)
    (species : FormalRV.QParamPPM.MagicSpecies) (source : FormalRV.QEC.Parametric.IdxExpr) :
    GuardedTargetExecution.atomic (targetContext cfg env)
      (instructions cfg state (.prepare species source)) =
      .ok (.atom (action cfg env state (.prepare species source))) := by
  cases species <;>
    simp [instructions, action, delivery, GuardedTargetExecution.atomic, TargetExecution.expand,
      readPrefix, targetContext, ZeroFrame.band, Environment.eval,
      nexpr_eval, Except.bind, Bind.bind, Except.pure, Pure.pure] <;> rfl

theorem decode_rotation (cfg : Config) (env : Environment) (state : State) (spec : PpmRotSpec) :
    GuardedTargetExecution.atomic (targetContext cfg env)
      (instructions cfg state (.rotation spec)) =
      .ok (.atom (action cfg env state (.rotation spec))) := by
  simp [instructions, action, rotationAction, GuardedTargetExecution.atomic, TargetExecution.expand,
    readPrefix, targetContext, TargetExecution.Context.target, ZeroFrame.target, ZeroFrame.band,
    Except.bind, Bind.bind, Except.pure, Pure.pure]

def prepend (cfg : Config) (env : Environment) (gadgets : List Gadget) (fuel budget : Nat)
    (state : State) (op : Op) (rest : List Prog) (tail : GuardedTargetExecution.Action)
    (continuation : TargetComposition.Derivation gadgets budget fuel (targetContext cfg env)
      rest tail) :
    TargetComposition.Derivation gadgets (budget + 1) fuel (targetContext cfg env)
      (instructions cfg state op ++ rest) (.seq (.atom (action cfg env state op)) tail) := by
  cases op with
  | prepare species source =>
      exact .preparation (decode_preparation cfg env state species source) continuation
  | measure target reg source => exact .protocol (protocol cfg state target) continuation
  | frame target =>
      exact .primitive (.frame target) (decode_frame cfg env state target) continuation
  | conditional band target =>
      exact .primitive (.conditional _ target)
        (decode_conditional cfg env state band target) continuation
  | rotation spec =>
      exact .primitive (.rotation _) (decode_rotation cfg env state spec) continuation

def target_derivation (cfg : Config) (env : Environment) (gadgets : List Gadget) (fuel : Nat)
    (result : Result) :
    TargetComposition.Derivation gadgets (result.items.length + 1) fuel (targetContext cfg env)
      (result.instructions cfg) (GuardedTargetExecution.sequence (result.actions cfg env)) := by
  rcases result with ⟨after, items⟩
  induction items with
  | nil => exact .nil
  | cons item rest ih => exact prepend cfg env gadgets fuel _ item.before item.op _ _ ih

theorem emitted_expands (cfg : Config) (env : Environment) (gadgets : List Gadget) (fuel : Nat)
    (result : Result) :
    GuardedTargetExecution.expand gadgets (result.items.length + 1) fuel (targetContext cfg env)
      (result.instructions cfg) = .ok (GuardedTargetExecution.sequence (result.actions cfg env)) :=
  (target_derivation cfg env gadgets fuel result).expands

/-- Both sides are constructed from successful lowering, with no supplied derivation. -/
noncomputable def compilation (cfg : Config) (env : Environment)
    (ctx : FormalRV.QParamPPM.Instrument.Context) (decls : List (String × String × Nat))
    (sourceGadgets : FormalRV.QParamPPM.PPMGadgetEnv) (targetGadgets : List Gadget) (fuel : Nat)
    (state : State) (program : FormalRV.QParamPPM.QParamPPMAST)
    (before : List GuardedPreparationCursor.Cursor) (result : Result)
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (accepted : lower cfg state program = .ok result)
    (conditions : result.Conditions cfg env decls)
    (valid : ∀ c ∈ before, Invariant cfg env ctx state c) :
    Receipt cfg env ctx decls sourceGadgets fuel program before result ×
      TargetComposition.Derivation targetGadgets (result.items.length + 1) fuel
        (targetContext cfg env) (result.instructions cfg)
        (GuardedTargetExecution.sequence (result.actions cfg env)) :=
  ⟨lower_correct cfg env ctx decls sourceGadgets fuel state program before result
    positive rounds accepted conditions valid, target_derivation cfg env targetGadgets fuel result⟩

#verify_clean decode_frame
#verify_clean decode_conditional
#verify_clean decode_preparation
#verify_clean decode_rotation
#verify_clean prepend
#verify_clean target_derivation
#verify_clean emitted_expands
#verify_clean compilation

end FormalRV.Compile.LocalLowering
