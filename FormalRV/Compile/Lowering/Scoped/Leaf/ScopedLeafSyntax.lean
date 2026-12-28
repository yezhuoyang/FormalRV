import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceRecords

/-!
# Decoding of relocated plain leaves

This module decodes all relocated plain leaves exactly, including explicit state delivery and
rotation workspace: `action`, `preparation`, `frame`, `rotation` and `rotation_atomic` decode each
form, and `decoding` combines them. Conditional selectors are handled by `ScopedConditional`.
-/

namespace FormalRV.Compile.ScopedLeafSyntax

open FormalRV.QParamQEC.Syntax
open LocalLowering (Config State Op)
open TranslationValidation (Environment)

def rotation (cfg : Config) (state : State) (offset : ProgramRelocation.Offsets)
    (above : Nat) (spec : PpmRotSpec) : PpmRotSpec :=
  let emitted := LocalLowering.rotationSpec cfg state spec
  { emitted with
    raxis := LogicalRelocation.target offset.logical above emitted.raxis
    ranc := ProgramRelocation.band offset.physical emitted.ranc
    rbits := ProgramRelocation.band offset.record emitted.rbits }

def action (cfg : Config) (state : State) (offset : ProgramRelocation.Offsets)
    (above : Nat) (env : Environment) : Op → TargetExecution.Action
  | .prepare species _ => .preparation species "LogicalAncilla"
      ((ProgramRelocation.band offset.logical (LocalLowering.preparationBand state species)).at env)
  | .measure target _ _ => .measurement env (RelocatedSurgerySyntax.decoded
      (ProgramRelocation.protocol offset above (ScopedLeafEmission.protocol cfg state target)))
  | .frame target => .frame (TranslationValidation.groundTarget env
      (LogicalRelocation.target offset.logical above target))
  | .rotation spec =>
      .rotation (LocalLowering.rotationAction env (rotation cfg state offset above spec))
  | .conditional band target => .conditional (band.at env)
      (TranslationValidation.groundTarget env
        (LogicalRelocation.target offset.logical above target))

theorem preparation (cfg : Config) (state : State) (offset : ProgramRelocation.Offsets)
    (above : Nat) (env : Environment) (species : FormalRV.QParamPPM.MagicSpecies) (index) :
    GuardedTargetExecution.atomic (CheckedExecution.targetContext env)
      ((ScopedLeafEmission.instructions cfg state (.prepare species index)).map
        (ProgramRelocation.program offset above)) =
      .ok (.atom (action cfg state offset above env (.prepare species index))) := by
  cases species <;>
    simp [ScopedLeafEmission.instructions, LocalLowering.instructions, LocalLowering.delivery,
      ProgramRelocation.program, ProgramRelocation.statement, GuardedTargetExecution.atomic,
      TargetExecution.expand, TranslationValidation.readPrefix, CheckedExecution.targetContext,
      ZeroFrame.band, action, Environment.eval, nexpr_eval,
      Except.bind, Bind.bind, Except.pure, Pure.pure] <;> rfl

theorem frame (cfg : Config) (state : State) (offset : ProgramRelocation.Offsets)
    (above : Nat) (env : Environment) (target : LTarget) :
    GuardedTargetExecution.atomic (CheckedExecution.targetContext env)
      ((ScopedLeafEmission.instructions cfg state (.frame target)).map
        (ProgramRelocation.program offset above)) =
      .ok (.atom (action cfg state offset above env (.frame target))) := by
  simp [ScopedLeafEmission.instructions, LocalLowering.instructions, ProgramRelocation.program,
    ProgramRelocation.statement, GuardedTargetExecution.atomic, TargetExecution.expand,
    TranslationValidation.readPrefix, CheckedExecution.targetContext,
    TargetExecution.Context.target,
    ZeroFrame.target, action, Except.bind, Bind.bind, Except.pure, Pure.pure]

theorem rotation_atomic (cfg : Config) (state : State) (offset : ProgramRelocation.Offsets)
    (above : Nat) (env : Environment) (spec : PpmRotSpec) :
    GuardedTargetExecution.atomic (CheckedExecution.targetContext env)
      ((ScopedLeafEmission.instructions cfg state (.rotation spec)).map
        (ProgramRelocation.program offset above)) =
      .ok (.atom (action cfg state offset above env (.rotation spec))) := by
  simp [ScopedLeafEmission.instructions, LocalLowering.instructions, ProgramRelocation.program,
    ProgramRelocation.statement, GuardedTargetExecution.atomic, TargetExecution.expand,
    TranslationValidation.readPrefix, CheckedExecution.targetContext,
    TargetExecution.Context.target,
    ZeroFrame.target, ZeroFrame.band, action, rotation, LocalLowering.rotationAction,
    Except.bind, Bind.bind, Except.pure, Pure.pure]

def decoding (cfg : Config) (state : State) (op : Op) (plain : ScopedSequenceRecords.Plain op)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (CheckedExecution.targetContext env)
      ((ScopedLeafEmission.instructions cfg state op).map (ProgramRelocation.program offset above))
      (.seq (.atom (action cfg state offset above env op)) .skip) := by
  cases op with
  | measure target reg index =>
      exact RelocatedSurgerySyntax.relocated_decoding _ offset above env gadgets fuel
        1 [] .skip .nil
  | prepare species index =>
      exact .preparation (preparation cfg state offset above env species index) .nil
  | frame target => exact .primitive (.frame _) (frame cfg state offset above env target) .nil
  | rotation spec =>
      exact .primitive (.rotation _) (rotation_atomic cfg state offset above env spec) .nil
  | conditional band target => exact False.elim plain

#verify_clean preparation
#verify_clean frame
#verify_clean rotation_atomic
#verify_clean decoding

end FormalRV.Compile.ScopedLeafSyntax
