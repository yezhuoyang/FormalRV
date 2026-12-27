import FormalRV.Compile.Lowering.Scoped.Leaf.ScopedLeafSyntax
import FormalRV.Compile.Target.TargetFuel

/-!
# Exact decoding of the scoped sequence output

This module defines the source-structural decoding `Lowered.decoding` of the record-aware compiler's exact
emitted sequence, with its tree `Lowered.tree` and syntax budget `Lowered.budget`. The compiler result
determines every action, placement and sufficient syntax budget (`Lowered.expands`, `Lowered.sufficient`).
-/

namespace FormalRV.Compile.ScopedSequenceRecords

open FormalRV.QParamQEC.Syntax (Gadget)
open TranslationValidation (Environment)

def Lowered.budget (d : Lowered cfg depth before source output) : Nat :=
  match d with
  | .nop _ => 1
  | .leaf _ _ | .conditional _ | .familyConditional _ _ => 2
  | .seq a b => a.budget + b.budget

def Lowered.tree (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    GuardedTargetExecution.Action :=
  match d with
  | .nop _ => .skip
  | .leaf result _ => .seq (.atom (ScopedLeafSyntax.action cfg
      (ScopedRecursiveContext.entry before.position.bindings before.position.position)
      offset above env result.op)) .skip
  | .conditional result => .seq (.atom ((result.move offset above).action env)) .skip
  | .familyConditional _ result => .seq (.atom (result.action offset above env)) .skip
  | .seq a b => TargetContinuation.attach (a.tree offset above env) (b.tree offset above env)

noncomputable def Lowered.decoding (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets d.budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above))
      (d.tree offset above env) := by
  induction d with
  | nop => exact .nil
  | leaf result plain =>
      exact ScopedLeafSyntax.decoding cfg _ result.op plain offset above env gadgets fuel
  | conditional result =>
      simpa only [List.map_cons, List.map_nil, ProgramRelocation.program,
        ← result.instruction_move offset above] using!
        (result.move offset above).decoding env gadgets fuel 1 [] .skip .nil
  | familyConditional scope result =>
      exact result.decoding offset above env gadgets fuel 1 [] .skip .nil
  | seq a b ia ib =>
      simpa only [List.map_append] using! TargetContinuation.append ia ib

theorem Lowered.expands (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    GuardedTargetExecution.expand gadgets d.budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above)) =
        .ok (d.tree offset above env) :=
  (d.decoding offset above env gadgets fuel).expands

theorem Lowered.sufficient (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (budget fuel : Nat) (enough : d.budget ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above)) =
        .ok (d.tree offset above env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (d.expands offset above env gadgets 0)

#verify_clean Lowered.decoding
#verify_clean Lowered.expands
#verify_clean Lowered.sufficient

end FormalRV.Compile.ScopedSequenceRecords
