import FormalRV.Compile.Lowering.Scoped.Control.ScopedControlContext

/-!
# Decoding of retained scoped control syntax

This module decodes retained scoped control syntax independently of allocation admission:
`Lowered.decoding` gives the decoding and `Lowered.expands` shows the target expansion succeeds,
with `pack_spine`, `pack_move` and `normalized` as the syntactic steps.
-/

namespace FormalRV.Compile.ScopedControlLowering

open FormalRV.QParamQEC.Syntax (Prog Gadget)
open GuardedPreparationCursor (Cursor)
open DynamicPreparationMatch (spine)

theorem pack_spine (instructions : List Prog) :
    (pack instructions).spine = instructions.flatMap Prog.spine := by
  induction instructions <;> simp_all [pack, Prog.spine]

theorem pack_move (offset : ProgramRelocation.Offsets) (above : Nat) (instructions : List Prog) :
    ProgramRelocation.program offset above (pack instructions) =
      pack (instructions.map (ProgramRelocation.program offset above)) := by
  induction instructions <;> simp_all [pack, ProgramRelocation.program]

theorem normalized (d : TargetComposition.Derivation gadgets budget fuel ctx instructions tree) :
    instructions.flatMap Prog.spine = instructions := by
  induction d with
  | nil => rfl
  | protocol p continuation ih =>
      simp only [List.flatMap_append, ih]
      congr 1
  | primitive kind decoded continuation ih => simp [List.flatMap_cons, Prog.spine, ih]
  | preparation decoded continuation ih => simp [List.flatMap_cons, Prog.spine, ih]
  | guard selected inside continuation ih₁ ih₂ => simp [List.flatMap_cons, Prog.spine, ih₂]
  | range trees steps continuation ih₁ ih₂ => simp [List.flatMap_cons, Prog.spine, ih₂]
  | call resolved body continuation ih₁ ih₂ => simp [List.flatMap_cons, Prog.spine, ih₂]

noncomputable def Lowered.decoding (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : TranslationValidation.Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets d.budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above))
      (d.tree offset above env) := by
  induction d with
  | sequence body => exact body.decoding offset above env gadgets fuel
  | embed indexed body ih => exact ih
  | seq a b ia ib => simpa only [List.map_append] using! TargetContinuation.append ia ib
  | guard indexed selected body ih =>
      simp only [guarded, List.map_cons, List.map_nil, ProgramRelocation.program]
      apply TargetComposition.Derivation.guard
      · simp [ProgramRelocation.selector, ProgramRelocation.Offsets.classical,
          ScopedRecordOrigins.movePair, CheckedExecution.targetContext,
          TargetExecution.Context.selector, ZeroFrame.band, Except.pure, Pure.pure,
          Except.bind, Bind.bind]
      · rw [pack_move, pack_spine, normalized ih]
        exact TargetContinuation.budget ih 1
      · exact .nil

theorem Lowered.expands (d : Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : TranslationValidation.Environment)
    (gadgets : List Gadget) (budget fuel : Nat) (enough : d.budget ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (CheckedExecution.targetContext env)
      (output.instructions.map (ProgramRelocation.program offset above)) =
        .ok (d.tree offset above env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (d.decoding offset above env gadgets 0).expands

#verify_clean pack_spine
#verify_clean pack_move
#verify_clean normalized
#verify_clean Lowered.decoding
#verify_clean Lowered.expands

end FormalRV.Compile.ScopedControlLowering
