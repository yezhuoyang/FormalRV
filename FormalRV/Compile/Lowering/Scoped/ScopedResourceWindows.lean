import FormalRV.Compile.Lowering.Scoped.ScopedPreparationReplay

/-!
# Resource windows of the moved instruction tree

This module shows that the moved instruction tree stays inside its generated resource cursors in all
four namespaces (`bases`, `step`, `position`, `generated`, `checked`). Disjointness and endpoint
checks follow from source-structural composition.
-/

namespace FormalRV.Compile.ScopedResourceWindows

open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)
open LocalLowering (Config State Op)
open TranslationValidation
open ReservationTraversal

def bases (env : Environment) (offset : ProgramRelocation.Offsets) (state : State) : Bases :=
  ⟨env.eval offset.physical + env.eval state.physical,
    env.eval offset.record + env.eval state.record,
    env.eval offset.syndrome + env.eval state.syndrome,
    env.eval offset.logical + env.eval state.bindings.next⟩

theorem step (cfg : Config) (env : Environment) (offset : ProgramRelocation.Offsets)
    (above : Nat) (state : State) (op : Op) :
    Windows (bases env offset state) (bases env offset (ScopedLeafEmission.next cfg state op))
      (DynamicFileScope.collect [ScopedLeafSyntax.action cfg state offset above env op]) := by
  cases op with
  | frame factors | conditional band factors => exact Windows.empty _
  | rotation spec =>
      refine ⟨?_, ?_, ?_, Window.empty _ _, Window.empty _ _⟩
      all_goals
        simp [Ordered, Window, bases, ScopedLeafEmission.next, LocalLowering.next,
          ScopedLeafSyntax.action, ScopedLeafSyntax.rotation, LocalLowering.rotationAction,
          LocalLowering.rotationSpec, LocalLowering.rotationBand, DynamicFileScope.collect,
          ProgramRelocation.band, Band.at, Environment.eval, nexpr_eval]
      omega
  | prepare species source =>
      refine ⟨?_, Window.empty _ _, Window.empty _ _, Window.empty _ _, ?_⟩
      · simp [Ordered, bases, ScopedLeafEmission.next, LocalLowering.next,
          CompilerContext.State.prepare, Environment.eval, nexpr_eval]
      · simp [Window, bases, ScopedLeafEmission.next, LocalLowering.next, ScopedLeafSyntax.action,
          DynamicFileScope.collect, LocalLowering.preparationBand, CompilerContext.State.prepare,
          ProgramRelocation.band, Band.at, Environment.eval, nexpr_eval]
  | measure factors reg source =>
      refine ⟨?_, ?_, ?_, ?_, Window.empty _ _⟩
      · simp [Ordered, bases, ScopedLeafEmission.next, LocalLowering.next,
          CompilerContext.State.write, Environment.eval, nexpr_eval]
        omega
      all_goals
        simp [Window, bases, ScopedLeafEmission.next, LocalLowering.next, ScopedLeafSyntax.action,
          DynamicFileScope.collect, ScopedLeafEmission.protocol, SurgeryEmission.emit,
          SurgeryEmission.span, RelocatedSurgerySyntax.decoded, ProgramRelocation.protocol,
          ProgramRelocation.merged, ProgramRelocation.extraction, ProgramRelocation.band,
          ProgramRelocation.Offsets.classical, ValidationTraversal.CallFrame.protocol,
          ValidationTraversal.offsetBand, Band.at, Environment.eval, nexpr_eval, disjoint,
          Nat.add_assoc]

def position (state : ScopedSequenceRecords.State) : State :=
  ScopedRecursiveContext.entry state.position.bindings state.position.position

theorem generated (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) :
    Windows (bases env offset (position before)) (bases env offset (position output.after))
      (DynamicFileScope.collect (GuardedTargetExecution.atoms (d.tree offset above env))) := by
  induction d with
  | nop => exact Windows.empty _
  | leaf result plain =>
      simpa only [ScopedSequenceRecords.Lowered.tree, GuardedTargetExecution.atoms,
        List.append_nil] using! step cfg env offset above (position _) result.op
  | conditional result => exact Windows.empty _
  | familyConditional scope result => exact Windows.empty _
  | seq a b ia ib =>
      simpa only [ScopedSequenceRecords.Lowered.tree, TargetContinuation.atoms_attach,
        collect_append] using ia.append ib

theorem checked (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat) :
    let bands := DynamicFileScope.collect (GuardedTargetExecution.atoms (d.tree offset above env))
    let finish := bases env offset (position output.after)
    DynamicFileScope.checkBands finish.physical bands.physical = true ∧
      DynamicFileScope.checkBands finish.record bands.records = true ∧
      DynamicFileScope.checkBands finish.syndrome bands.syndrome = true ∧
      DynamicFileScope.checkBands finish.logical bands.logical = true := by
  have windows := generated d env offset above
  exact ⟨windows.physical.checked le_rfl, windows.records.checked le_rfl,
    windows.syndrome.checked le_rfl, windows.logical.checked le_rfl⟩

#verify_clean step
#verify_clean generated
#verify_clean checked

end FormalRV.Compile.ScopedResourceWindows
