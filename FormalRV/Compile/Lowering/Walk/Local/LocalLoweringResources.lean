import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringTarget
import FormalRV.Compile.Lowering.Resources.ReservationTraversal

/-!
# Resource windows of local lowering

Resource windows are derived from the successful lowering walk, in all four namespaces. This module defines
the allocation `bases` and the emitted `Result.bands`, and proves `step_windows`, `singleton_windows` and
`resource_windows`, which supplies the complete allocation invariant, and `bands_checked`, by which each
output namespace passes its check at the final generated allocation cursor. No prior intermediate allocation
schedule or successful output-band check is assumed.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation
open ReservationTraversal

def bases (env : Environment) (state : State) : Bases :=
  ⟨env.eval state.physical, env.eval state.record, env.eval state.syndrome,
    env.eval state.bindings.next⟩

def Result.bands (cfg : Config) (env : Environment) (result : Result) : DynamicFileScope.Bands :=
  DynamicFileScope.collect (result.items.map (fun item ↦ action cfg env item.before item.op))

theorem step_windows (cfg : Config) (env : Environment) (state : State) (op : Op) :
    Windows (bases env state) (bases env (next cfg state op))
      (DynamicFileScope.collect [action cfg env state op]) := by
  cases op with
  | frame factors | conditional band factors => exact Windows.empty _
  | rotation spec =>
      refine ⟨?_, ?_, ?_, Window.empty _ _, Window.empty _ _⟩
      all_goals
        simp [Ordered, Window, bases, next, action, rotationAction, rotationSpec, rotationBand,
          DynamicFileScope.collect, Band.at, Environment.eval, nexpr_eval] <;> omega
  | prepare species source =>
      refine ⟨?_, Window.empty _ _, Window.empty _ _, Window.empty _ _, ?_⟩
      · simp [Ordered, bases, next, CompilerContext.State.prepare,
          Environment.eval, nexpr_eval]
      · simp [Window, bases, next, action, DynamicFileScope.collect, preparationBand,
          CompilerContext.State.prepare, Band.at, Environment.eval, nexpr_eval]
  | measure factors reg source =>
      refine ⟨?_, ?_, ?_, ?_, Window.empty _ _⟩
      · simp [Ordered, bases, next, CompilerContext.State.write,
          Environment.eval, nexpr_eval]
        omega
      all_goals
        simp [Window, bases, next, action, DynamicFileScope.collect, protocol,
          SurgeryComposition.protocol, SurgeryEmission.emit, SurgeryEmission.span,
          ValidationTraversal.CallFrame.protocol,
          ValidationTraversal.offsetBand, Band.at, Environment.eval, nexpr_eval,
          disjoint, Nat.add_assoc] <;> omega

theorem singleton_windows (cfg : Config) (env : Environment) (state : State)
    (program : QParamPPMAST) (result : Result)
    (accepted : (do
      let op ← leaf cfg state program
      pure (Result.mk (next cfg state op) [⟨state, op⟩])) = .ok result) :
    Windows (bases env state) (bases env result.after) (result.bands cfg env) := by
  cases ho : leaf cfg state program with
  | error error => simp [ho, Except.bind, Bind.bind] at accepted
  | ok op =>
      have eq : result = ⟨next cfg state op, [⟨state, op⟩]⟩ := by
        simpa [ho, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm
      subst result
      exact step_windows cfg env state op

/-- Successful local lowering supplies the complete allocation invariant. -/
theorem resource_windows (cfg : Config) (env : Environment) (state : State)
    (program : QParamPPMAST) (result : Result)
    (accepted : lower cfg state program = .ok result) :
    Windows (bases env state) (bases env result.after) (result.bands cfg env) := by
  induction program generalizing state result
  case nop =>
    have eq : result = ⟨state, []⟩ := Except.ok.inj accepted.symm
    subst result
    exact Windows.empty _
  case app first second firstIH secondIH =>
    cases hl : lower cfg state first with
    | error error => simp [lower, hl, Except.bind, Bind.bind] at accepted
    | ok left =>
        cases hr : lower cfg left.after second with
        | error error => simp [lower, hl, hr, Except.bind, Bind.bind] at accepted
        | ok right =>
            have eq : result = ⟨right.after, left.items ++ right.items⟩ := by
              simpa [lower, hl, hr, Except.bind, Bind.bind, Except.pure, Pure.pure]
                using! accepted.symm
            subst result
            simpa only [Result.bands, List.map_append, collect_append] using!
              (firstIH state left hl).append (secondIH left.after right hr)
  all_goals
    exact singleton_windows cfg env state _ result (by simpa only [lower] using! accepted)

theorem emitted_bands (cfg : Config) (env : Environment) (result : Result) :
    DynamicFileScope.collect
      (GuardedTargetExecution.atoms (GuardedTargetExecution.sequence (result.actions cfg env))) =
      result.bands cfg env := by
  rcases result with ⟨after, items⟩
  have atoms (items : List Item) : GuardedTargetExecution.atoms
      (GuardedTargetExecution.sequence
        (items.map (fun item ↦ .atom (action cfg env item.before item.op)))) =
      items.map (fun item ↦ action cfg env item.before item.op) := by
    induction items <;> simp_all [GuardedTargetExecution.sequence, GuardedTargetExecution.atoms]
  exact congrArg DynamicFileScope.collect (atoms items)

/-- Each output namespace passes its check at the final generated allocation cursor. -/
theorem bands_checked (cfg : Config) (env : Environment) (state : State)
    (program : QParamPPMAST) (result : Result)
    (accepted : lower cfg state program = .ok result) :
    DynamicFileScope.checkBands (env.eval result.after.physical)
        (result.bands cfg env).physical = true ∧
      DynamicFileScope.checkBands (env.eval result.after.record)
        (result.bands cfg env).records = true ∧
      DynamicFileScope.checkBands (env.eval result.after.syndrome)
        (result.bands cfg env).syndrome = true ∧
      DynamicFileScope.checkBands (env.eval result.after.bindings.next)
        (result.bands cfg env).logical = true := by
  have windows := resource_windows cfg env state program result accepted
  exact ⟨windows.physical.checked le_rfl, windows.records.checked le_rfl,
    windows.syndrome.checked le_rfl, windows.logical.checked le_rfl⟩

#verify_clean step_windows
#verify_clean singleton_windows
#verify_clean resource_windows
#verify_clean emitted_bands
#verify_clean bands_checked

end FormalRV.Compile.LocalLowering
