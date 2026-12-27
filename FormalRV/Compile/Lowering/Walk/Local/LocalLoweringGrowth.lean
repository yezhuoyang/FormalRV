import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringResources

/-!
# Export growth and reservation increment of local lowering

Accepted local lowering constructs export prefixes and an exact reservation increment, as `Growth` states
(`step_growth`, `Growth.append`, `singleton_growth`, `growth`, `emitted_reservations`). These facts allow a
retained guard to weaken only new exports and reserve its skipped body.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open TranslationValidation (Environment)

def reservation : Op → Nat
  | .prepare species _ => PreparationExecution.arity species
  | _ => 0

def Result.reservations (result : Result) : Nat :=
  (result.items.map (fun item ↦ reservation item.op)).sum

structure Growth (env : Environment) (before : State) (result : Result) : Prop where
  ports : ∃ newer, result.after.bindings.ports = newer ++ before.bindings.ports
  records : ∃ newer, result.after.bindings.records = newer ++ before.bindings.records
  reserved : env.eval result.after.bindings.next =
    env.eval before.bindings.next + result.reservations

theorem step_growth (cfg : Config) (env : Environment) (state : State) (op : Op) :
    Growth env state ⟨next cfg state op, [⟨state, op⟩]⟩ := by
  cases op with
  | prepare species source => exact ⟨⟨_, rfl⟩, ⟨[], rfl⟩, by simp [next,
      CompilerContext.State.prepare, Result.reservations, reservation,
      Environment.eval, nexpr_eval]⟩
  | measure factors reg source => exact ⟨⟨[], rfl⟩, ⟨[_], rfl⟩, by simp [next,
      CompilerContext.State.write, Result.reservations, reservation]⟩
  | frame factors | conditional band factors | rotation spec =>
      exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, by simp [next, Result.reservations, reservation]⟩

theorem Growth.append (first : Growth env before left) (second : Growth env left.after right) :
    Growth env before ⟨right.after, left.items ++ right.items⟩ := by
  obtain ⟨lp, hp⟩ := first.ports
  obtain ⟨rp, hq⟩ := second.ports
  obtain ⟨lr, hr⟩ := first.records
  obtain ⟨rr, hs⟩ := second.records
  refine ⟨⟨rp ++ lp, by simp [hq, hp]⟩, ⟨rr ++ lr, by simp [hs, hr]⟩, ?_⟩
  simp only [Result.reservations, List.map_append, List.sum_append] at *
  rw [second.reserved, first.reserved, Nat.add_assoc]
  rfl

theorem singleton_growth (cfg : Config) (env : Environment) (state : State)
    (program : QParamPPMAST) (result : Result)
    (accepted : (do
      let op ← leaf cfg state program
      pure (Result.mk (next cfg state op) [⟨state, op⟩])) = .ok result) :
    Growth env state result := by
  cases ho : leaf cfg state program with
  | error error => simp [ho, Except.bind, Bind.bind] at accepted
  | ok op =>
      have eq : result = ⟨next cfg state op, [⟨state, op⟩]⟩ := by
        simpa [ho, Except.bind, Bind.bind, Except.pure, Pure.pure] using! accepted.symm
      subst result
      exact step_growth cfg env state op

theorem growth (cfg : Config) (env : Environment) (state : State) (program : QParamPPMAST)
    (result : Result) (accepted : lower cfg state program = .ok result) :
    Growth env state result := by
  induction program generalizing state result
  case nop =>
    have eq : result = ⟨state, []⟩ := Except.ok.inj accepted.symm
    subst result
    exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, by simp [Result.reservations]⟩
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
            exact (firstIH state left hl).append (secondIH left.after right hr)
  all_goals
    exact singleton_growth cfg env state _ result (by simpa only [lower] using! accepted)

theorem emitted_reservations (cfg : Config) (env : Environment) (result : Result) :
    GuardedExecutionSimulation.reservations
      (GuardedTargetExecution.sequence (result.actions cfg env)) = result.reservations := by
  have leaf (item : Item) : GuardedExecutionSimulation.reservations
      (.atom (action cfg env item.before item.op)) = reservation item.op := by
    cases item.op <;> rfl
  rcases result with ⟨after, items⟩
  induction items <;> simp_all [Result.actions, Result.reservations,
    GuardedTargetExecution.sequence, GuardedExecutionSimulation.reservations, leaf]

#verify_clean step_growth
#verify_clean Growth.append
#verify_clean singleton_growth
#verify_clean growth
#verify_clean emitted_reservations

end FormalRV.Compile.LocalLowering
