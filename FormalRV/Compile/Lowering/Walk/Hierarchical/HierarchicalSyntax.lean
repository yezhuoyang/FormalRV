import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalLowering

/-!
# Exact syntax decoding of the generated hierarchy

This module proves exact syntax decoding and resource erasure for the generated hierarchy: `Output.decoding`
with `Output.expands` and `Output.tree_embedded`, and the reservation and band facts `reservations_attach`,
`Output.reservations` and `Output.bands`. None of the results require a source/target replay certificate or
expand a loop in emitted code.
-/

namespace FormalRV.Compile.HierarchicalLowering

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open LocalLowering (Config)

theorem reservations_attach (first second : GuardedTargetExecution.Action) :
    GuardedExecutionSimulation.reservations (TargetContinuation.attach first second) =
      GuardedExecutionSimulation.reservations first +
        GuardedExecutionSimulation.reservations second := by
  induction first with
  | skip => simp [TargetContinuation.attach, GuardedExecutionSimulation.reservations]
  | atom action => rfl
  | seq first rest firstIH restIH =>
      simp [TargetContinuation.attach, GuardedExecutionSimulation.reservations,
        restIH, Nat.add_assoc]
  | guard selectors body bodyIH => rfl

theorem Output.reservations (cfg : Config) (env : Environment) (output : Output) :
    GuardedExecutionSimulation.reservations (output.tree cfg env) =
      (output.items.map (fun item ↦ LocalLowering.reservation item.op)).sum := by
  induction output with
  | «local» result => exact LocalLowering.emitted_reservations cfg env result
  | seq first second firstIH secondIH =>
      simp [tree, items, reservations_attach, firstIH, secondIH]
  | guard band body bodyIH =>
      simp [tree, items, GuardedExecutionSimulation.reservations, bodyIH]

theorem Output.bands (cfg : Config) (env : Environment) (output : Output) :
    DynamicFileScope.collect (GuardedTargetExecution.atoms (output.tree cfg env)) =
      DynamicFileScope.collect
        (output.items.map (fun item ↦ LocalLowering.action cfg env item.before item.op)) := by
  induction output with
  | «local» result => exact LocalLowering.emitted_bands cfg env result
  | seq first second firstIH secondIH =>
      simp only [tree, items, TargetContinuation.atoms_attach, List.map_append,
        ReservationTraversal.collect_append, firstIH, secondIH]
  | guard band body bodyIH =>
      simpa only [tree, items, GuardedTargetExecution.atoms, List.append_nil] using! bodyIH

noncomputable def Output.decoding (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (output : Output) :
    TargetComposition.Derivation gadgets output.budget fuel (LocalLowering.targetContext cfg env)
      (output.program cfg).spine (output.tree cfg env) := by
  induction output with
  | «local» result =>
      simpa only [program, LocalLowering.program_spine] using!
        LocalLowering.target_derivation cfg env gadgets fuel result
  | seq first second firstIH secondIH =>
      exact TargetContinuation.append firstIH secondIH
  | guard band body bodyIH =>
      apply TargetComposition.Derivation.guard
      · simp [TargetExecution.Context.selector, LocalLowering.targetContext, ZeroFrame.band,
          Except.bind, Bind.bind, Except.pure, Pure.pure]
      · exact TargetContinuation.budget bodyIH 1
      · exact .nil

theorem Output.expands (cfg : Config) (env : Environment) (gadgets : List Gadget)
    (fuel : Nat) (output : Output) :
    GuardedTargetExecution.expand gadgets output.budget fuel (LocalLowering.targetContext cfg env)
      (output.program cfg).spine = .ok (output.tree cfg env) :=
  (output.decoding cfg env gadgets fuel).expands

theorem Output.tree_embedded (output : Output) (cfg : LocalLowering.Config)
    (env : Environment) (index : FormalRV.QEC.Parametric.IdxExpr) :
    output.tree (cfg.embedded index) env = output.tree cfg env := by
  induction output with
  | «local» result => rfl
  | seq first second firstIH secondIH => simp only [Output.tree, firstIH, secondIH]
  | guard band body insideIH => simp only [Output.tree, insideIH]

#verify_clean Output.tree_embedded
#verify_clean reservations_attach
#verify_clean Output.reservations
#verify_clean Output.bands
#verify_clean Output.decoding
#verify_clean Output.expands

end FormalRV.Compile.HierarchicalLowering
