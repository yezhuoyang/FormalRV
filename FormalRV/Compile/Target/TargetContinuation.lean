import FormalRV.Compile.Target.TargetComposition
import FormalRV.Compile.Source.SourceComposition

/-!
# Target derivations composed with their continuation

This module composes emitted target syntax and its continuation without assuming a new expansion
receipt. `attach` joins two decoded trees (`spine_attach`, `atoms_attach`, `run_attach`), and `append`
with `budget` and `expanded` composes two derivations: internal loop and call bodies keep their
original trees and only the outer suffix is attached. The resulting spine is exactly the source
sequence's concatenation (`source_sequence`).
-/

namespace FormalRV.Compile.TargetContinuation

open FormalRV.QParamQEC.Syntax
open GuardedTargetExecution (Action)
open TargetComposition (Derivation)

def attach : Action → Action → Action
  | .skip, next => next
  | .seq first second, next => .seq first (attach second next)
  | first, next => .seq first next

theorem spine_attach (first second : Action) :
    DynamicPreparationMatch.spine (attach first second) =
      DynamicPreparationMatch.spine first ++ DynamicPreparationMatch.spine second := by
  induction first with
  | skip => rfl
  | atom action => rfl
  | seq a b ha hb => simp [attach, DynamicPreparationMatch.spine, hb, List.append_assoc]
  | guard selectors body ih => rfl

theorem atoms_attach (first second : Action) :
    GuardedTargetExecution.atoms (attach first second) =
      GuardedTargetExecution.atoms first ++ GuardedTargetExecution.atoms second := by
  induction first with
  | skip => rfl
  | atom action => rfl
  | seq a b ha hb => simp [attach, GuardedTargetExecution.atoms, hb, List.append_assoc]
  | guard selectors body ih => rfl

theorem run_attach (leaf : TargetExecution.Action → TargetExecution.Step α)
    (first second : Action) (state : TargetExecution.State α) :
    GuardedTargetExecution.run leaf (attach first second) state =
      (GuardedTargetExecution.run leaf first state).flatMap
        (GuardedTargetExecution.run leaf second) := by
  induction first generalizing state with
  | skip => simp [attach, GuardedTargetExecution.run]
  | atom action => rfl
  | seq a b ha hb =>
      simp only [attach, GuardedTargetExecution.run, List.flatMap_assoc]
      exact congrArg (fun f ↦ (GuardedTargetExecution.run leaf a state).flatMap f) (funext hb)
  | guard selectors body ih => rfl

noncomputable def budget (d : Derivation gadgets depth fuel ctx program tree) (extra : Nat) :
    Derivation gadgets (depth + extra) fuel ctx program tree := by
  induction d with
  | nil => simpa [Nat.add_right_comm] using! (Derivation.nil (budget := _ + extra))
  | protocol p continuation ih =>
      simpa [Nat.add_right_comm] using! (Derivation.protocol p ih)
  | primitive kind decoded continuation ih =>
      simpa [Nat.add_right_comm] using! (Derivation.primitive kind decoded ih)
  | preparation decoded continuation ih =>
      simpa [Nat.add_right_comm] using! (Derivation.preparation decoded ih)
  | guard selected inside continuation ih₁ ih₂ =>
      simpa [Nat.add_right_comm] using! (Derivation.guard selected ih₁ ih₂)
  | range trees steps continuation ih₁ ih₂ =>
      simpa [Nat.add_right_comm] using! (Derivation.range trees ih₁ ih₂)
  | call resolved body continuation ih₁ ih₂ =>
      simpa [Nat.add_right_comm] using! (Derivation.call resolved ih₁ ih₂)

noncomputable def append (first : Derivation gadgets depth fuel ctx program tree)
    (second : Derivation gadgets extra fuel ctx suffix next) :
    Derivation gadgets (depth + extra) fuel ctx (program ++ suffix) (attach tree next) := by
  induction first with
  | nil => simpa [attach, Nat.add_comm] using! budget second (_ + 1)
  | protocol p continuation ih =>
      simpa [attach, List.append_assoc, Nat.add_right_comm] using!
        (Derivation.protocol p (ih second))
  | primitive kind decoded continuation ih =>
      simpa [attach, Nat.add_right_comm] using! (Derivation.primitive kind decoded (ih second))
  | preparation decoded continuation ih =>
      simpa [attach, Nat.add_right_comm] using! (Derivation.preparation decoded (ih second))
  | guard selected inside continuation ih₁ ih₂ =>
      simpa [attach, Nat.add_right_comm] using!
        (Derivation.guard selected (budget inside extra) (ih₂ second))
  | range trees steps continuation ih₁ ih₂ =>
      simpa [attach, Nat.add_right_comm] using!
        (Derivation.range trees (fun i hi ↦ budget (steps i hi) extra) (ih₂ second))
  | call resolved body continuation ih₁ ih₂ =>
      simpa [attach, Nat.add_right_comm] using!
        (Derivation.call resolved (budget body extra) (ih₂ second))

theorem expanded (first : Derivation gadgets depth fuel ctx program tree)
    (second : Derivation gadgets extra fuel ctx suffix next) :
    GuardedTargetExecution.expand gadgets (depth + extra) fuel ctx (program ++ suffix) =
      .ok (attach tree next) := (append first second).expands

variable {code : CodeBlock}

noncomputable def source_sequence
    (first : SourceComposition.Derivation code decls gadgets fuel ctx a before
      (DynamicPreparationMatch.spine left) middle)
    (second : SourceComposition.Derivation code decls gadgets fuel ctx b middle
      (DynamicPreparationMatch.spine right) after) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.app a b) before
      (DynamicPreparationMatch.spine (attach left right)) after := by
  rw [spine_attach]
  exact .seq first second

#verify_clean spine_attach
#verify_clean atoms_attach
#verify_clean run_attach
#verify_clean budget
#verify_clean append
#verify_clean expanded
#verify_clean source_sequence

end FormalRV.Compile.TargetContinuation
