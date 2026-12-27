import FormalRV.Compile.Lowering.Calls.FramedTargetAtoms
import FormalRV.Compile.Target.TargetDerivationProducer

/-!
# Emitted-body derivations under an enclosing resource frame

This module constructs the complete emitted-body derivation under any enclosing resource frame: `construct`
and `certificate` reframe a derivation and its certificate, and `expands` shows the reframed expansion
succeeds with the same syntax and call budgets, including inside retained loops and nested calls. Protocols
are decoded from their original syntax under the composed frame; the construction does not equate nested
additions with a different raw protocol.
-/

namespace FormalRV.Compile.FramedTargetDerivation

open FormalRV.QParamQEC.Syntax
open ValidationTraversal (CallFrame)
open TargetCallFrame (reframe)
open TargetComposition (Derivation)
open TargetDerivationProducer (Certificate)
open GuardedTargetExecution (Action)

private def witness (result : Except String α) (success : ∃ value, result = .ok value) :
    { value // result = .ok value } :=
  match h : result with
  | .ok value => ⟨value, rfl⟩
  | .error message => False.elim (by
      obtain ⟨value, accepted⟩ := success
      cases accepted)

noncomputable def construct (d : Derivation gadgets budget fuel ctx input tree)
    (outer : CallFrame) : Certificate gadgets budget fuel (reframe outer ctx) input := by
  induction d with
  | nil => exact ⟨.skip, .nil⟩
  | protocol p continuation ih => exact ⟨_, .protocol p ih.derivation⟩
  | primitive kind accepted continuation ih =>
      let decoded := witness _ (FramedTargetAtoms.primitive _ outer _ kind accepted)
      exact ⟨_, .primitive kind decoded.property ih.derivation⟩
  | preparation accepted continuation ih =>
      let decoded := witness _ (FramedTargetAtoms.preparation _ outer _ _ accepted)
      exact ⟨_, .preparation decoded.property ih.derivation⟩
  | @guard budget fuel ctx ss body rest pairs tree tail selected inside continuation ih₁ ih₂ =>
      have moved := FramedTargetAtoms.selectors ctx outer ss
      rw [selected] at moved
      exact ⟨_, .guard moved ih₁.derivation ih₂.derivation⟩
  | @range budget fuel ctx name lo hi body rest tail trees steps continuation ih₁ ih₂ =>
      let moved : Nat → Action := fun i ↦
        if h : i < ctx.environment.eval hi - ctx.environment.eval lo then
          (ih₁ i h).tree else .skip
      refine ⟨_, .range moved ?_ ih₂.derivation⟩
      intro i bound
      have bound' : i < ctx.environment.eval hi - ctx.environment.eval lo := bound
      simpa only [moved, dite_eq_left bound'] using! (ih₁ i bound').derivation
  | call resolved body continuation ih₁ ih₂ =>
      exact ⟨_, .call (TargetCallFrame.resolved _ _ _ _ _ _ resolved outer)
        ih₁.derivation ih₂.derivation⟩

theorem expands (d : Derivation gadgets budget fuel ctx input tree) (outer : CallFrame) :
    GuardedTargetExecution.expand gadgets budget fuel (reframe outer ctx) input =
      .ok (construct d outer).tree := (construct d outer).derivation.expands

noncomputable def certificate (d : Certificate gadgets budget fuel ctx input)
    (outer : CallFrame) : Certificate gadgets budget fuel (reframe outer ctx) input :=
  construct d.derivation outer

#verify_clean construct
#verify_clean expands
#verify_clean certificate

end FormalRV.Compile.FramedTargetDerivation
