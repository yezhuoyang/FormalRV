import FormalRV.Compile.Execution.Dynamic.DynamicReplayProducer

/-!
# Quantum composition for generated source-aware replay

This module composes generated source-aware replay quantumly: `related_output`, `correct` and
`certified_correct` hold under explicit `LocalLaws`. The tracker and its physical erasure law are
constructed rather than supplied by an example-specific model.
-/

namespace FormalRV.Compile.DynamicReplaySimulation

open FormalRV.QParamPPM
open DynamicReplay
open DynamicPreparationMatch (reserve)
open DynamicPreparationSimulation (AtCursor Invariant)
open GuardedObservation (State Simulates observe)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

def LocalLaws (law : GuardedPreparationCursor.Cursor → SourceExecution.Action →
    TargetExecution.Action → GuardedPreparationCursor.Cursor → Prop) :
    Plan code decls before source target after → Prop
  | .skip _ => True
  | @Plan.leaf _ _ before after source target _ =>
      List.Forall₂ (fun b a ↦ law b source target a) before after
  | .seq first second => LocalLaws law first ∧ LocalLaws law second
  | .guard inside _ => LocalLaws law inside

private theorem related_output (h : List.Forall₂ R before after) (hx : x ∈ before) :
    ∃ y ∈ after, R x y := by
  induction h with
  | nil => simp at hx
  | @cons a b as bs hab ht ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hab⟩
      · obtain ⟨y, hy, hr⟩ := ih hx
        exact ⟨y, List.mem_cons_of_mem b hy, hr⟩

variable {P L : Type*} [Fintype P]

theorem correct (plan : Plan code decls before program target after)
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (leaf : TargetExecution.Action → TargetExecution.Step (Matrix P P ℂ))
    (observations : ExecutionMatch.Addressing → ObservedPreparationExecution.Kraus P L)
    (initial : CReg → Nat → Bool) (valid : Matrix P P ℂ → Prop)
    (locals : LocalLaws (fun before program instruction after ↦
      Simulates source (observe observations initial) (AtCursor valid before) (AtCursor valid after)
        program (tracked leaf program instruction)) plan) :
    Simulates source (observe observations initial) (Invariant valid before) (Invariant valid after)
      program (plan.run leaf) := by
  induction plan with
  | skip before => exact GuardedObservation.simulates_skip source _ _
  | @leaf before after program target matched =>
      intro state hs
      obtain ⟨next, hn, hm⟩ := related_output locals hs.1
      have result := hm state ⟨rfl, hs.2⟩
      exact ⟨result.1, fun output ho ↦
        ⟨(result.2 output ho).1 ▸ hn, (result.2 output ho).2⟩⟩
  | seq first second ih₁ ih₂ =>
      exact GuardedObservation.simulates_seq source _ _ _ _ _ _ _ _ (ih₁ locals.1) (ih₂ locals.2)
  | @guard before taken ctx site body target pair inside selector ih =>
      have bodyLaw : Simulates source (observe observations initial) (Invariant valid before)
          (Invariant valid (taken ++ before.map
            (fun c ↦ reserve c (GuardedExecutionSimulation.reservations target))))
          body (inside.run leaf) := by
        intro state hs
        have result := ih locals state hs
        exact ⟨result.1, fun next hn ↦
          ⟨List.mem_append_left _ (result.2 next hn).1, (result.2 next hn).2⟩⟩
      apply GuardedObservation.simulates_guard source (observe observations initial)
        (Invariant valid before) _ ctx site body (fun state ↦ state.physical.outcomes pair)
        (inside.run leaf) (fun state ↦ state.reserve
          (GuardedExecutionSimulation.reservations target)) bodyLaw
      · intro state hs
        exact GuardedObservation.observe_selector observations initial state ctx site pair
          (selector state.cursor hs.1)
      · intro state _
        exact GuardedObservation.observe_reserve observations initial state _
      · intro state hs
        exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨state.cursor, hs.1, rfl⟩), hs.2⟩

/-- Both equations concern the same generated outputs; no tracker or physical-erasure premise
is accepted from the caller. Each output carries its own active port and latest record map. -/
theorem certified_correct
    (c : DynamicReplayProducer.Certificate code decls [before] program target)
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (leaf : TargetExecution.Action → TargetExecution.Step (Matrix P P ℂ))
    (observations : ExecutionMatch.Addressing → ObservedPreparationExecution.Kraus P L)
    (initial : CReg → Nat → Bool) (valid : Matrix P P ℂ → Prop)
    (locals : LocalLaws (fun before program instruction after ↦
      Simulates source (observe observations initial) (AtCursor valid before) (AtCursor valid after)
        program (tracked leaf program instruction)) c.plan)
    (state : State (Matrix P P ℂ)) (hs : AtCursor valid before state) :
    (c.plan.run leaf state).map State.physical =
        GuardedTargetExecution.run leaf target state.physical ∧
      SourceExecution.run source program (observe observations initial state) =
        .ok ((c.plan.run leaf state).map (observe observations initial)) ∧
      ∀ next ∈ c.plan.run leaf state, Invariant valid c.after next := by
  exact ⟨c.erases leaf state,
    correct c.plan source leaf observations initial valid locals state ⟨by simp [hs.1], hs.2⟩⟩

#verify_clean LocalLaws
#verify_clean correct
#verify_clean certified_correct

end FormalRV.Compile.DynamicReplaySimulation
