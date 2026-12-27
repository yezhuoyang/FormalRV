import FormalRV.Compile.Execution.Dynamic.DynamicReplaySimulation

/-!
# Replay with unused allocation slots

This module defines replay with unused allocation slots. A `Plan` interleaves matched atoms with
administrative cursor advances (`advance`, `advanceState`), and `Plan.run` executes it. These
reservations change neither physical execution nor source observation (`Plan.erases`, `Plan.cursors`),
and `Plan.correct` proves the plan correct from the existing matched-atom laws `LocalLaws` alone, with
no new quantum axiom. Existing consecutive-allocation receipts remain unchanged.
-/

namespace FormalRV.Compile.SparseReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedObservation (State Simulates observe)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine reserve)
open DynamicPreparationSimulation (Invariant AtCursor)

def advance (amount : Cursor → Nat) (cursor : Cursor) : Cursor :=
  reserve cursor (amount cursor)

def advanceState (amount : Cursor → Nat) (state : State P) : State P :=
  state.reserve (amount state.cursor)

inductive Plan (code : CodeBlock) (decls : List (String × String × Nat)) :
    List Cursor → SourceExecution.Action → List Action → List Cursor → Type where
  | checked (plan : DynamicReplay.Plan code decls before source target after) :
      Plan code decls before source target after
  | reserve (amount : Cursor → Nat)
      (inside : Plan code decls (before.map (advance amount)) source target after) :
      Plan code decls before source target after
  | seq (first : Plan code decls before a left middle)
      (second : Plan code decls middle b right after) :
      Plan code decls before (.seq a b) (left ++ right) after
  | guard {ctx : Instrument.Context} {site : CSite} {body target pair}
      (amount : Cursor → Nat)
      (inside : Plan code decls before body (spine target) taken)
      (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
      Plan code decls before (.guard ctx site body) [.guard [pair] target]
        (taken ++ before.map (advance amount))

variable {code : CodeBlock}

def Plan.run (leaf : TargetExecution.Action → TargetExecution.Step P) :
    Plan code decls before source target after → State P → List (State P)
  | .checked plan, state => plan.run leaf state
  | .reserve amount inside, state => inside.run leaf (advanceState amount state)
  | .seq first second, state => (first.run leaf state).flatMap (second.run leaf)
  | @Plan.guard _ _ _ _ _ _ _ _ pair amount inside _, state =>
      if state.physical.outcomes pair then inside.run leaf state
      else [advanceState amount state]

private theorem target_append (leaf : TargetExecution.Action → TargetExecution.Step P)
    (left right : List Action) (state : TargetExecution.State P) :
    GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence (left ++ right)) state =
      (GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence left) state).flatMap
        (GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence right)) := by
  induction left generalizing state with
  | nil => simp [GuardedTargetExecution.sequence, GuardedTargetExecution.run]
  | cons head tail ih =>
      simp only [List.cons_append, GuardedTargetExecution.sequence, GuardedTargetExecution.run,
        List.flatMap_assoc]
      exact congrArg (List.flatMap · (GuardedTargetExecution.run leaf head state)) (funext ih)

theorem Plan.erases (plan : Plan code decls before source target after)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : State P) :
    (plan.run leaf state).map State.physical =
      GuardedTargetExecution.run leaf (GuardedTargetExecution.sequence target) state.physical := by
  induction plan generalizing state with
  | checked plan => exact plan.erases leaf state
  | reserve amount inside ih => exact ih (advanceState amount state)
  | seq first second ih₁ ih₂ =>
      simp only [Plan.run, List.map_flatMap, target_append]
      simp_rw [ih₂]
      rw [← List.flatMap_map, ih₁]
  | guard amount inside selector ih =>
      simp only [Plan.run, GuardedTargetExecution.sequence, GuardedTargetExecution.run,
        List.flatMap_singleton', List.all_cons, List.all_nil, Bool.and_true]
      split
      · simpa only [DynamicReplay.target_run_spine] using! ih state
      · rfl

theorem Plan.cursors (plan : Plan code decls before source target after)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : State P)
    (hs : state.cursor ∈ before) :
    ∀ next ∈ plan.run leaf state, next.cursor ∈ after := by
  induction plan generalizing state with
  | checked plan => exact plan.cursors leaf state hs
  | reserve amount inside ih =>
      exact ih (advanceState amount state) (List.mem_map.mpr ⟨state.cursor, hs, rfl⟩)
  | seq first second ih₁ ih₂ =>
      intro next hn
      obtain ⟨middle, hm, hn⟩ := List.mem_flatMap.mp hn
      exact ih₂ middle (ih₁ state hs middle hm) next hn
  | guard amount inside selector ih =>
      intro next hn
      simp only [Plan.run] at hn
      split at hn
      · exact List.mem_append_left _ (ih state hs next hn)
      · have he := List.mem_singleton.mp hn
        subst next
        exact List.mem_append_right _ (List.mem_map.mpr ⟨state.cursor, hs, rfl⟩)

def LocalLaws (law : Cursor → SourceExecution.Action → TargetExecution.Action → Cursor → Prop) :
    Plan code decls before source target after → Prop
  | .checked plan => DynamicReplaySimulation.LocalLaws law plan
  | .reserve _ inside => LocalLaws law inside
  | .seq first second => LocalLaws law first ∧ LocalLaws law second
  | .guard _ inside _ => LocalLaws law inside

variable {P L : Type*} [Fintype P]

/-- Gaps require no new quantum axiom: only the existing matched-atom laws are used. -/
theorem Plan.correct (plan : Plan code decls before program target after)
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (leaf : TargetExecution.Action → TargetExecution.Step (Matrix P P ℂ))
    (observations : ExecutionMatch.Addressing → ObservedPreparationExecution.Kraus P L)
    (initial : CReg → Nat → Bool) (valid : Matrix P P ℂ → Prop)
    (locals : LocalLaws (fun before program instruction after ↦
      Simulates source (observe observations initial) (AtCursor valid before) (AtCursor valid after)
        program (DynamicReplay.tracked leaf program instruction)) plan) :
    Simulates source (observe observations initial) (Invariant valid before) (Invariant valid after)
      program (plan.run leaf) := by
  induction plan with
  | checked plan =>
      exact DynamicReplaySimulation.correct plan source leaf observations initial valid locals
  | reserve amount inside ih =>
      intro state hs
      exact ih locals (advanceState amount state)
        ⟨List.mem_map.mpr ⟨state.cursor, hs.1, rfl⟩, hs.2⟩
  | seq first second ih₁ ih₂ =>
      exact GuardedObservation.simulates_seq source _ _ _ _ _ _ _ _ (ih₁ locals.1) (ih₂ locals.2)
  | @guard before taken ctx site body target pair amount inside selector ih =>
      have bodyLaw : Simulates source (observe observations initial) (Invariant valid before)
          (Invariant valid (taken ++ before.map (advance amount))) body (inside.run leaf) := by
        intro state hs
        have result := ih locals state hs
        exact ⟨result.1, fun next hn ↦
          ⟨List.mem_append_left _ (result.2 next hn).1, (result.2 next hn).2⟩⟩
      apply GuardedObservation.simulates_guard source (observe observations initial)
        (Invariant valid before) _ ctx site body (fun state ↦ state.physical.outcomes pair)
        (inside.run leaf) (advanceState amount) bodyLaw
      · intro state hs
        exact GuardedObservation.observe_selector observations initial state ctx site pair
          (selector state.cursor hs.1)
      · intro state _
        rfl
      · intro state hs
        exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨state.cursor, hs.1, rfl⟩), hs.2⟩

#verify_clean Plan.run
#verify_clean Plan.erases
#verify_clean Plan.cursors
#verify_clean Plan.correct

end FormalRV.Compile.SparseReplay
