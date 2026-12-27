import FormalRV.Compile.Execution.Dynamic.DynamicPreparationMatch

/-!
# Quantum composition of generated cursor joins

This module shows that generated cursor joins compose through the existing guarded quantum execution
semantics: `related_output`, `correct` and `certified_correct` conclude under the `Invariant` at each cursor
(`AtCursor`). Local quantum laws (`LocalLaws`) are explicit premises; no example-specific control-flow
invariant is supplied.
-/

namespace FormalRV.Compile.DynamicPreparationSimulation

open FormalRV.QParamPPM
open DynamicPreparationMatch
open GuardedPreparationCursor (Cursor)
open GuardedObservation (State Simulates observe)
open GuardedTargetExecution (Action)
open GuardedExecutionSimulation (run reservations)

theorem run_append (leaf : TargetExecution.Action → State P → List (State P))
    (left right : List Action) (state : State P) :
    run leaf (GuardedTargetExecution.sequence (left ++ right)) state =
      (run leaf (GuardedTargetExecution.sequence left) state).flatMap
        (run leaf (GuardedTargetExecution.sequence right)) := by
  induction left generalizing state with
  | nil => simp [GuardedTargetExecution.sequence, run]
  | cons head tail ih =>
      simp only [List.cons_append, GuardedTargetExecution.sequence, run, List.flatMap_assoc]
      exact congrArg (List.flatMap · (run leaf head state)) (funext ih)

/-- Sequence reassociation removes only skips; guards are still evaluated once on entry. -/
theorem run_spine (leaf : TargetExecution.Action → State P → List (State P))
    (target : Action) (state : State P) :
    run leaf (GuardedTargetExecution.sequence (spine target)) state = run leaf target state := by
  induction target generalizing state with
  | skip => rfl
  | atom target => simp [spine, GuardedTargetExecution.sequence, run]
  | seq first second ih₁ ih₂ =>
      simp only [spine, run_append, ih₁, run]
      exact congrArg (List.flatMap · (run leaf first state)) (funext ih₂)
  | guard pairs body ih => simp [spine, GuardedTargetExecution.sequence, run]

def AtCursor (valid : P → Prop) (cursor : Cursor) (state : State P) : Prop :=
  state.cursor = cursor ∧ valid state.physical.quantum

def Invariant (valid : P → Prop) (cursors : List Cursor) (state : State P) : Prop :=
  state.cursor ∈ cursors ∧ valid state.physical.quantum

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

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- Only the atom pairs present in this generated derivation require local quantum laws. -/
inductive LocalLaws
    (law : Cursor → SourceExecution.Action → TargetExecution.Action → Cursor → Prop) :
    {before : List Cursor} → {program : SourceExecution.Action} → {target : List Action} →
    {after : List Cursor} → Derivation code decls before program target after → Prop where
  | skip (before) : LocalLaws law (.skip before)
  | leaf {before after program instruction}
      {matched : List.Forall₂ (Matched code decls program instruction) before after}
      (laws : List.Forall₂ (fun b a ↦ law b program instruction a) before after) :
      LocalLaws law (.leaf matched)
  | seq {left : Derivation code decls before first leftTarget middle}
      {right : Derivation code decls middle second rightTarget after}
      (a : LocalLaws law left) (b : LocalLaws law right) : LocalLaws law (.seq left right)
  | guard {before taken} {ctx : Instrument.Context} {site : CSite} {body target pair}
      {inside : Derivation code decls before body (spine target) taken}
      (laws : LocalLaws law inside)
      (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
      LocalLaws law (.guard inside selector)

/-- The producer's finite cursor lists supply all sequence and guard postconditions.
Quantum leaf compatibility is still required at each checked source/target atom. -/
theorem correct
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (observations : ExecutionMatch.Addressing → ObservedPreparationExecution.Kraus P L)
    (initial : CReg → Nat → Bool) (valid : Matrix P P ℂ → Prop)
    (tracked : TargetExecution.Action → State (Matrix P P ℂ) → List (State (Matrix P P ℂ)))
    (checked : Derivation code decls before program target after)
    (locals : LocalLaws (fun before program instruction after ↦
      Simulates source (observe observations initial) (AtCursor valid before) (AtCursor valid after)
        program (tracked instruction)) checked) :
    Simulates source (observe observations initial) (Invariant valid before) (Invariant valid after)
      program (run tracked (GuardedTargetExecution.sequence target)) := by
  induction locals with
  | skip before => exact GuardedObservation.simulates_skip source _ _
  | @leaf before after program instruction matched laws =>
      intro state hs
      obtain ⟨next, hn, hm⟩ := related_output laws hs.1
      have result := hm state ⟨rfl, hs.2⟩
      constructor
      · simpa [GuardedTargetExecution.sequence, run] using! result.1
      · intro output ho
        have ho' : output ∈ tracked instruction state := by
          simpa [GuardedTargetExecution.sequence, run] using! ho
        have hr := result.2 output ho'
        exact ⟨hr.1 ▸ hn, hr.2⟩
  | seq left right ih₁ ih₂ =>
      simpa only [Simulates, run_append] using!
        GuardedObservation.simulates_seq source _ _ _ _ _ _ _ _ ih₁ ih₂
  | @guard before taken ctx site body target pair inside laws selector ih =>
      have bodyLaw : Simulates source (observe observations initial) (Invariant valid before)
          (Invariant valid (taken ++ before.map (fun c ↦ reserve c (reservations target))))
          body (run tracked target) := by
        intro state hs
        have result := ih state hs
        rw [run_spine] at result
        exact ⟨result.1, fun next hn ↦
          ⟨List.mem_append_left _ (result.2 next hn).1, (result.2 next hn).2⟩⟩
      have guardLaw := GuardedObservation.simulates_guard source (observe observations initial)
        (Invariant valid before)
        (Invariant valid (taken ++ before.map (fun c ↦ reserve c (reservations target))))
        ctx site body (fun state ↦ [pair].all state.physical.outcomes) (run tracked target)
        (fun state ↦ state.reserve (reservations target)) bodyLaw
        (by
          intro state hs
          simpa using! GuardedObservation.observe_selector observations initial state ctx site pair
            (selector state.cursor hs.1))
        (fun state _ ↦ GuardedObservation.observe_reserve observations initial state _)
        (by
          intro state hs
          exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨state.cursor, hs.1, rfl⟩), hs.2⟩)
      simpa only [Simulates, GuardedTargetExecution.sequence, run, List.flatMap_singleton']
        using! guardLaw

/-- Apply the generated derivation to the original hierarchical target, without tree erasure. -/
theorem certified_correct
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (observations : ExecutionMatch.Addressing → ObservedPreparationExecution.Kraus P L)
    (initial : CReg → Nat → Bool) (valid : Matrix P P ℂ → Prop)
    (tracked : TargetExecution.Action → State (Matrix P P ℂ) → List (State (Matrix P P ℂ)))
    (accepted : (certifyAll code decls [before] program target).isSome = true)
    (locals : LocalLaws (fun before program instruction after ↦
      Simulates source (observe observations initial) (AtCursor valid before) (AtCursor valid after)
        program (tracked instruction))
      ((certifyAll code decls [before] program target).get accepted).property) :
    Simulates source (observe observations initial) (AtCursor valid before)
      (Invariant valid ((certifyAll code decls [before] program target).get accepted).val)
      program (run tracked target) := by
  have h := correct source observations initial valid tracked
    ((certifyAll code decls [before] program target).get accepted).property locals
  simpa only [Simulates, run_spine, Invariant, List.mem_singleton, AtCursor] using! h

#verify_clean run_append
#verify_clean run_spine
#verify_clean correct
#verify_clean certified_correct

end FormalRV.Compile.DynamicPreparationSimulation
