import FormalRV.Compile.Execution.Guarded.GuardedPreparationCursor
import FormalRV.Compile.Execution.ObservedPreparationExecution

/-!
# Branch-dependent observation for retained guards

This module defines branch-dependent observation for retained guards. Quantum decoding depends on the active
source-to-physical addresses, not the compiler's reservation counter (`observe`, `observe_reserve`,
`reserve_physical`), so a skipped guard can reserve all its syntactic allocations while preserving the
source-visible state. The composition lemmas (`simulates_skip`, `simulates_seq`, `simulates_guard`) retain
each branch's own cursor and newest-writer record map.
-/

namespace FormalRV.Compile.GuardedObservation

open FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)
open ObservedPreparationExecution (Kraus observeState)

structure State (P : Type*) where
  cursor : Cursor
  physical : TargetExecution.State P

def State.reserve (state : State P) (count : Nat) : State P :=
  { state with cursor := { state.cursor with reserved := state.cursor.reserved + count } }

noncomputable def observe {P L : Type*} [Fintype P]
    (observations : ExecutionMatch.Addressing → Kraus P L)
    (initial : CReg → Nat → Bool) (state : State (Matrix P P ℂ)) :
    Instrument.State (Matrix L L ℂ) :=
  observeState (observations state.cursor.addressing) state.cursor.records initial state.physical

theorem observe_reserve {P L : Type*} [Fintype P]
    (observations : ExecutionMatch.Addressing → Kraus P L)
    (initial : CReg → Nat → Bool) (state : State (Matrix P P ℂ)) (count : Nat) :
    observe observations initial (state.reserve count) = observe observations initial state := rfl

theorem reserve_physical (state : State P) (count : Nat) :
    (state.reserve count).physical = state.physical := rfl

theorem observe_selector {P L : Type*} [Fintype P]
    (observations : ExecutionMatch.Addressing → Kraus P L)
    (initial : CReg → Nat → Bool) (state : State (Matrix P P ℂ))
    (ctx : Instrument.Context) (site : CSite) (pair : TargetExecution.Pair)
    (h : state.cursor.records.lookup site.reg (ctx.index site.idx) = some pair) :
    (observe observations initial state).records site.reg (ctx.index site.idx) =
      state.physical.outcomes pair :=
  ExecutionSimulation.observe_selector state.cursor.records initial state.physical
    site.reg (ctx.index site.idx) pair h

/-- The target state may contain branch-local proof bookkeeping; observation erases it. -/
def Simulates (leaf : Instrument.LeafAlgebra L) (observation : P → Instrument.State L)
    (before after : P → Prop) (source : SourceExecution.Action) (target : P → List P) : Prop :=
  ∀ state, before state →
    SourceExecution.run leaf source (observation state) =
      .ok ((target state).map observation) ∧
    ∀ next ∈ target state, after next

theorem simulates_skip (leaf : Instrument.LeafAlgebra L)
    (observation : P → Instrument.State L) (invariant : P → Prop) :
    Simulates leaf observation invariant invariant .skip (fun state ↦ [state]) := by
  intro state hs
  exact ⟨rfl, fun next hn ↦ by simpa only [List.mem_singleton.mp hn] using! hs⟩

private theorem collect_map (step : Instrument.Step L) (target : P → List P)
    (observation : P → Instrument.State L) (states : List P)
    (h : ∀ state ∈ states,
      step (observation state) = .ok ((target state).map observation)) :
    Instrument.collect step (states.map observation) =
      .ok ((states.flatMap target).map observation) := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
      have hhead := h state List.mem_cons_self
      have hrest := ih (fun next hn ↦ h next (List.mem_cons_of_mem state hn))
      simp only [List.map_cons, Instrument.collect, hhead, hrest, List.flatMap_cons,
        List.map_append]

theorem simulates_seq (leaf : Instrument.LeafAlgebra L)
    (observation : P → Instrument.State L) (before middle after : P → Prop)
    (first second : SourceExecution.Action) (left right : P → List P)
    (ha : Simulates leaf observation before middle first left)
    (hb : Simulates leaf observation middle after second right) :
    Simulates leaf observation before after (.seq first second)
      (fun state ↦ (left state).flatMap right) := by
  intro state hs
  obtain ⟨hl, hv⟩ := ha state hs
  constructor
  · simp only [SourceExecution.run, hl, Instrument.follow]
    exact collect_map _ _ _ _ (fun next hn ↦ (hb next (hv next hn)).1)
  · intro next hn
    obtain ⟨middle, hm, hnext⟩ := List.mem_flatMap.mp hn
    exact (hb middle (hv middle hm)).2 next hnext

/-- The guard predicate is read once before the body can overwrite its source record.
The false branch may change reservation bookkeeping, but must preserve observation. -/
theorem simulates_guard (leaf : Instrument.LeafAlgebra L)
    (observation : P → Instrument.State L) (before after : P → Prop)
    (ctx : Instrument.Context) (site : CSite) (body : SourceExecution.Action)
    (predicate : P → Bool) (taken : P → List P) (reserve : P → P)
    (hbody : Simulates leaf observation before after body taken)
    (hselector : ∀ state, before state →
      (observation state).records site.reg (ctx.index site.idx) = predicate state)
    (hreserve : ∀ state, before state → observation (reserve state) = observation state)
    (hvalid : ∀ state, before state → after (reserve state)) :
    Simulates leaf observation before after (.guard ctx site body)
      (fun state ↦ if predicate state then taken state else [reserve state]) := by
  intro state hs
  by_cases hp : predicate state = true
  · simpa only [SourceExecution.run, hselector state hs, hp, ite_true] using! hbody state hs
  · have hp' : predicate state = false := Bool.eq_false_iff.mpr hp
    constructor
    · simp only [SourceExecution.run, hselector state hs, hp', Bool.false_eq_true, ite_false,
        Instrument.pureStep, List.map_cons, List.map_nil, hreserve state hs]
    · intro next hn
      simp only [hp', Bool.false_eq_true, ite_false, List.mem_singleton] at hn
      subst next
      exact hvalid state hs

#verify_clean observe_reserve
#verify_clean reserve_physical
#verify_clean observe_selector
#verify_clean simulates_skip
#verify_clean simulates_seq
#verify_clean simulates_guard

end FormalRV.Compile.GuardedObservation
