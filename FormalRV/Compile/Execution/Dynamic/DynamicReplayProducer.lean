import FormalRV.Compile.Execution.Dynamic.DynamicReplay
import FormalRV.Compile.Execution.Dynamic.DynamicAtomCoverage

/-!
# Producing source-aware replay plans

This module produces source-aware replay plans executably (`certify`, `certifyAll`, `Certificate`). All
branch cursors are checked by the same independent atom matcher; target coverage and runtime source recipes
are retained together (`Certificate.erases`, `Certificate.cursors`, `Certificate.reservations`).
`certify_complete` and `certifyAll_complete` show the producer succeeds whenever the atoms match
(`certify_leaf_complete`, `summary_seq`, `summary_guard`).
-/

namespace FormalRV.Compile.DynamicReplayProducer

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine reserve checkAtoms)
open DynamicReplay (Plan)

structure Prefix (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) where
  after : List Cursor
  consumed : List Action
  rest : List Action
  coverage : input = consumed ++ rest
  plan : Plan code decls before source consumed after

private def atomPrefix (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) :
    Option (Prefix code decls before source input) :=
  match input with
  | .atom target :: rest => do
      let checked ← checkAtoms code decls source target before
      return ⟨checked.val, [.atom target], rest, rfl, .leaf checked.property⟩
  | _ => none

def certify (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) :
    Option (Prefix code decls before source input) :=
  match source with
  | .skip => some ⟨before, [], input, rfl, .skip before⟩
  | .seq first second => do
      let left ← certify code decls before first input
      let right ← certify code decls left.after second left.rest
      return ⟨right.after, left.consumed ++ right.consumed, right.rest,
        left.coverage.trans ((congrArg (List.append left.consumed) right.coverage).trans
          (List.append_assoc _ _ _).symm), .seq left.plan right.plan⟩
  | .guard ctx site body =>
      match input with
      | .guard [pair] target :: rest => do
          if hs : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair then
            let inside ← certify code decls before body (spine target)
            if he : inside.rest = [] then
              have hc : spine target = inside.consumed := by
                simpa only [he, List.append_nil] using! inside.coverage
              return ⟨inside.after ++ before.map
                (fun c ↦ reserve c (GuardedExecutionSimulation.reservations target)),
                [.guard [pair] target], rest, rfl,
                .guard (by simpa only [hc] using! inside.plan) hs⟩
            else none
          else none
      | input => atomPrefix code decls before (.guard ctx site body) input
  | source => atomPrefix code decls before source input

structure Certificate (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (target : Action) where
  after : List Cursor
  plan : Plan code decls before source (spine target) after

def certifyAll (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (target : Action) :
    Option (Certificate code decls before source target) := do
  let checked ← certify code decls before source (spine target)
  if he : checked.rest = [] then
    have hc : spine target = checked.consumed := by
      simpa only [he, List.append_nil] using! checked.coverage
    return ⟨checked.after, by simpa only [hc] using! checked.plan⟩
  else none

variable {code : CodeBlock}

/-- The produced executable plan recovers the independently interpreted physical target. -/
theorem Certificate.erases (c : Certificate code decls before source target)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P) :
    (c.plan.run leaf state).map GuardedObservation.State.physical =
      GuardedTargetExecution.run leaf target state.physical := by
  rw [c.plan.erases, DynamicReplay.target_run_spine]

theorem Certificate.cursors (c : Certificate code decls before source target)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P)
    (hs : state.cursor ∈ before) :
    ∀ next ∈ c.plan.run leaf state, next.cursor ∈ c.after := c.plan.cursors leaf state hs

theorem Certificate.reservations (c : Certificate code decls [before] source target)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P)
    (hs : state.cursor = before) :
    ∀ next ∈ c.plan.run leaf state,
      next.cursor.reserved = before.reserved + GuardedExecutionSimulation.reservations target := by
  simpa only [DynamicPreparationMatch.cost_spine] using! c.plan.reservations leaf state hs

theorem plan_nonempty (p : Plan code decls before source target after) (hb : before ≠ []) :
    after ≠ [] := by
  induction p with
  | skip => exact hb
  | leaf h =>
    intro he
    have hh := h.length_eq
    rw [he, List.length_nil] at hh
    exact hb (by simpa using! hh)
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hb)
  | guard _ _ ih =>
    intro he
    have hh := congrArg List.length he
    simp only [List.length_append, List.length_nil, Nat.add_eq_zero_iff] at hh
    exact ih hb (by simpa using! hh.1)

private theorem certify_leaf_of_atom
    (head : PreparationMatch.Atom code decls first source target last)
    (h : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target) before after)
    (rest : List Action) :
    (certify code decls before source (.atom target :: rest)).map
      (fun r ↦ (r.after, r.consumed, r.rest)) = some (after, [.atom target], rest) := by
  have hc := DynamicAtomCoverage.checkAtoms_complete h
  cases head with
  | preparation hk => simp [certify, atomPrefix, hc]
  | ordinary hm => cases hm <;> simp [certify, atomPrefix, hc]

private theorem certify_leaf_complete
    (h : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target) before after)
    (hb : before ≠ []) (rest : List Action) :
    (certify code decls before source (.atom target :: rest)).map
      (fun r ↦ (r.after, r.consumed, r.rest)) = some (after, [.atom target], rest) := by
  cases before with
  | nil => exact False.elim (hb rfl)
  | cons first tail =>
    cases h with
    | cons head tail => exact certify_leaf_of_atom head (.cons head tail) rest

def summary (code : CodeBlock) (decls : List (String × String × Nat)) (before : List Cursor)
    (source : SourceExecution.Action) (input : List Action) :=
  (certify code decls before source input).map (fun r ↦ (r.after, r.consumed, r.rest))

private theorem summary_seq (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (first second : SourceExecution.Action) (input : List Action) :
    summary code decls before (.seq first second) input =
      (summary code decls before first input).bind (fun left ↦
        (summary code decls left.1 second left.2.2).map (fun right ↦
          (right.1, left.2.1 ++ right.2.1, right.2.2))) := by
  unfold summary
  cases ha : certify code decls before first input with
  | none => simp [certify, ha]
  | some a =>
    cases hb : certify code decls a.after second a.rest <;> simp [certify, ha, hb]

private theorem summary_guard (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (ctx : Instrument.Context) (site : CSite)
    (body : SourceExecution.Action) (target : Action) (pair : TargetExecution.Pair)
    (rest : List Action)
    (hs : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
    summary code decls before (.guard ctx site body) (.guard [pair] target :: rest) =
      (summary code decls before body (spine target)).bind (fun inside ↦
        if inside.2.2 = [] then some
          (inside.1 ++ before.map (fun c ↦ reserve c
            (GuardedExecutionSimulation.reservations target)), [.guard [pair] target], rest)
        else none) := by
  unfold summary
  cases hi : certify code decls before body (spine target) with
  | none => simp [certify, hi]
  | some r =>
    by_cases hr : r.rest = [] <;> simp [certify, hi, hr]
    exact hs

/-- Coverage is stated against a syntactic matching plan, not successful producer output. -/
theorem certify_complete (p : Plan code decls before source target after)
    (hb : before ≠ []) (rest : List Action) :
    summary code decls before source (target ++ rest) = some (after, target, rest) := by
  induction p generalizing rest with
  | skip => simp [summary, certify]
  | leaf h => exact certify_leaf_complete h hb rest
  | @seq before middle after first second left right a b ih₁ ih₂ =>
    rw [List.append_assoc, summary_seq, ih₁ hb (right ++ rest)]
    simpa using! congrArg (Option.map (fun r ↦ (r.1, left ++ r.2.1, r.2.2)))
      (ih₂ (plan_nonempty a hb) rest)
  | @guard before taken ctx site body target pair inside selector ih =>
    have hi := ih hb []
    simp only [List.append_nil] at hi
    rw [List.singleton_append, summary_guard code decls before ctx site body target pair rest
      selector, hi]
    rfl

theorem certifyAll_complete
    (p : Plan code decls before source (spine target) after) (hb : before ≠ []) :
    (certifyAll code decls before source target).isSome = true := by
  have hc := certify_complete p hb []
  simp only [List.append_nil] at hc
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hc
  have hempty := congrArg (fun p ↦ p.2.2) he
  dsimp only at hempty
  simp [certifyAll, hr, hempty]

#verify_clean certify
#verify_clean certifyAll
#verify_clean Certificate.erases
#verify_clean Certificate.cursors
#verify_clean Certificate.reservations
#verify_clean plan_nonempty
#verify_clean certify_complete
#verify_clean certifyAll_complete

end FormalRV.Compile.DynamicReplayProducer
