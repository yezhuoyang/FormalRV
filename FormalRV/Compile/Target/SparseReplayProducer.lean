import FormalRV.Compile.Target.SparseReplay

/-!
# Proof-producing matching of sparse allocation bands

This module defines proof-producing matching of real allocation bands, including gaps left by parameter
branches and loop pitches. `gap` and `ceiling` compute the administrative advance (monotone by
`advance_monotone`, bounded under guards by `guard_ceiling`), and `certify` and `certifyAll` build a
`Certificate` from a `Prefix` (`Certificate.erases`, `certify_leaf_complete`); `summary`,
`summary_seq` and `summary_guard` give its cursor summary. Backward allocation and incorrect
species/band sizes are rejected by the unchanged exact atom matcher after a monotone administrative
advance.
-/

namespace FormalRV.Compile.SparseReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedTargetExecution (Action)
open DynamicPreparationMatch (spine checkAtoms)

def gap (target : TargetExecution.Action) (cursor : Cursor) : Nat :=
  match target with
  | .preparation _ _ band => band.1 - cursor.reserved
  | _ => 0

def ceiling : Action → Nat
  | .skip => 0
  | .atom (.preparation _ _ band) => band.2
  | .atom _ => 0
  | .seq first second => max (ceiling first) (ceiling second)
  | .guard _ body => ceiling body

theorem advance_monotone (amount : Cursor → Nat) (cursor : Cursor) :
    cursor.reserved ≤ (advance amount cursor).reserved := Nat.le_add_right _ _

theorem guard_ceiling (target : Action) (cursor : Cursor) :
    ceiling target ≤ (advance (fun c ↦ ceiling target - c.reserved) cursor).reserved := by
  change ceiling target ≤ cursor.reserved + (ceiling target - cursor.reserved)
  omega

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
      let checked ← checkAtoms code decls source target (before.map (advance (gap target)))
      return ⟨checked.val, [.atom target], rest, rfl,
        .reserve (gap target) (.checked (.leaf checked.property))⟩
  | _ => none

def certify (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (source : SourceExecution.Action) (input : List Action) :
    Option (Prefix code decls before source input) :=
  match source with
  | .skip => some ⟨before, [], input, rfl, .checked (.skip before)⟩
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
              let amount := fun c : Cursor ↦ ceiling target - c.reserved
              return ⟨inside.after ++ before.map (advance amount),
                [.guard [pair] target], rest, rfl,
                .guard amount (by simpa only [hc] using! inside.plan) hs⟩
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

theorem Certificate.erases (c : Certificate code decls before source target)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P) :
    (c.plan.run leaf state).map GuardedObservation.State.physical =
      GuardedTargetExecution.run leaf target state.physical := by
  rw [c.plan.erases, DynamicReplay.target_run_spine]

private theorem certify_leaf_of_atom
    (head : PreparationMatch.Atom code decls first source target last)
    (h : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target)
      (before.map (advance (gap target))) after)
    (rest : List Action) :
    (certify code decls before source (.atom target :: rest)).map
      (fun r ↦ (r.after, r.consumed, r.rest)) = some (after, [.atom target], rest) := by
  have hc := DynamicAtomCoverage.checkAtoms_complete h
  cases head with
  | preparation hk => simp [certify, atomPrefix, hc]
  | ordinary hm => cases hm <;> simp [certify, atomPrefix, hc]

theorem certify_leaf_complete
    (h : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target)
      (before.map (advance (gap target))) after)
    (hb : before ≠ []) (rest : List Action) :
    (certify code decls before source (.atom target :: rest)).map
      (fun r ↦ (r.after, r.consumed, r.rest)) = some (after, [.atom target], rest) := by
  cases shifted : before.map (advance (gap target)) with
  | nil => exact False.elim (hb (List.map_eq_nil_iff.mp shifted))
  | cons first tail =>
    rw [shifted] at h
    cases h with
    | cons head tail =>
      exact certify_leaf_of_atom head (by simpa only [shifted] using! List.Forall₂.cons head tail)
        rest

def summary (code : CodeBlock) (decls : List (String × String × Nat)) (before : List Cursor)
    (source : SourceExecution.Action) (input : List Action) :=
  (certify code decls before source input).map (fun r ↦ (r.after, r.consumed, r.rest))

theorem summary_seq (code : CodeBlock) (decls : List (String × String × Nat))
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

theorem summary_guard (code : CodeBlock) (decls : List (String × String × Nat))
    (before : List Cursor) (ctx : Instrument.Context) (site : CSite)
    (body : SourceExecution.Action) (target : Action) (pair : TargetExecution.Pair)
    (rest : List Action)
    (hs : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
    summary code decls before (.guard ctx site body) (.guard [pair] target :: rest) =
      (summary code decls before body (spine target)).bind (fun inside ↦
        if inside.2.2 = [] then some
          (inside.1 ++ before.map (advance (fun c ↦ ceiling target - c.reserved)),
            [.guard [pair] target], rest)
        else none) := by
  unfold summary
  cases hi : certify code decls before body (spine target) with
  | none => simp [certify, hi]
  | some r =>
    by_cases hr : r.rest = [] <;> simp [certify, hi, hr]
    exact hs

#verify_clean summary_seq
#verify_clean summary_guard
#verify_clean certify_leaf_complete
#verify_clean advance_monotone
#verify_clean guard_ceiling
#verify_clean certify
#verify_clean certifyAll
#verify_clean Certificate.erases

end FormalRV.Compile.SparseReplay
