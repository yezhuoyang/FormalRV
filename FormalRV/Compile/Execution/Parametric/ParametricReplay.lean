import FormalRV.Compile.Execution.Dynamic.DynamicReplaySimulation

/-!
# Uniform composition of matched loop bodies

This module composes independently matched loop bodies uniformly (`range`, with `range_erases`,
`range_cursors`, `headfirst` and `empty_range`). The induction quantifies over all trip counts and all
parameter-dependent cursor paths; no list of witness environments is enumerated. Each body may itself be a
nested loop, call expansion or retained runtime guard.
-/

namespace FormalRV.Compile.ParametricReplay

open FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)
open DynamicReplay (Plan)

def range (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (decls : List (String × String × Nat)) (cursors : Nat → List Cursor)
    (source : Nat → SourceExecution.Action) (target : Nat → List GuardedTargetExecution.Action)
    (count start : Nat)
    (steps : ∀ i, start ≤ i → i < start + count →
      Plan code decls (cursors i) (source i) (target i) (cursors (i + 1))) :
    Plan code decls (cursors start)
      (SourceExecution.sequence ((List.range' start count).map source))
      (((List.range' start count).map target).flatten) (cursors (start + count)) := by
  induction count generalizing start with
  | zero => simpa using! Plan.skip (code := code) (decls := decls) (cursors start)
  | succ count ih =>
      have first := steps start (Nat.le_refl _) (by omega)
      have rest := ih (start + 1) (fun i hlo hhi ↦ steps i (by omega) (by omega))
      simpa [List.range', SourceExecution.sequence, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using! Plan.seq first rest

theorem range_erases (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (decls : List (String × String × Nat)) (cursors : Nat → List Cursor)
    (source : Nat → SourceExecution.Action) (target : Nat → List GuardedTargetExecution.Action)
    (count start : Nat)
    (steps : ∀ i, start ≤ i → i < start + count →
      Plan code decls (cursors i) (source i) (target i) (cursors (i + 1)))
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P) :
    ((range code decls cursors source target count start steps).run leaf state).map
        GuardedObservation.State.physical =
      GuardedTargetExecution.run leaf
        (GuardedTargetExecution.sequence (((List.range' start count).map target).flatten))
        state.physical :=
  Plan.erases _ leaf state

theorem range_cursors (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (decls : List (String × String × Nat)) (cursors : Nat → List Cursor)
    (source : Nat → SourceExecution.Action) (target : Nat → List GuardedTargetExecution.Action)
    (count start : Nat)
    (steps : ∀ i, start ≤ i → i < start + count →
      Plan code decls (cursors i) (source i) (target i) (cursors (i + 1)))
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P)
    (initial : state.cursor ∈ cursors start) :
    ∀ next ∈ (range code decls cursors source target count start steps).run leaf state,
      next.cursor ∈ cursors (start + count) :=
  Plan.cursors _ leaf state initial

theorem headfirst (calls : SourceExecution.CallExpansion) (ctx : Instrument.Context)
    (name : String) (lo hi : FormalRV.Shor.Program.GateLang.GExpr) (body : QParamPPMAST) :
    SourceExecution.expandBody calls ctx (.forRangeH name lo hi body) =
      SourceExecution.expandBody calls ctx (.forRange name lo hi body) := rfl

theorem empty_range (calls : SourceExecution.CallExpansion) (ctx : Instrument.Context)
    (name : String) (lo hi : FormalRV.Shor.Program.GateLang.GExpr) (body : QParamPPMAST)
    (empty : ctx.index hi ≤ ctx.index lo) :
    SourceExecution.expandBody calls ctx (.forRange name lo hi body) = .skip := by
  simp [SourceExecution.expandBody, Nat.sub_eq_zero_of_le empty, SourceExecution.sequence]

#verify_clean range
#verify_clean range_erases
#verify_clean range_cursors
#verify_clean headfirst
#verify_clean empty_range

end FormalRV.Compile.ParametricReplay
