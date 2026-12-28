import FormalRV.Compile.Execution.Parametric.ParametricExpansion

/-!
# Source control-flow composition with local cursor obligations

This module composes source control flow with local cursor obligations: `descending` runs a loop in
the actual reversed source order, and `guarded` joins reserve storage on both runtime outcomes
(`skipped_join_preserves_active`).
-/

namespace FormalRV.Compile.ParametricControlFlow

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Shor.Program.GateLang (GExpr)
open GuardedPreparationCursor (Cursor)
open DynamicReplay (Plan)

def descending (code : CodeBlock) (decls : List (String × String × Nat))
    (calls : SourceExecution.CallExpansion) (ctx : Instrument.Context)
    (name : String) (hi : GExpr) (body : QParamPPMAST)
    (cursors : Nat → List Cursor) (target : Nat → List GuardedTargetExecution.Action)
    (steps : ∀ offset < ctx.index hi,
      Plan code decls (cursors offset)
        (SourceExecution.expandBody calls
          { ctx with env := (name, ctx.index hi - 1 - offset) :: ctx.env } body)
        (target offset) (cursors (offset + 1))) :
    Plan code decls (cursors 0)
      (SourceExecution.expandBody calls ctx (.forRangeDown name hi body))
      (((List.range (ctx.index hi)).map target).flatten) (cursors (ctx.index hi)) := by
  have result := ParametricReplay.range code decls cursors
    (fun offset ↦ SourceExecution.expandBody calls
      { ctx with env := (name, ctx.index hi - 1 - offset) :: ctx.env } body)
    target (ctx.index hi) 0 (fun offset _ h ↦ steps offset (by omega))
  have reverse : (List.range (ctx.index hi)).reverse =
      (List.range (ctx.index hi)).map (fun i ↦ ctx.index hi - 1 - i) := by
    conv_lhs => rw [List.range_eq_range', List.reverse_range']
    simp
  simp only [SourceExecution.expandBody, reverse, List.map_map]
  simpa only [List.range'_eq_map_range, List.map_map, Nat.zero_add] using! result

def guarded (code : CodeBlock) (decls : List (String × String × Nat))
    (calls : SourceExecution.CallExpansion) (ctx : Instrument.Context) (site : CSite)
    (body : QParamPPMAST) (target : GuardedTargetExecution.Action)
    (before taken : List Cursor) (pair : TargetExecution.Pair)
    (inside : Plan code decls before (SourceExecution.expandBody calls ctx body)
      (DynamicPreparationMatch.spine target) taken)
    (selector : ∀ c ∈ before, c.records.lookup site.reg (ctx.index site.idx) = some pair) :
    Plan code decls before (SourceExecution.expandBody calls ctx (.cond site body))
      [.guard [pair] target]
      (taken ++ before.map (fun c ↦ DynamicPreparationMatch.reserve c
        (GuardedExecutionSimulation.reservations target))) :=
  Plan.guard inside selector

theorem skipped_join_preserves_active (c : Cursor) (target : GuardedTargetExecution.Action) :
    (DynamicPreparationMatch.reserve c (GuardedExecutionSimulation.reservations target)).addressing
        =
        c.addressing ∧
      (DynamicPreparationMatch.reserve c (GuardedExecutionSimulation.reservations target)).records =
        c.records := ⟨rfl, rfl⟩

#verify_clean descending
#verify_clean guarded
#verify_clean skipped_join_preserves_active

end FormalRV.Compile.ParametricControlFlow
