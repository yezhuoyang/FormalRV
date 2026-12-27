import FormalRV.Compile.Execution.Parametric.ParametricReplay

/-!
# Structural loop laws for the source and target interpreters

This module proves structural loop and call laws for the independent source and target interpreters
(`target_range`, `spine_sequence`, `source_range_plan`, `target_call`, `source_call`). Body obligations are
local to an arbitrary iteration, so nesting does not require enumerating parameter values. Bounds are
evaluated before binding the loop variable, preserving lexical scope.
-/

namespace FormalRV.Compile.ParametricExpansion

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GExpr)
open GuardedPreparationCursor (Cursor)

theorem mapM_success (xs : List α) (f : α → Except String β) (g : α → β)
    (success : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.mapM_cons, success x (by simp),
        ih (fun y hy ↦ success y (by simp [hy])), List.map_cons]
      rfl

theorem target_range (gadgets : List Gadget) (budget fuel : Nat)
    (ctx : TargetExecution.Context) (name : String) (lo hi : IdxExpr) (body : Prog)
    (trees : Nat → GuardedTargetExecution.Action)
    (steps : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
      GuardedTargetExecution.expand gadgets (budget + 1) fuel
        { ctx with environment := { ctx.environment with
          vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } }
        body.spine = .ok (trees i)) :
    GuardedTargetExecution.expand gadgets (budget + 2) fuel ctx
      [.forRange name lo hi body] =
        .ok (.seq (GuardedTargetExecution.sequence
          ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map trees)) .skip) := by
  have bodies := mapM_success (List.range (ctx.environment.eval hi - ctx.environment.eval lo))
    (fun i ↦ GuardedTargetExecution.expand gadgets (budget + 1) fuel
      { ctx with environment := { ctx.environment with
        vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } } body.spine)
    trees (fun i hi ↦ steps i (List.mem_range.mp hi))
  simpa only [GuardedTargetExecution.expand, TranslationValidation.readPrefix] using!
    congrArg (fun result ↦ result.map (fun xs ↦
      GuardedTargetExecution.Action.seq (GuardedTargetExecution.sequence xs) .skip)) bodies

theorem spine_sequence (trees : List GuardedTargetExecution.Action) :
    DynamicPreparationMatch.spine (GuardedTargetExecution.sequence trees) =
      (trees.map DynamicPreparationMatch.spine).flatten := by
  induction trees with
  | nil => rfl
  | cons x xs ih => simp [GuardedTargetExecution.sequence, DynamicPreparationMatch.spine, ih]

def source_range_plan (code : CodeBlock) (decls : List (String × String × Nat))
    (calls : SourceExecution.CallExpansion) (ctx : Instrument.Context)
    (name : String) (lo hi : GExpr) (body : QParamPPMAST)
    (cursors : Nat → List Cursor) (target : Nat → List GuardedTargetExecution.Action)
    (steps : ∀ i < ctx.index hi - ctx.index lo,
      DynamicReplay.Plan code decls (cursors i)
        (SourceExecution.expandBody calls
          { ctx with env := (name, ctx.index lo + i) :: ctx.env } body)
        (target i) (cursors (i + 1))) :
    DynamicReplay.Plan code decls (cursors 0)
      (SourceExecution.expandBody calls ctx (.forRange name lo hi body))
      (((List.range (ctx.index hi - ctx.index lo)).map target).flatten)
      (cursors (ctx.index hi - ctx.index lo)) := by
  simpa only [List.range'_eq_map_range, List.map_map, Nat.zero_add] using!
    ParametricReplay.range code decls cursors
      (fun i ↦ SourceExecution.expandBody calls
        { ctx with env := (name, ctx.index lo + i) :: ctx.env } body)
      target (ctx.index hi - ctx.index lo) 0 (fun i _ hi ↦ steps i (by omega))

theorem target_call (gadgets : List Gadget) (budget fuel : Nat)
    (ctx inside : TargetExecution.Context) (name : String) (args : List IdxExpr)
    (gadget : Gadget) (tree : GuardedTargetExecution.Action)
    (resolved : TargetExecution.called gadgets ctx name args = .ok (inside, gadget))
    (body : GuardedTargetExecution.expand gadgets (budget + 1) fuel inside gadget.gbody.spine =
      .ok tree) :
    GuardedTargetExecution.expand gadgets (budget + 2) (fuel + 1) ctx [.call name args] =
      .ok (.seq tree .skip) := by
  simp only [GuardedTargetExecution.expand, TranslationValidation.readPrefix, resolved] at ⊢ body
  simpa only [Except.bind, Bind.bind, pure, Pure.pure] using!
    congrArg (fun result ↦ result.map (fun action ↦
      GuardedTargetExecution.Action.seq action .skip)) body

theorem source_call (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (name : String) (args : List GExpr) (placement : FormalRV.Shor.Program.GateLang.MapExpr)
    (gadget : PPMGadget)
    (resolved : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (arity : gadget.params.length = args.length) :
    SourceExecution.expand gadgets (fuel + 1) ctx (.call name args placement) =
      SourceExecution.expand gadgets fuel (ctx.called gadget args placement) gadget.body := by
  simp only [SourceExecution.expand, SourceExecution.expandBody, resolved, arity, ↓reduceIte]

#verify_clean target_call
#verify_clean source_call
#verify_clean mapM_success
#verify_clean target_range
#verify_clean spine_sequence
#verify_clean source_range_plan

end FormalRV.Compile.ParametricExpansion
