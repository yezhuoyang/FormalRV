import FormalRV.Compile.Lowering.Calls.CallConvention
import FormalRV.Compile.Lowering.RecordCompiler.Call.CallHiddenContext

/-!
# Callee scalar and placement scope from the caller

This module derives the callee's scalar and placement scope from the caller (`hidden`, `caller`, `inside`): a
proof context contains administrative variables, while replay returns to the actual source call with its
original context. `actuals`, `scalars`, `placement` and `replay` prove that every actual is evaluated before
any formal is bound, including shadowed formals.
-/

namespace FormalRV.Compile.CallEntryContext

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr MapExpr VarEnv idxVar)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open Instrument (Context)

def hidden (env : Environment) (bases : CallConvention.Bases) : VarEnv :=
  ValidationTraversal.hiddenScalarFormals.zip (bases.indices.map env.eval)

def caller (ctx : Context) (env : Environment) (bases : CallConvention.Bases) : Context :=
  { ctx with env := hidden env bases ++ ctx.env }

def inside (ctx : Context) (env : Environment) (bases : CallConvention.Bases)
    (g : PPMGadget) (args : List GExpr) : Context :=
  (caller ctx env bases).called g args (.gen (.var idxVar))

theorem actuals (env : Environment) (ctx : Context) (bases : CallConvention.Bases)
    (source : List GExpr) (target : List IdxExpr)
    (same : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (lowered : List.Forall₂ (fun s t ↦ SourceIndex.lower s = some t) source target)
    (free : ∀ row ∈ hidden env bases, ∀ e ∈ source, row.1 ∉ e.freeVars []) :
    source.map (caller ctx env bases).index = target.map env.eval := by
  induction lowered with
  | nil => rfl
  | @cons s t ss ts lowered rest ih =>
      simp only [List.map_cons]
      congr 1
      · exact (CallHiddenContext.index ctx (hidden env bases) s
          (fun row member ↦ free row member s List.mem_cons_self)).trans
          (LoopSourceContext.index same arrays lowered)
      · exact ih (fun row member e present ↦ free row member e (List.mem_cons_of_mem _ present))

theorem scalars (env : Environment) (ctx : Context) (bases : CallConvention.Bases)
    (g : PPMGadget) (source : List GExpr) (target : List IdxExpr)
    (same : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (lowered : List.Forall₂ (fun s t ↦ SourceIndex.lower s = some t) source target)
    (free : ∀ row ∈ hidden env bases, ∀ e ∈ source, row.1 ∉ e.freeVars []) :
    LoopSourceContext.Scalars (CallConvention.environment env g.params target bases)
      (inside ctx env bases g source) := by
  have values := actuals env ctx bases source target same arrays lowered free
  funext name
  have agree := SourceScope.prepend [name] ctx.env env.vars
    (g.params.zip (target.map env.eval) ++ hidden env bases)
    (fun key _ ↦ (congrFun same key).trans (SourceScope.scalar_lookup _ _).symm)
  simp only [inside, Context.called, values]
  simpa only [caller, CallConvention.environment,
    ← List.append_assoc, hidden] using!
      (agree name (by simp)).trans (SourceScope.scalar_lookup _ _)

theorem placement (env : Environment) (ctx : Context) (bases : CallConvention.Bases)
    (g : PPMGadget) (args : List GExpr)
    (placed : AffinePlacement.AtBase ctx (env.eval bases.dataBase)) :
    AffinePlacement.AtBase (inside ctx env bases g args) (env.eval bases.dataBase) :=
  AffinePlacement.called (caller ctx env bases) _ g args placed

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem replay (gadgets : PPMGadgetEnv) (fuel : Nat) (env : Environment) (ctx : Context)
    (bases : CallConvention.Bases) (name : String) (g : PPMGadget) (args : List GExpr)
    (found : gadgets.find? (fun g ↦ g.name == name) = some g)
    (arity : g.params.length = args.length)
    (free : ∀ row ∈ hidden env bases,
      row.1 ∉ (QParamPPMAST.call name args (.gen (.var idxVar))).scalarNames)
    (fresh : ∀ row ∈ hidden env bases, ∀ g ∈ gadgets, row.1 ∉ g.body.scalarNames)
    (matched : SparseReplay.Derivation code decls before
      (SourceExecution.expand gadgets fuel (inside ctx env bases g args) g.body) target after) :
    SparseReplay.Derivation code decls before
      (SourceExecution.expand gadgets (fuel + 1) ctx (.call name args (.gen (.var idxVar))))
      target after := by
  apply CallHiddenContext.replay gadgets (fuel + 1) ctx (hidden env bases) _ free fresh
  simpa only [SourceExecution.expand, SourceExecution.expandBody, found, arity, ↓reduceIte]
    using! matched

#verify_clean actuals
#verify_clean scalars
#verify_clean placement
#verify_clean replay

end FormalRV.Compile.CallEntryContext
