import FormalRV.Compile.Source.CallScopeBoundary
import FormalRV.Contract.Instances.CircSyntax

/-!
# Loop variable renaming and body agreement

This module proves that every supported source resource index is invariant under a fresh bound-variable
renaming (`index`), and lifts body agreement through the existing branch-sensitive interpreter for
ascending loops (`ascending`, `head_first`) and descending loops (`descending`), without unrolling a
concrete bound. Bounds are kept in the enclosing environment. The body premise includes callee
behavior: renaming cannot erase implicit captures.
-/

namespace FormalRV.Compile.LoopRenaming
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM Instrument
set_option autoImplicit false

/-- Every supported source index is invariant under a fresh bound-variable renaming. -/
theorem index (e : GExpr) (old fresh : String) (value : Nat) (env : VarEnv) (arrays : ArrEnv)
    (unused : fresh ∉ e.freeVars []) :
    (e.subst [(old, .var fresh)]).eval ((fresh, value) :: env) arrays =
      e.eval ((old, value) :: env) arrays := by
  rw [FormalRV.Contract.CircIR.eval_subst]
  have hidden : SourceScope.Agrees (e.freeVars []) env ((fresh, value) :: env) :=
    SourceScope.hidden _ env env [(fresh, value)] (by intro name _; rfl) (by
      intro name member
      simpa using! fun equal : name = fresh ↦ unused (equal ▸ member))
  have both := SourceScope.binder _ env ((fresh, value) :: env) hidden old value
  have equal := SourceScope.eval_congr e ((old, value) :: env)
    ((old, value) :: (fresh, value) :: env) arrays
    (fun name member ↦ both name (List.mem_cons_of_mem old member))
  simpa [nexpr_eval] using! equal.symm

/-- Body equivalence lifts through every ascending trip without unrolling a concrete bound. -/
theorem ascending {α : Type} (leaf : LeafAlgebra α) (call : CallAlgebra α)
    (ctx : Context) (old fresh : String) (lo hi : GExpr) (body renamed : QParamPPMAST)
    (inside : ∀ value, evalBody leaf call {ctx with env := (old, value) :: ctx.env} body =
      evalBody leaf call {ctx with env := (fresh, value) :: ctx.env} renamed) :
    evalBody leaf call ctx (.forRange old lo hi body) =
      evalBody leaf call ctx (.forRange fresh lo hi renamed) := by
  funext state
  simp only [evalBody]
  exact congrFun (runIndices_congr _ _ (fun i ↦ inside (ctx.index lo + i)) _) state

theorem head_first {α : Type} (leaf : LeafAlgebra α) (call : CallAlgebra α)
    (ctx : Context) (old fresh : String) (lo hi : GExpr) (body renamed : QParamPPMAST)
    (inside : ∀ value, evalBody leaf call {ctx with env := (old, value) :: ctx.env} body =
      evalBody leaf call {ctx with env := (fresh, value) :: ctx.env} renamed) :
    evalBody leaf call ctx (.forRangeH old lo hi body) =
      evalBody leaf call ctx (.forRangeH fresh lo hi renamed) := by
  exact ascending leaf call ctx old fresh lo hi body renamed inside

/-- Descending order is preserved as well as the trip count. -/
theorem descending {α : Type} (leaf : LeafAlgebra α) (call : CallAlgebra α)
    (ctx : Context) (old fresh : String) (hi : GExpr) (body renamed : QParamPPMAST)
    (inside : ∀ value, evalBody leaf call {ctx with env := (old, value) :: ctx.env} body =
      evalBody leaf call {ctx with env := (fresh, value) :: ctx.env} renamed) :
    evalBody leaf call ctx (.forRangeDown old hi body) =
      evalBody leaf call ctx (.forRangeDown fresh hi renamed) := by
  funext state
  simp only [evalBody]
  exact congrFun (runIndices_congr _ _ inside _) state

#verify_clean index
#verify_clean ascending
#verify_clean head_first
#verify_clean descending
end FormalRV.Compile.LoopRenaming
