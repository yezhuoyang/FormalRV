import FormalRV.Compile.Lowering.RecordCompiler.SourceCounterReplay

/-!
# Administrative call bindings are invisible to source replay

This module proves that administrative call bindings are invisible to source replay when every reachable
gadget body avoids them: `mapAt`, `called`, `expansion`, `replay` and `index` carry the agreement of two
contexts that differ only in such bindings. The induction includes retained recursive calls and preserves
error paths, branch histories, placement maps and actual target measurement environments.
-/

namespace FormalRV.Compile.CallHiddenContext

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr MapExpr VarEnv)
open SourceCounterContext (Apart)
open SourceCounterExpansion (Relates)
open Instrument (Context)

private theorem free_bound (e : GExpr) (name binder : String) (different : name ≠ binder) :
    name ∈ e.freeVars [] ↔ name ∈ e.freeVars [binder] := by
  induction e <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]
  exact fun equal ↦ equal ▸ different

theorem mapAt (same : Apart counter a b) (m : MapExpr)
    (free : counter ∉ m.freeVars []) (i : Nat) :
    Instrument.mapAt a m i = Instrument.mapAt b m i := by
  cases m with
  | gen e =>
      apply congrArg some
      rw [same.arrays]
      apply SourceScope.eval_congr
      intro name member
      by_cases bound : name = FormalRV.Shor.Program.GateLang.idxVar
      · subst name
        simp [SourceScope.scalar]
      · have away : name ≠ counter := by
          intro equal
          apply free
          exact equal ▸ ((free_bound e name _ bound).mp member)
        simpa [SourceScope.scalar, Ne.symm bound] using! same.scalars name away
  | table es =>
      simp only [Instrument.mapAt]
      cases member : es[i]? with
      | none => rfl
      | some e =>
          apply congrArg some
          exact same.index e (fun used ↦ free (List.mem_flatMap.mpr
            ⟨e, List.mem_of_getElem? member, used⟩))

theorem called (same : Apart counter a b) (g : PPMGadget) (args : List GExpr)
    (m : MapExpr) (free : counter ∉ (QParamPPMAST.call g.name args m).scalarNames) :
    Apart counter (a.called g args m) (b.called g args m) := by
  simp only [QParamPPMAST.scalarNames, List.mem_append, not_or] at free
  have actuals : args.map a.index = args.map b.index := by
    apply List.map_congr_left
    intro e member
    exact same.index e (fun used ↦ free.1 (List.mem_flatMap.mpr ⟨e, member, used⟩))
  refine ⟨?_, same.arrays, ?_⟩
  · simpa only [Context.called, actuals] using!
      (same.prepend (g.params.zip (args.map b.index))).scalars
  · simp only [Context.called, mapAt same m free.2, same.placement]

theorem expansion (gadgets : PPMGadgetEnv) (fuel : Nat)
    (fresh : ∀ g ∈ gadgets, counter ∉ g.body.scalarNames)
    (a b : Context) (same : Apart counter a b) (source : QParamPPMAST)
    (free : counter ∉ source.scalarNames) :
    Relates (SourceExecution.expand gadgets fuel a source)
      (SourceExecution.expand gadgets fuel b source) := by
  induction fuel generalizing a b source with
  | zero => exact SourceCounterExpansion.body _ _ (by intros; exact .error) a b same source free
  | succ fuel ih =>
      apply SourceCounterExpansion.body _ _ ?_ a b same source free
      intro first second related name args placement unused
      cases found : gadgets.find? (fun g ↦ g.name == name) with
      | none => exact .error
      | some g =>
          by_cases arity : g.params.length = args.length
          · simp only [arity, ↓reduceIte]
            exact ih _ _ (called related g args placement unused) g.body
              (fresh g (List.mem_of_find?_eq_some found))
          · simp only [arity, ↓reduceIte]
            exact .error

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem replay (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Context) (rows : VarEnv)
    (source : QParamPPMAST)
    (free : ∀ row ∈ rows, row.1 ∉ source.scalarNames)
    (fresh : ∀ row ∈ rows, ∀ g ∈ gadgets, row.1 ∉ g.body.scalarNames)
    (matched : SparseReplay.Derivation code decls before
      (SourceExecution.expand gadgets fuel { ctx with env := rows ++ ctx.env } source)
      target after) :
    SparseReplay.Derivation code decls before (SourceExecution.expand gadgets fuel ctx source)
      target after := by
  induction rows with
  | nil => exact matched
  | cons row rows ih =>
      apply ih (fun r member ↦ free r (List.mem_cons_of_mem _ member))
        (fun r member ↦ fresh r (List.mem_cons_of_mem _ member))
      apply SourceCounterReplay.replay
        (expansion gadgets fuel (fresh row List.mem_cons_self) _ _
          (SourceCounterContext.hidden { ctx with env := rows ++ ctx.env } row.1 row.2)
          source (free row List.mem_cons_self)).symm matched

theorem index (ctx : Context) (rows : VarEnv) (e : GExpr)
    (free : ∀ row ∈ rows, row.1 ∉ e.freeVars []) :
    ({ ctx with env := rows ++ ctx.env } : Context).index e = ctx.index e := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      have head := (SourceCounterContext.hidden { ctx with env := rows ++ ctx.env }
        row.1 row.2).index e (free row List.mem_cons_self)
      exact head.symm.trans (ih (fun r member ↦ free r (List.mem_cons_of_mem _ member)))

#verify_clean mapAt
#verify_clean called
#verify_clean expansion
#verify_clean replay
#verify_clean index

end FormalRV.Compile.CallHiddenContext
