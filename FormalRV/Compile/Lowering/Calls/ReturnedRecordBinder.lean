import FormalRV.Compile.Lowering.Calls.CallBinderSubstitution

/-!
# Record-return substitution after renaming the bound trip

This module proves the record-return substitution rule after renaming its bound trip: `rename_raw`
and `rename_index` rename the trip variable to a fresh name, `under_eq` shows the substitution is
unchanged under a binder that no argument names, and `endpoint` and `endpoint_full` evaluate the
returned endpoint. Caller actuals and the caller record base must remain outside the trip's scope.
These conditions correspond to Record_exports.protect_export_binder; the OCaml fresh-name search is
regression tested separately.
-/

namespace FormalRV.Compile.ReturnedRecordBinder

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open EnvironmentTransport (bind)

theorem rename_raw (env : Environment) (old fresh : String) (value : Nat) (e : IdxExpr)
    (unused : IndexScope.absent fresh e = true) :
    (bind env fresh value).eval (CallSubstitution.raw [(old, .var fresh)] e) =
      (bind env old value).eval e := by
  induction e with
  | var name =>
      have different : name ≠ fresh := by simpa [IndexScope.absent] using unused
      by_cases same : name = old
      · subst name
        simp [CallSubstitution.raw, Environment.eval, nexpr_eval, EnvironmentTransport.bind]
      · simp [CallSubstitution.raw, Environment.eval, nexpr_eval, EnvironmentTransport.bind,
          List.lookup, same, different, beq_eq_false_iff_ne.mpr]
  | _ => simp_all [CallSubstitution.raw, IndexScope.absent, Environment.eval, nexpr_eval,
      EnvironmentTransport.bind]

theorem rename_index (env : Environment) (old fresh : String) (value : Nat) (e : IdxExpr)
    (unused : IndexScope.absent fresh e = true) :
    (bind env fresh value).eval (CallSubstitution.index [(old, .var fresh)] e) =
      (bind env old value).eval e := by
  simpa only [CallSubstitution.index, Environment.eval, ArtifactSurface.foldIndex_correct] using
    rename_raw env old fresh value e unused

/-- Selecting the exported trip cannot change a caller actual or the caller's record offset. -/
theorem endpoint (env : Environment) (old fresh : String) (value : Nat)
    (args : List (String × IdxExpr)) (base index : IdxExpr)
    (argumentsFree : CallBinderSubstitution.free fresh args = true)
    (indexFree : IndexScope.absent fresh index = true)
    (baseFree : IndexScope.absent fresh base = true) :
    (bind env fresh value).eval (.add base
      (CallSubstitution.index (CallBinderSubstitution.under fresh args)
        (CallSubstitution.index [(old, .var fresh)] index))) =
      env.eval base + (bind (CallSubstitution.bind env args) old value).eval index := by
  change (bind env fresh value).eval base +
    (bind env fresh value).eval (CallSubstitution.index (CallBinderSubstitution.under fresh args)
      (CallSubstitution.index [(old, .var fresh)] index)) = _
  rw [LoopBinderContext.eval_free env fresh value base baseFree,
    CallBinderSubstitution.index_bound env fresh value args argumentsFree,
    rename_index _ old fresh value index indexFree]

/-- The fresh name also avoids formal keys, so production uses the full substitution. -/
theorem under_eq (fresh : String) (args : List (String × IdxExpr))
    (keysFree : args.all (fun item ↦ item.1 != fresh) = true) :
    CallBinderSubstitution.under fresh args = args := by
  simpa [CallBinderSubstitution.under, List.filter_eq_self, List.all_eq_true] using keysFree

theorem endpoint_full (env : Environment) (old fresh : String) (value : Nat)
    (args : List (String × IdxExpr)) (base index : IdxExpr)
    (keysFree : args.all (fun item ↦ item.1 != fresh) = true)
    (argumentsFree : CallBinderSubstitution.free fresh args = true)
    (indexFree : IndexScope.absent fresh index = true)
    (baseFree : IndexScope.absent fresh base = true) :
    (bind env fresh value).eval (.add base
      (CallSubstitution.index args (CallSubstitution.index [(old, .var fresh)] index))) =
      env.eval base + (bind (CallSubstitution.bind env args) old value).eval index := by
  simpa only [under_eq fresh args keysFree] using
    endpoint env old fresh value args base index argumentsFree indexFree baseFree

#verify_clean rename_raw
#verify_clean rename_index
#verify_clean endpoint
#verify_clean under_eq
#verify_clean endpoint_full

end FormalRV.Compile.ReturnedRecordBinder
