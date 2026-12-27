import FormalRV.Compile.Lowering.Walk.Source.SourceContextTransport
import FormalRV.Compile.Execution.CheckedExecution

/-!
# Source contexts of retained loops

This module lets retained loops bind source scalars without replacing the caller's placement map: `bind` and
`iteration` bind a loop variable in a source context, and `Scalars` states that the source scalars agree with
the target environment. The target environment is separate, so embeddings may change source placement while
keeping the target's resource and parameter interpretation. `checked`, `scalars_bind`, `scalars_rebind` and
`index` prove the binding and index agreement.
-/

namespace FormalRV.Compile.LoopSourceContext

open FormalRV.QParamPPM.Instrument (Context)
open TranslationValidation (Environment)

def bind (ctx : Context) (binder : String) (value : Nat) : Context :=
  { ctx with env := (binder, value) :: ctx.env }

def iteration (ctx : Context) (binder : String) (lower i : Nat) : Context :=
  bind ctx binder (lower + i)

def Scalars (env : Environment) (ctx : Context) : Prop :=
  (fun name ↦ SourceScope.scalar ctx.env name) =
    (fun name ↦ (env.vars.lookup name).getD 0)

theorem checked (env : Environment) (binder : String) (value : Nat) :
    bind (CheckedExecution.sourceContext env) binder value =
      CheckedExecution.sourceContext (EnvironmentTransport.bind env binder value) := rfl

theorem scalars_bind (same : Scalars env ctx) (binder : String) (value : Nat) :
    Scalars (EnvironmentTransport.bind env binder value) (bind ctx binder value) := by
  funext name
  have agree := SourceScope.binder [name] ctx.env env.vars
    (fun key _ ↦ (congrFun same key).trans (SourceScope.scalar_lookup _ _).symm) binder value
  exact (agree name (by simp)).trans (SourceScope.scalar_lookup _ _)

theorem scalars_rebind (env : Environment) (ctx : Context) (binder : String)
    (first second : Nat)
    (same : Scalars (EnvironmentTransport.bind env binder first) (bind ctx binder first)) :
    Scalars (EnvironmentTransport.bind env binder second) (bind ctx binder second) := by
  funext name
  have old := congrFun same name
  by_cases eq : binder = name
  · subst name
    simp [bind, EnvironmentTransport.bind, SourceScope.scalar]
  · simpa only [bind, EnvironmentTransport.bind, SourceScope.scalar, List.find?_cons,
      beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte, List.lookup_cons,
      beq_eq_false_iff_ne.mpr (Ne.symm eq)] using! old

theorem index (same : Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (lowered : SourceIndex.lower source = some target) : ctx.index source = env.eval target :=
  SourceScope.index env ctx source target
    (fun name _ ↦ (congrFun same name).trans (SourceScope.scalar_lookup _ _).symm) arrays lowered

#verify_clean checked
#verify_clean scalars_bind
#verify_clean scalars_rebind
#verify_clean index

end FormalRV.Compile.LoopSourceContext
