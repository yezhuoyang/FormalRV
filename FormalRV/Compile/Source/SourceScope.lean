import FormalRV.Compile.Source.SourceIndex

/-!
# Scalar agreement on the names a source expression uses

This module defines scalar agreement `Agrees` on the names a source expression uses, with the scalar
reader `scalar` (`scalar_lookup`). `eval_congr` shows that agreeing environments give equal values, so
generated target resource formals may have different values without changing source expressions.
`hidden`, `prepend`, `binder` and `called` preserve agreement: call prefixes shadow ambient bindings on
both sides, and hidden bindings must avoid the remaining visible source names. `index` applies this to
translation-validation environments.
-/

namespace FormalRV.Compile.SourceScope

open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)

def scalar (env : VarEnv) (name : String) : Nat :=
  ((env.find? (fun p ↦ p.1 == name)).map Prod.snd).getD 0

def Agrees (names : List String) (source target : VarEnv) : Prop :=
  ∀ name ∈ names, scalar source name = scalar target name

theorem scalar_lookup (env : VarEnv) (name : String) :
    scalar env name = (env.lookup name).getD 0 := by
  induction env with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨key, value⟩ := p
      by_cases same : key = name
      · subst key; simp [scalar, List.lookup]
      · have different : (name == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
        simpa [scalar, List.lookup, same, different] using! ih

theorem eval_congr (e : GExpr) (source target : VarEnv) (arrays : ArrEnv)
    (agree : Agrees (e.freeVars []) source target) :
    e.eval source arrays = e.eval target arrays := by
  induction e <;> simp_all [Agrees, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, scalar]

theorem hidden (names : List String) (source target extra : VarEnv)
    (agree : Agrees names source target)
    (fresh : ∀ name ∈ names, name ∉ extra.map Prod.fst) :
    Agrees names source (extra ++ target) := by
  intro name hn
  rw [agree name hn]
  have absent := fresh name hn
  clear fresh agree hn
  induction extra with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨key, value⟩ := p
      have different : key ≠ name := by
        intro h
        apply absent
        simp [h]
      have tail : name ∉ rest.map Prod.fst := by simp_all
      simpa [scalar, different] using! ih tail

theorem prepend (names : List String) (source target rows : VarEnv)
    (agree : Agrees names source target) :
    Agrees (rows.map Prod.fst ++ names) (rows ++ source) (rows ++ target) := by
  induction rows with
  | nil => exact agree
  | cons p rest ih =>
      obtain ⟨key, value⟩ := p
      intro name hn
      by_cases same : key = name
      · subst key; simp [scalar]
      · have tail : name ∈ rest.map Prod.fst ++ names := by simpa [Ne.symm same] using! hn
        simpa [scalar, same] using! ih name tail

theorem binder (names : List String) (source target : VarEnv)
    (agree : Agrees names source target) (name : String) (value : Nat) :
    Agrees (name :: names) ((name, value) :: source) ((name, value) :: target) :=
  prepend names source target [(name, value)] agree

theorem called (names : List String) (source target actuals extra : VarEnv)
    (agree : Agrees names source target)
    (fresh : ∀ name ∈ names, name ∉ extra.map Prod.fst) :
    Agrees (actuals.map Prod.fst ++ names) (actuals ++ source)
      (actuals ++ extra ++ target) := by
  simpa [List.append_assoc] using! prepend names source (extra ++ target) actuals
    (hidden names source target extra agree fresh)

theorem index (env : TranslationValidation.Environment)
    (ctx : FormalRV.QParamPPM.Instrument.Context) (source : GExpr)
    (target : FormalRV.QEC.Parametric.IdxExpr)
    (agree : Agrees (source.freeVars []) ctx.env env.vars) (arrays : ctx.aenv = env.arrays)
    (accepted : SourceIndex.lower source = some target) : ctx.index source = env.eval target := by
  have converted := SourceIndex.sound source target env.vars env.arrays accepted
  have names : (fun name ↦ scalar env.vars name) =
      (fun name ↦ (env.vars.lookup name).getD 0) := funext (scalar_lookup env.vars)
  change source.eval ctx.env ctx.aenv = _
  rw [arrays, eval_congr source ctx.env env.vars env.arrays agree]
  change source.eval env.vars env.arrays = target.eval _ _ at converted
  simpa only [← names, scalar, TranslationValidation.Environment.eval] using! converted

#verify_clean scalar_lookup
#verify_clean eval_congr
#verify_clean hidden
#verify_clean prepend
#verify_clean binder
#verify_clean called
#verify_clean index

end FormalRV.Compile.SourceScope
