/-
  FormalRV.Shor.ProgramAdapters.CircLitSub
  ════════════════════════════════════════
  TRANSLATION tier.  ★★★★ **THE LITERAL-SUBSTITUTION VOCABULARY, RE-HOMED SO THE DENSITY RAIL CAN
  REACH IT.**

  `Circ.instantiate` evaluates a call's arguments to LITERALS (`GateLang.lean:1163-1176`), so every
  beta/substitution rule about it is a rule about `litSub` — a substitution whose right-hand sides are
  all `GExpr.lit`.  That is what makes the substitution capture-safe without a freshness side
  condition.

  ## Why this module exists (it is a MOVE, not new mathematics)

  These nine declarations were written for the `denote` β-rule and lived in
  `Gidney2025/Program/Inline.lean` — a 4800-line Gidney-2025 module whose import block pulls in
  `Gidney2025Direct`, `WindowedModNShor`, `MeasuredAdderCorrectness`, `BabbushLookupAddValue` and
  more.

  ⚠ The density rail is deliberately NARROW: `CircBaseComBridge.lean` keeps a tiny import closure on
  purpose.  Importing `Inline` into it to reach `litSub` would drag a whole paper's development into a
  paper-agnostic adapter.  So the vocabulary moves here, where both sides can use it.

  ⇒ Nothing is restated: `Inline.lean` now imports this module.  The precedent is `CircSubst.lean`,
  which likewise re-uses `CallInv`'s `EnvEq`/`sigmaEval`/`envEq_bind` rather than copying them.

  ## What is here

  `litSub` and its `nil`/`cons` simp lemmas; `litSub_filter` (filtering commutes with `litSub` — what
  `substE`'s loop arms hand the body); `sigmaEvalA_litSub` / `sigmaEval_litSub` (a literal
  substitution evaluates back to itself, at ANY array environment — which is why no `arrFree` side
  condition is needed); `eval_subst_lit` / `eval_subst_pred_lit` (substituting literals IS extending
  the environment); `envEq_bind_lit` (the binder-swap the loop arms need); and `zip_map_litSub`.
-/
import FormalRV.Descent.CallInv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircLitSub

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CallInv (EnvEq sigmaEval envEq_bind)

set_option autoImplicit false

def litSub (β : List (String × Nat)) : List (String × GExpr) :=
  β.map (fun p => (p.1, GExpr.lit p.2))

@[simp] theorem litSub_nil : litSub [] = [] := rfl

@[simp] theorem litSub_cons (p : String × Nat) (β : List (String × Nat)) :
    litSub (p :: β) = (p.1, GExpr.lit p.2) :: litSub β := rfl

/-- Filtering commutes with `litSub` — what the loop arms of `substE` hand the body. -/
theorem litSub_filter (v : String) : ∀ (β : List (String × Nat)),
    (litSub β).filter (fun p => p.1 != v) = litSub (β.filter (fun p => p.1 != v)) := by
  intro β
  induction β with
  | nil => rfl
  | cons p t ih =>
      by_cases hv : (p.1 != v) = true
      · simp [litSub, List.filter, hv] at ih ⊢; exact ih
      · simp [litSub, List.filter, hv] at ih ⊢; exact ih

/-- Evaluating a literal substitution gives back the list itself — at ANY array environment, which
is why the `aenv` generality costs nothing here. -/
theorem sigmaEvalA_litSub (env : VarEnv) (aenv : ArrEnv) : ∀ (β : List (String × Nat)),
    (litSub β).map (fun p => (p.1, p.2.eval env aenv)) = β := by
  intro β
  induction β with
  | nil => rfl
  | cons p t ih => simp only [litSub_cons, List.map_cons, ih]; rfl

/-- …and at the empty array environment it agrees with `CallInv`'s `sigmaEval`, which is what lets
`envEq_bind` be REUSED instead of re-proved. -/
theorem sigmaEval_litSub (env : VarEnv) (β : List (String × Nat)) :
    sigmaEval (litSub β) env = β :=
  sigmaEvalA_litSub env [] β

/-- Substituting literals into an expression is extending the environment. -/
theorem eval_subst_lit (β : List (String × Nat)) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (e.subst (litSub β)).eval env aenv = e.eval (β ++ env) aenv := by
  rw [FormalRV.Contract.CircIR.eval_subst (litSub β) env aenv e, sigmaEvalA_litSub env aenv β]

theorem eval_subst_pred_lit (β : List (String × Nat)) (env : VarEnv) (aenv : ArrEnv) (p : GPred) :
    (p.subst (litSub β)).eval env aenv = p.eval (β ++ env) aenv := by
  rw [FormalRV.Contract.CircIR.eval_subst_pred (litSub β) env aenv p, sigmaEvalA_litSub env aenv β]

/-- The binder-swap fact the loop arms need, at the literal level — `CallInv.envEq_bind`
specialised through `sigmaEval_litSub`. -/
theorem envEq_bind_lit (v : String) (k : Nat) (env : VarEnv) (β : List (String × Nat)) :
    EnvEq (β.filter (fun p => p.1 != v) ++ ((v, k) :: env)) ((v, k) :: (β ++ env)) := by
  have h := envEq_bind v k env (litSub β)
  rw [litSub_filter v β, sigmaEval_litSub env (β.filter (fun p => p.1 != v)),
      sigmaEval_litSub env β] at h
  exact h

/-- The parameter binding `instantiate` builds IS a literal substitution. -/
theorem zip_map_litSub (env : VarEnv) (aenv : ArrEnv) : ∀ (params : List String)
    (args : List GExpr),
    params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))
      = litSub (params.zip (args.map (fun e => e.eval env aenv))) := by
  intro params
  induction params with
  | nil => intro args; rfl
  | cons p ps ih =>
      intro args
      cases args with
      | nil => rfl
      | cons a as => simp only [List.map_cons, List.zip_cons_cons, litSub_cons, ih]

#verify_clean FormalRV.Shor.ProgramAdapters.CircLitSub.litSub_filter
#verify_clean FormalRV.Shor.ProgramAdapters.CircLitSub.sigmaEval_litSub
#verify_clean FormalRV.Shor.ProgramAdapters.CircLitSub.eval_subst_lit
#verify_clean FormalRV.Shor.ProgramAdapters.CircLitSub.eval_subst_pred_lit
#verify_clean FormalRV.Shor.ProgramAdapters.CircLitSub.envEq_bind_lit
#verify_clean FormalRV.Shor.ProgramAdapters.CircLitSub.zip_map_litSub

end FormalRV.Shor.ProgramAdapters.CircLitSub
