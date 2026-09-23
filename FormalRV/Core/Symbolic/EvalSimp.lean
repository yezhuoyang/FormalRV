/-
  FormalRV.Core.Symbolic.EvalSimp — **THE ONE NAME FOR "EVALUATE AN INDEX EXPRESSION".**

  Since the one-carrier migration every layer's expression is `NExpr` and every layer's evaluator
  is `NExpr.eval`; the shapes proofs were written against are the per-layer equation lemmas
  (`GExpr.eval_var`, `IdxExpr.eval_arr`, …).  A `simp only` that wants to evaluate had to name
  twelve of them.  This module registers the simp set that names them once:

      simp only [nexpr_eval, hwE, htE]

  ★ The set is OPT-IN (a registered simp attribute, not `@[simp]`), so no existing `simp` call
  changes behaviour; `EvalSimpCore.lean` tags the carrier's own lemmas and the companions every
  evaluation needs (environment lookups, `Nat.zero_add`, …); each layer tags its equation lemmas
  where it states them (`QParam/GateLang.lean`, `QParamQEC/IdxExpr.lean`).

  Registration must live in a module of its own: an attribute is usable only by modules that
  import the one that registers it.
-/
import Lean

/-- Everything `simp` needs to evaluate an index expression down to its scalar and table reads:
    the carrier's equation lemmas in every layer's spelling, environment lookups, and the
    arithmetic identities that always ride along.  Opt-in: `simp only [nexpr_eval, …]`. -/
register_simp_attr nexpr_eval
