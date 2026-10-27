import Lean

/-!
# The `nexpr_eval` simp set for evaluating index expressions

This module registers the simp attribute `nexpr_eval`, the one name for evaluating an index expression: every
layer's expression is `NExpr` and its evaluator `NExpr.eval`, and the set collects the per-layer equation
lemmas (`GExpr.eval_var`, `IdxExpr.eval_arr`, …) so a proof writes `simp only [nexpr_eval, …]` instead of
naming each of them. The set is opt-in (a registered simp attribute, not `@[simp]`), so no plain `simp` call
changes behaviour; each layer tags its equation lemmas where it states them (`QParam/GateLang.lean`,
`QParamQEC/IdxExpr.lean`), importing the attribute through `EvalSimpCore.lean`. The registration sits in a
module of its own because an attribute is usable only by modules that import the one that registers it.
-/

/-- Everything `simp` needs to evaluate an index expression down to its scalar and table reads:
    the carrier's equation lemmas in every layer's spelling, environment lookups, and the
    arithmetic identities that always ride along.  Opt-in: `simp only [nexpr_eval, …]`. -/
register_simp_attr nexpr_eval
