/-
  FormalRV.Core.Symbolic.EvalSimpEnv — the OPT-IN companion set `nexpr_env`.

  `nexpr_eval` is exactly the evaluator's equations (`EvalSimp.lean`); every evaluation proof then
  still names the same companions by hand to finish the job — the association-list lookup a
  `VarEnv` variable read unfolds to, and the `Nat` identities that clean an offset of `0`
  (measured over 1,664 lists: `Nat.sub_zero` 102, `Nat.zero_add` 93, `Nat.add_zero` 30, the
  `find?`/`getD` group in most loop-body proofs).  This set names them once:

      simp only [nexpr_eval, nexpr_env, hwE, htE]

  It is a separate attribute in a separate module so that no existing list changes meaning by
  accident: a proof gets these rewrites only by naming the set.  `EvalSimpEnvSet.lean` tags the
  members (an attribute is usable only by modules importing the one that registers it).
-/
import Lean

/-- The companions of `nexpr_eval`: environment lookups on a literal binding list and the `Nat`
    identities every evaluation at offset `0` needs.  Opt-in: `simp only [nexpr_eval, nexpr_env]`. -/
register_simp_attr nexpr_env
