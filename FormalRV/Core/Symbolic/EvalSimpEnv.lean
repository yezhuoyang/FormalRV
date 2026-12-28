import Lean

/-!
# The opt-in companion simp set `nexpr_env`

This module registers the simp attribute `nexpr_env`, the companions that evaluation proofs name
beside `nexpr_eval` (which holds exactly the evaluator's equations, `EvalSimp.lean`): the
association-list lookup a `VarEnv` variable read unfolds to and the `Nat` identities that clean an
offset of `0`, so a proof writes `simp only [nexpr_eval, nexpr_env, …]`. It is a separate attribute
in a separate module so that no existing lemma list changes meaning: a proof gets these rewrites
only by naming the set. `EvalSimpEnvSet.lean` tags its members.
-/

/-- The companions of `nexpr_eval`: environment lookups on a literal binding list and the `Nat`
    identities every evaluation at offset `0` needs.  Opt-in: `simp only [nexpr_eval,
    nexpr_env]`. -/
register_simp_attr nexpr_env
