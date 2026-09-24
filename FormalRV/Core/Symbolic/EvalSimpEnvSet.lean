/-
  FormalRV.Core.Symbolic.EvalSimpEnvSet — the members of the opt-in companion set `nexpr_env`.

  Import this module (not just `EvalSimpEnv.lean`) to use `simp only [nexpr_eval, nexpr_env, …]`.

  ★ The three variable-lookup lemmas at the end are the ones SIX modules used to prove for
  themselves (`Ex1_ParallelH`, `ExH_QFT`, `GateLangLemmas`, `Grover/Depth`, two Gidney audit
  modules), each under its own name: a `cons` of a DIFFERENT name is skipped, a `cons` of the SAME
  name shadows, an unbound name reads `0`.  Stated once here on the carrier for the
  association-list environment, and members of the set, so a loop-extended environment
  (`("j", k) :: env`) is discharged by the set alone.
-/
import FormalRV.Core.Symbolic.EvalSimpEnv
import FormalRV.Core.Symbolic.NExpr

namespace FormalRV.Symbolic

-- a `VarEnv` read is `ScalarEnv.get env s`, unfolded by `nexpr_eval` to the association-list
-- lookup; these reduce that lookup on a literal binding list
attribute [nexpr_env] ScalarEnv.get_varEnv ScalarEnv.get_fun ScalarEnv.update_varEnv
  ScalarEnv.update_fun

/-- A binding of a DIFFERENT name is skipped. -/
@[nexpr_env] theorem NExpr.eval_var_cons_ne {v w : String} (h : (v == w) = false) (m : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    NExpr.eval ((v, m) :: env) aenv (.var w) = NExpr.eval env aenv (.var w) := by
  simp [NExpr.eval, List.find?, h]

/-- A binding of the SAME name shadows whatever was there. -/
@[nexpr_env] theorem NExpr.eval_var_cons_self (v : String) (m : Nat) (env : VarEnv)
    (aenv : ArrEnv) : NExpr.eval ((v, m) :: env) aenv (.var v) = m := by
  simp [NExpr.eval, List.find?]

/-- An unbound name reads `0` (the lookup ends in `.getD 0`): not an error, zero. -/
theorem NExpr.eval_var_unbound (nv : String) (env : VarEnv) (aenv : ArrEnv)
    (h : env.find? (fun p => p.1 == nv) = none) : NExpr.eval env aenv (.var nv) = 0 := by
  simp [NExpr.eval, h]

/-- The empty environment binds nothing. -/
@[nexpr_env] theorem NExpr.eval_var_nil (nv : String) (aenv : ArrEnv) :
    NExpr.eval ([] : VarEnv) aenv (.var nv) = 0 := by
  simp [NExpr.eval]

end FormalRV.Symbolic

attribute [nexpr_env] List.find?_cons List.find?_nil Option.map_some Option.map_none
  Option.getD_some Option.getD_none beq_self_eq_true

-- the arithmetic identities that ride along with every evaluation at offset `0`
attribute [nexpr_env] Nat.zero_add Nat.add_zero Nat.sub_zero
