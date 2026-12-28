import FormalRV.Core.Symbolic.EvalSimpEnv
import FormalRV.Core.Symbolic.NExpr

/-!
# Members of the `nexpr_env` companion simp set

This module tags the members of the opt-in simp set `nexpr_env`; import it, not just
`EvalSimpEnv.lean`, to use `simp only [nexpr_eval, nexpr_env, …]`. The members are the `ScalarEnv`
lookup and update lemmas (`ScalarEnv.get_varEnv`, `ScalarEnv.get_fun`, …), the
`List.find?`/`Option.getD` lookup lemmas, the offset identities `Nat.zero_add`, `Nat.add_zero`,
`Nat.sub_zero`, and the variable-lookup lemmas it proves on the association-list environment:
`NExpr.eval_var_cons_ne` (a binding of a different name is skipped), `NExpr.eval_var_cons_self` (a
binding of the same name shadows) and `NExpr.eval_var_nil`. It also proves `ScalarEnv.get_cons` (a
read past a binding in front) and `NExpr.eval_var_unbound` (an unbound name reads `0`), which are
not members of the set.
-/

namespace FormalRV.Core.Symbolic

-- a `VarEnv` read is `ScalarEnv.get env s`, unfolded by `nexpr_eval` to the association-list
-- lookup; these reduce that lookup on a literal binding list
attribute [nexpr_env] ScalarEnv.get_varEnv ScalarEnv.get_fun ScalarEnv.update_varEnv
  ScalarEnv.update_fun

/-- A binding of a different name is skipped. -/
@[nexpr_env] theorem NExpr.eval_var_cons_ne {v w : String} (h : (v == w) = false) (m : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    NExpr.eval ((v, m) :: env) aenv (.var w) = NExpr.eval env aenv (.var w) := by
  simp [NExpr.eval, List.find?, h]

/-- A binding of the same name shadows whatever was there. -/
@[nexpr_env] theorem NExpr.eval_var_cons_self (v : String) (m : Nat) (env : VarEnv)
    (aenv : ArrEnv) : NExpr.eval ((v, m) :: env) aenv (.var v) = m := by
  simp [NExpr.eval, List.find?]

/-- A read of a `VarEnv` with a binding in front: the binding at its own name, the rest at any other
name. -/
theorem ScalarEnv.get_cons (v : String) (x : Nat) (env : VarEnv) (s : String) :
    ScalarEnv.get ((v, x) :: env) s = if v = s then x else ScalarEnv.get env s := by
  by_cases h : v = s
  · subst h; simp [List.find?]
  · have hb : (v == s) = false := by simpa using h
    simp [List.find?, hb, h]

/-- An unbound name reads `0` (the lookup ends in `.getD 0`): not an error, zero. -/
theorem NExpr.eval_var_unbound (nv : String) (env : VarEnv) (aenv : ArrEnv)
    (h : env.find? (fun p => p.1 == nv) = none) : NExpr.eval env aenv (.var nv) = 0 := by
  simp [NExpr.eval, h]

/-- The empty environment binds nothing. -/
@[nexpr_env] theorem NExpr.eval_var_nil (nv : String) (aenv : ArrEnv) :
    NExpr.eval ([] : VarEnv) aenv (.var nv) = 0 := by
  simp [NExpr.eval]

end FormalRV.Core.Symbolic

attribute [nexpr_env] List.find?_cons List.find?_nil Option.map_some Option.map_none
  Option.getD_some Option.getD_none beq_self_eq_true

-- the arithmetic identities that ride along with every evaluation at offset `0`
attribute [nexpr_env] Nat.zero_add Nat.add_zero Nat.sub_zero
